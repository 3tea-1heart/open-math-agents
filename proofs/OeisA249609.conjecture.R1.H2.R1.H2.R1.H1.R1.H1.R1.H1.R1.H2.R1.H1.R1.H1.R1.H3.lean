import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

/-!
# Shared-orbit binary long-division parity certificate for `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3`

Verifies all 167 column-23 residue rows in `H3` via folded `2^22`-bit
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
private def orb13 : Orbit := (550905634125, 30293179297, [
  (388080,299624822647,1), (492361,351474702494,0), (880441,339232355069,0), (4365900,30293179297,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (550905634125, 120008179672, [
  (1342861,93643446119,0), (3118500,434811399172,0), (4365900,120008179672,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (550905634125, 469767930239, [
  (679140,494252625089,1), (1455300,286132718864,0), (1779419,177469252957,1), (2195219,72534846457,1), (2250659,242178803632,0), (2910600,102497507489,0),
  (3234719,361104464332,1), (4365900,469767930239,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (550905634125, 359215823189, [
  (1455300,175580611814,0), (2705519,279698499307,1), (3329219,122296889557,0), (3537119,69829686307,1), (4365900,359215823189,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (550905634125, 181824238207, [
  (623700,24422628457,1), (679140,194066585632,0), (1263481,236050388489,0), (1942621,260535083339,0), (4365900,181824238207,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (550905634125, 255987409597, [
  (207900,203520206347,0), (1142521,227196327119,1), (2306761,190469284844,0), (2597821,43561115744,1), (2785860,103832520172,1), (3201660,549803747797,0),
  (3409560,497336544547,1), (3762061,6834073469,1), (4365900,255987409597,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (550905634125, 410782074464, [
  (1455300,227146863089,0), (2820179,264568957957,0), (2910600,43511651714,1), (3499319,276811305382,1), (3686760,386297379614,1), (3915119,171876898882,1),
  (4123019,119409695632,1), (4330919,66942492382,0), (4365900,410782074464,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (550905634125, 240396156839, [
  (510419,5501978632,0), (1134119,399006003007,1), (4365900,240396156839,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (550905634125, 380399430022, [
  (235620,504571811047,0), (444481,485027583494,0), (831600,170530617022,1), (832561,472785236069,0), (859320,347170201297,0), (2287861,289150024694,0),
  (4365900,380399430022,1)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (550905634125, 239586550507, [
  (207900,187119347257,1), (394081,143676312464,1), (623700,82184940757,1), (1170241,486462040364,1), (3304681,327311523839,1), (4102560,122409796582,0),
  (4365900,239586550507,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (550905634125, 416465774182, [
  (207900,363998570932,0), (583081,242357052314,1), (623700,259064164432,1), (2038381,58721840939,1), (4365900,416465774182,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (550905634125, 257090266964, [
  (1455300,73455055589,1), (1455419,386148427507,0), (1871219,281214021007,0), (2494919,123812411257,1), (4365900,257090266964,1)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (550905634125, 383510133772, [
  (511261,305844134819,0), (1966561,122208923444,1), (3421861,489479346194,0), (3534300,42473312647,0), (3950100,488444540272,1), (4365900,383510133772,1)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (550905634125, 111298209172, [
  (748440,473321911597,1), (787201,524351487344,1), (1078261,377443318244,0), (1580040,263453098597,1), (2242501,340716275969,1), (2533561,193808106869,0),
  (2910600,478568631922,0), (4365900,111298209172,0)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (550905634125, 76682253952, [
  (691621,358887240704,0), (3742200,234083863702,1), (4365900,76682253952,1)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (550905634125, 125498281439, [
  (494219,122089509307,1), (4365900,125498281439,0)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (550905634125, 290633945594, [
  (1492139,473114531347,1), (3201660,327360987869,0), (4070099,373426845172,0), (4365900,290633945594,1)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (550905634125, 390643147964, [
  (1455300,207007936589,0), (1531019,122464439632,0), (2154719,515968464007,1), (2362619,463501260757,0), (4365900,390643147964,0)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (550905634125, 255761804444, [
  (1067220,84368940494,1), (1255259,491506855297,0), (1435439,262400067772,0), (4365900,255761804444,0)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (550905634125, 440880936719, [
  (1265339,521641509847,1), (1455300,257245725344,0), (1473239,469174306597,0), (1889039,364239900097,0), (4365900,440880936719,1)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (550905634125, 8310928079, [
  (45479,493827626827,1), (253379,441360423577,0), (1455300,375581350829,1), (4365900,8310928079,0)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (550905634125, 53957570047, [
  (258001,173775174719,0), (549061,26867005619,1), (623700,447461594422,0), (1455300,237592781422,1), (1713301,541045597469,1), (1787940,153645256222,1),
  (1995840,101178052972,1), (2004361,394137428369,0), (2203740,48710849722,0), (2411640,547149280597,0), (3168601,357410386094,0), (4365900,53957570047,0)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (550905634125, 288408469807, [
  (469681,259051162439,1), (831600,78539656807,1), (1924981,75415951064,0), (4365900,288408469807,1)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (550905634125, 357254927714, [
  (680519,464123401507,1), (4365900,357254927714,1)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (550905634125, 33763342147, [
  (207900,532201773022,1), (415800,479734569772,0), (443520,105468519922,0), (1078261,38738372819,1), (2145481,418251142994,1), (2533561,406008795569,1),
  (3354120,472738942672,1), (3562020,420271739422,1), (3600781,234615931619,1), (3988861,222373584194,1), (4365900,33763342147,0)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (550905634125, 13214878057, [
  (3474781,275745272564,1), (3742200,170616487807,1), (4365900,13214878057,1)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (550905634125, 307172597339, [
  (2627219,127441565632,1), (2835119,74974362382,0), (2910600,490807808714,1), (4365900,307172597339,1)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (550905634125, 427059986272, [
  (378961,172291253819,0), (1446181,898389869,1), (2938320,420064359172,0), (3289561,355926465194,1), (3534300,86023165147,0), (3742200,33555961897,1),
  (4365900,427059986272,0)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (550905634125, 371991927457, [
  (2189581,436379709989,0), (3534300,30955106332,0), (3644881,252744498614,1), (3742200,529393537207,1), (4365900,371991927457,1)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (550905634125, 29615737147, [
  (623700,423119761522,0), (2476861,138903033569,0), (4365900,29615737147,1)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (550905634125, 349905733327, [
  (623700,192504123577,1), (2789521,325499020454,0), (4365900,349905733327,0)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (550905634125, 225662942189, [
  (1455300,42027730814,0), (3253619,457838134057,0), (3669419,352903727557,0), (4365900,225662942189,1)
])

set_option maxRecDepth 4096 in
private def orb45 : Orbit := (550905634125, 172961530507, [
  (869281,190313826464,0), (1039500,461531148382,0), (2324581,6678615089,0), (4365900,172961530507,0)
])

set_option maxRecDepth 4096 in
private def orb46 : Orbit := (550905634125, 48127880797, [
  (831600,389164701922,0), (1172761,67674830369,1), (2628061,434945253119,0), (4365900,48127880797,0)
])

set_option maxRecDepth 4096 in
private def orb47 : Orbit := (550905634125, 549613111582, [
  (676321,293923303589,1), (887040,509388255757,0), (1247400,234809892082,0), (1302840,404453849257,1), (2907781,453073820114,0), (3586921,477558514964,1),
  (4365900,549613111582,1)
])

set_option maxRecDepth 4096 in
private def orb48 : Orbit := (550905634125, 353525868307, [
  (207900,301058665057,0), (623700,196124258557,0), (923281,375909933314,1), (2378581,192274721939,1), (4365900,353525868307,1)
])

set_option maxRecDepth 4096 in
private def orb49 : Orbit := (550905634125, 344055097994, [
  (981839,5845352047,1), (2229239,241947766672,1), (2561879,158000241472,0), (3185579,598631722,1), (4074840,490963267094,1), (4365900,344055097994,1)
])

set_option maxRecDepth 4096 in
private def orb50 : Orbit := (550905634125, 321183568702, [
  (2506021,459051901454,1), (3950100,426117975202,0), (3961321,275416690079,0), (4365900,321183568702,0)
])

set_option maxRecDepth 4096 in
private def orb51 : Orbit := (550905634125, 160049114452, [
  (521521,108475588829,0), (4365900,160049114452,1)
])

set_option maxRecDepth 4096 in
private def orb52 : Orbit := (550905634125, 336215049239, [
  (2134440,177064532714,0), (2327519,187941955582,1), (2382959,357585912757,1), (2798759,252651506257,0), (2910600,519850260614,0), (3159119,528978776707,0),
  (3422459,95249896507,0), (3589740,544334955464,0), (4365900,336215049239,0)
])

set_option maxRecDepth 4096 in
private def orb53 : Orbit := (550905634125, 64845033172, [
  (152161,177113996744,1), (831600,405881854297,1), (1316401,140386954469,1), (1607461,544384419494,1), (1787940,164532719347,0), (4365900,64845033172,0)
])

set_option maxRecDepth 4096 in
private def orb54 : Orbit := (550905634125, 115676851132, [
  (568260,339536918332,1), (2568841,35721066989,0), (3247981,60205761839,0), (4365900,115676851132,1)
])

set_option maxRecDepth 4096 in
private def orb55 : Orbit := (550905634125, 392604043439, [
  (437519,245999208682,0), (4365900,392604043439,1)
])

set_option maxRecDepth 4096 in
private def orb56 : Orbit := (550905634125, 510003286327, [
  (1485421,58393258454,1), (4365900,510003286327,1)
])

set_option maxRecDepth 4096 in
private def orb57 : Orbit := (550905634125, 81506840257, [
  (415800,527478067882,0), (1039500,370076458132,1), (2456881,140231496089,1), (3912181,507501918839,0), (4365900,81506840257,1)
])

set_option maxRecDepth 4096 in
private def orb58 : Orbit := (550905634125, 384862922744, [
  (150239,52482866047,1), (358139,15662797,1), (388080,372620575319,0), (1369919,111945696397,0), (1577819,59478493147,1), (1605539,236118077422,1),
  (1843380,188985363944,0), (2910600,17592499994,0), (4365900,384862922744,1)
])

set_option maxRecDepth 4096 in
private def orb59 : Orbit := (550905634125, 23528183594, [
  (1548839,205490318722,1), (4365900,23528183594,1)
])

set_option maxRecDepth 4096 in
private def orb60 : Orbit := (550905634125, 443330535952, [
  (464821,392275460954,1), (4365900,443330535952,1)
])

set_option maxRecDepth 4096 in
private def orb61 : Orbit := (550905634125, 536544370739, [
  (3896219,59884651207,0), (4365900,536544370739,1)
])

set_option maxRecDepth 4096 in
private def orb62 : Orbit := (550905634125, 495230439007, [
  (415800,390296032507,1), (472381,340560817589,1), (1927681,156925606214,0), (4365900,495230439007,1)
])

set_option maxRecDepth 4096 in
private def orb63 : Orbit := (550905634125, 59015343922, [
  (775861,217921821494,0), (831600,400052165047,1), (2231161,34286610119,1), (4365900,59015343922,0)
])

set_option maxRecDepth 4096 in
private def orb64 : Orbit := (550905634125, 83343351472, [
  (492361,90304624094,0), (783421,494302089119,1), (2162160,88590071797,0), (2238721,310666877744,0), (2370060,36122868547,1), (2577960,534561299422,0),
  (2785860,482094096172,0), (3409560,324692486422,1), (3694021,127031666369,0), (4365900,83343351472,0)
])

set_option maxRecDepth 4096 in
private def orb65 : Orbit := (550905634125, 158557919204, [
  (442379,265190901202,1), (1066079,107789291452,1), (4365900,158557919204,0)
])

set_option maxRecDepth 4096 in
private def orb66 : Orbit := (550905634125, 230662287082, [
  (1603681,185968058114,0), (4365900,230662287082,0)
])

set_option maxRecDepth 4096 in
private def orb67 : Orbit := (550905634125, 492440121704, [
  (1455300,308804910329,0), (2710379,290906052202,1), (2918279,238438848952,1), (4365900,492440121704,0)
])

set_option maxRecDepth 4096 in
private def orb68 : Orbit := (550905634125, 344005633964, [
  (776160,135885727739,0), (1174619,398958272632,0), (1590419,294023866132,0), (1798319,241556662882,1), (1950779,19445502457,0), (2158679,517883933332,1),
  (2231460,503156150489,1), (2910600,527640845339,1), (4365900,344005633964,1)
])

set_option maxRecDepth 4096 in
private def orb69 : Orbit := (550905634125, 364413331432, [
  (207900,311946128182,0), (526381,526156924439,1), (623700,207011721682,0), (1981681,342521713064,1), (4365900,364413331432,1)
])

set_option maxRecDepth 4096 in
private def orb70 : Orbit := (550905634125, 474596104132, [
  (207900,422128900882,1), (226681,40066835339,1), (1681981,407337258089,0), (3950100,28624876507,1), (4365900,474596104132,0)
])

set_option maxRecDepth 4096 in
private def orb71 : Orbit := (550905634125, 264370180147, [
  (349981,468333473369,0), (2193361,272455914569,1), (3146220,204907349797,0), (4365900,264370180147,0)
])

set_option maxRecDepth 4096 in
private def orb72 : Orbit := (550905634125, 407492716469, [
  (414839,216585162097,0), (4365900,407492716469,1)
])

set_option maxRecDepth 4096 in
private def orb73 : Orbit := (550905634125, 106843275839, [
  (1474319,390088652257,1), (1890119,285154245757,1), (2910600,290478487214,1), (4365900,106843275839,0)
])

set_option maxRecDepth 4096 in
private def orb74 : Orbit := (8263584511875, 3893686528961, [
  (66661,4190353976497,0), (586980,5503132060886,0), (962161,183298472122,1), (1450080,5034936583136,1), (1484161,958332780247,0), (1484280,2772250176386,1),
  (1812661,6795099292747,1), (1853280,3187627879511,0), (2379661,2340571522747,0), (2997061,2663808205747,0), (3118500,3500182504586,0), (3230161,8233799777122,1),
  (3778261,4502614319122,0), (4035780,7121014018886,0), (4285080,5395778218136,0), (4568580,4641432558761,1), (5689980,4140643818386,1), (5762761,5798222430997,1),
  (6020161,3765742914622,0), (6758521,4274024994697,1), (6870661,6066108337747,0), (7239780,4663656808886,0), (7437661,5204443398997,1), (7437780,3458160353261,1),
  (7523280,3190738583261,1), (7533061,6908363472622,0), (8950561,2239197143872,0), (10272780,6334005970136,1), (10522080,4608770169386,1), (10641780,2797234558886,1),
  (11123161,6070774393372,1), (11451661,3284670110872,0), (12210480,443572411511,1), (12636061,5261245836997,1), (13476780,3876648760136,1), (13486561,2890889579497,0),
  (13640580,4215266145011,1), (13674780,2671152304511,0), (13984261,7316245860997,1), (14904061,1096013515747,0), (15025500,2716285159586,0), (15045480,2960131745261,0),
  (15092161,1835551237747,0), (15612480,7918593522761,0), (15942780,7055689240136,0), (16192080,6049026005636,1), (16878780,2010226510136,1), (17860500,3795699360836,1),
  (18022561,309005466997,0), (18163980,2566627720886,1), (18822661,4298759533372,0), (19344780,6267125839511,0), (20195161,4499868999622,0), (20412000,7785176920211,1),
  (20715480,2603956165886,1), (20788261,5239851107872,0), (21045661,3207371591497,0), (21090661,5882107742122,0), (21896280,915160037636,0), (22145580,1345641935636,0),
  (23030161,1269403155247,0), (23201521,8028644420947,0), (23550480,2964797800886,0), (23814000,6278040953336,0), (24776161,7467011302747,1), (25100280,7080673622636,1),
  (25298161,2852751363997,0), (25324261,3376539561622,0), (25547580,4868513932511,0), (25667280,5571982303886,0), (25891261,2514874622872,1), (26148661,482395106497,0),
  (26741761,1940949780997,0), (27216000,2615187287711,0), (27592261,289166089747,1), (27661561,5780733363247,0), (28099080,2031552112511,1), (28304521,3507236520322,1),
  (28382580,558633886886,1), (28700280,5086613766386,1), (29312161,3088695774622,1), (29834161,1348726100872,1), (30684780,165480433886,1), (30729661,2012392277122,1),
  (31217580,1638048088136,1), (31251661,4583858000872,1), (31251780,7998232476386,1), (31337280,6293665573886,1), (31347061,539197544497,0), (31535280,5088169118261,0),
  (31990021,421418400322,0), (32147161,576802496497,0), (32764561,8085764841997,0), (33189480,1029940068386,0), (33407521,4015836583447,1), (33472980,7102033788386,0),
  (33545761,7409566973497,1), (33803280,8035560921386,1), (34052580,4513893705011,1), (34258021,6316202006572,1), (34455780,5900161549511,1), (35530261,2597308272247,1),
  (36638161,7535915859622,1), (37007280,6656062560761,0), (37488780,7211224427636,0), (37533661,7840295752747,1), (38055661,6459612362122,0), (38556000,465690996461,1),
  (38575980,3224541564011,0), (38648761,1810300223497,1), (38718061,7301867496997,1), (38794021,4093604177197,0), (39142980,997277679011,1), (39361021,2872652955322,0),
  (39499261,517802815372,0), (40006080,4840517598761,0), (40040280,7248552872636,0), (40125780,6262558536386,1), (40368661,3531971058997,1), (40573080,457536015011,1),
  (40890661,7181295632122,0), (40986061,4933066591372,1), (41410980,7178246030261,1), (41483761,6843418890997,1), (41958000,5425708125836,1), (41977980,6388127277761,1),
  (42403561,3497476810747,0), (42591661,4237014532747,0), (42841080,4842072950636,1), (42960780,8060545303886,0), (43244280,5869054512011,0), (43254061,1845693119497,0),
  (43751761,163182587872,0), (44529480,6784742005886,0), (44671561,3284393603872,1), (45076500,5032204101461,1), (45379980,210269630261,1), (45993780,7215890483261,0),
  (46165021,7981983864697,0), (46870261,7639759050997,1), (46939561,4867741812622,0), (47364480,7864156207136,0), (47628000,5788105112711,1), (47911500,7548763435211,0),
  (48433021,3457465260322,0), (48545280,786065832011,1), (49481280,5082046463261,1), (49705261,1894289224747,0), (50179500,76853027711,1), (50701021,3962954619697,1),
  (50858161,4118338715872,0), (51333480,5207615204636,0), (51475561,3363716549497,1), (51913080,6571624235636,1), (52118521,7557372802822,1), (52316280,6880033230761,0),
  (52480080,3266501501261,1), (52969021,1594153714072,0), (53390761,4557051634747,1), (53865000,5001097063961,1), (54241261,6138844491622,0), (54498661,4106364975247,1),
  (54498780,4346266273886,1), (55065661,1088982337747,0), (55394161,5488603717747,1), (55961161,7860515327122,0), (56436480,1689409263386,0), (56578561,998026347622,1),
  (57429061,2579819204497,1), (57617280,3952762249511,0), (57900780,7869138270761,0), (58150080,5784616186886,0), (58553280,6093025182011,1), (58777261,682670114122,0),
  (59079661,7073507278372,1), (59535000,7159925466461,0), (59601661,2459247339622,1), (59697061,211018298872,0), (60701580,5821944631886,0), (61268580,5391112162511,0),
  (61302780,2769139472636,1), (61869661,6557599530247,0), (61914661,2405896301497,0), (62608021,3113732495947,1), (64025521,7786009528447,1), (64137661,955222076497,0),
  (64137780,7082130222011,1), (64421280,2375635448261,0), (64506780,6060362792636,1), (65488500,3893686528961,1)
])

set_option maxRecDepth 4096 in
private def orb75 : Orbit := (8263584511875, 7381095969397, [
  (699300,4330325111647,0), (1233839,2787139749161,1), (1605539,2859999343661,0), (1857539,2708438944286,1), (3087000,1572029533147,0), (3098639,875162970911,1),
  (4050900,5640207897397,0), (5007539,4945726208036,0), (5259539,7309169790536,0), (5355000,1718232609397,0), (5751900,5929503346147,1), (6652800,5702145465397,1),
  (6804000,2430410951272,0), (7169400,4853199848647,1), (7654500,4730776374397,0), (8190000,2080629596272,1), (9052139,483214298411,0), (9437400,1765826376772,0),
  (9922500,1643402902522,0), (10646039,3036618189911,1), (11188800,3838833919147,0), (11308500,1293621547522,0), (11705400,2630602019272,0), (12159000,3593986970647,0),
  (13197539,3792519201161,1), (13764539,2643114165536,0), (14048039,2248054789286,1), (14143500,937445968147,1), (14874300,2190160931647,1), (16599539,5159673499286,1),
  (16808400,6372778630522,0), (17293500,6250355156272,1), (17481539,3371710110536,0), (17658900,3283849806772,1), (18559800,3056491926022,1), (19377839,1934806921661,1),
  (19466039,2762012175536,1), (19977300,6291623826022,0), (20001539,1856106116786,1), (20097000,2309266321897,1), (20316539,498975197411,0), (20675639,2250094028411,1),
  (21798000,5113565752522,1), (21829500,1872039628147,0), (22496339,1541302897286,1), (22553039,2612007128036,1), (23095800,5504615777272,1), (23435039,105471173036,1),
  (23612400,2499952461772,1), (24077639,7928683724036,1), (24664500,7623730861897,0), (25029900,6094370644897,1), (25047839,2297203908536,1), (25104539,5164339554911,1),
  (25671539,2218503103661,1), (26781300,8167378187272,0), (27297900,6959146287397,1), (28449839,3664358206661,1), (28790039,1824999079286,0), (29073539,3585657401786,0),
  (29169000,6486941458147,0), (30019500,4835157766897,1), (31058039,1898100617411,0), (31884300,4723829136022,0), (31908539,1431495054911,1), (32582639,7214777213411,1),
  (33149639,676077930911,1), (33251400,7612394074897,1), (34668900,2583941463022,0), (35002800,3936821087272,0), (35154000,2461517988772,1), (35342039,7585158339911,1),
  (35701139,6821273189036,1), (35721000,5911288447522,0), (36571500,7493081304397,0), (36954839,3669024262286,1), (37238339,2914678602911,0), (37270800,6598028145397,1),
  (37390500,1178525508772,0), (37422000,6200583896272,1), (37578539,3590323457411,1), (38177039,400988029286,0), (38536139,2870679426536,1), (38688300,1569575533522,0),
  (39690000,6706073255647,1), (40073339,3275520237911,1), (40622400,2159330401147,0), (41012039,3276833646161,1), (41295539,7484004911,0), (41674500,5845963668772,0),
  (42373800,4232337943522,1), (42908339,402785324786,1), (43191839,2882016213536,1), (44761500,2551901214397,1), (45643500,2688599362522,1), (46310339,2488512189161,0),
  (46682039,3998516916161,0), (46909800,2009740114147,1), (46934039,2409811384286,1), (47608139,6037375844036,1), (47891639,1690167353411,0), (48327300,4167013164772,1),
  (48861839,4322272049786,1), (48918539,1800113449286,1), (49769039,7800660983036,0), (49864500,6294077825647,0), (50159639,2122555174661,1), (50443139,7116790045286,0),
  (51413339,1485310229786,1), (51445800,3380005116022,1), (51565500,8020518406897,0), (52263839,7485857763536,1), (52529400,2387967126772,1), (52635539,6121572225536,1),
  (52983000,5507069776897,0), (53561639,6723286020911,0), (55098839,3535264001036,1), (55131300,4964908676647,1), (55187039,6158900670536,1), (55818000,839458800022,1),
  (56113139,2449179068411,0), (56548800,1373601197272,0), (56668500,2421251656897,1), (56680139,6329781996536,0), (57519000,1128754248772,1), (57550500,402232106272,0),
  (57933839,7488968467286,1), (58217339,3141759976661,1), (59333400,5700866620522,0), (59515139,942043101536,1), (59787000,1634243608147,1), (60385500,1123915376272,1),
  (60750900,7139567104897,0), (60825539,4609078935536,1), (62350139,1662171019661,1), (62633639,548539077161,1), (63018900,459330801772,1), (63472500,6093437433772,1),
  (63887339,8174878644161,1), (64436400,8005898099272,0), (64542539,4978388597411,1), (64826039,2786897805536,1), (65109539,4547556128036,1), (65488500,7381095969397,1)
])

set_option maxRecDepth 4096 in
private def orb76 : Orbit := (14874452121375, 11952419964269, [
  (6985440,6773907003494,0), (7858620,7985899398569,0), (39293100,6994269257144,0), (47151720,3027748691444,0), (47836861,11375543708713,1), (69666361,7519204269838,0),
  (80892961,8935818757588,1), (82952100,8096080525394,1), (84136201,8022889421038,1), (86506261,9644126001463,1), (88751581,1002777626188,1), (94364881,1711084870063,0),
  (117879300,11952419964269,1)
])

set_option maxRecDepth 4096 in
private def orb77 : Orbit := (14874452121375, 11050938017519, [
  (4365900,2236447871519,0), (6985440,5872425056744,1), (7523161,8718691635838,1), (13136461,9426998879713,1), (43659000,12152749285769,0), (46192561,6987273928588,0),
  (46278540,914274349619,1), (46816261,13676842342963,0), (47151720,2126266744694,0), (66275701,8199266323663,1), (71889001,8907573567538,0), (77502301,9615880811413,0),
  (78586200,1134636603269,0), (82117681,2595769016563,0), (85485661,11945424635713,1), (85571640,10830575763869,0), (86444820,12042568158944,1), (104570881,5428997992063,1),
  (117879300,11050938017519,1)
])

set_option maxRecDepth 4096 in
private def orb78 : Orbit := (14874452121375, 13428981468163, [
  (10228680,7117176917188,0), (11494019,9788863292069,0), (15841980,7825484161063,1), (16839900,679451078413,0), (27068580,9242098648813,1), (49913939,3618720189869,0),
  (90080219,14747013999194,1), (117879300,13428981468163,1)
])

set_option maxRecDepth 4096 in
private def orb79 : Orbit := (14874452121375, 14381079105254, [
  (6112260,7990573749404,0), (40166280,10634920793204,1), (45405360,3032423042279,0), (53813041,13800416086333,0), (65039641,342578452708,0), (66411781,9109848115783,1),
  (72025081,9818155359658,0), (72541861,7711222383433,1), (78586200,4464777691004,1), (82253761,3506350808683,1), (83251681,11234769847408,1), (84698460,12948724456529,1),
  (93106141,3884114672083,0), (112515480,6935982964079,0), (117879300,14381079105254,1)
])

set_option maxRecDepth 4096 in
private def orb80 : Orbit := (14874452121375, 11198990925599, [
  (17418121,12782864006173,0), (23031421,13491171250048,0), (39293100,6240840218474,0), (89624748,14288407759319,0), (117879300,11198990925599,0)
])

set_option maxRecDepth 4096 in
private def orb81 : Orbit := (14874452121375, 13750209327808, [
  (12911519,12344874644579,0), (18275339,4915518664379,0), (19148519,6127511059454,1), (24387599,13399465429904,1), (58441619,1169360352329,0), (63261000,12288622951558,0),
  (78211980,7753207996333,0), (91327500,955707049558,1), (91497719,2428573230329,1), (96424020,3770947269658,0), (101039400,11625287596183,1), (106652700,12333594840058,0),
  (117879300,13750209327808,1)
])

set_option maxRecDepth 4096 in
private def orb82 : Orbit := (14874452121375, 6691581191849, [
  (50331648,10682479972319,1), (57221521,5380633362673,0), (107553169,13518550050238,0), (117879300,6691581191849,0)
])

set_option maxRecDepth 4096 in
private def orb83 : Orbit := (14874452121375, 7052117585158, [
  (6130080,5653491852808,1), (16839900,9177039316783,1), (21081060,1118076897583,0), (21098999,14147838538079,1), (22969980,7778413584433,1), (65755919,1760331850754,0),
  (99685199,4231537123829,0), (111161279,5286127909154,1), (112782780,4236877365058,0), (117879300,7052117585158,0)
])

set_option maxRecDepth 4096 in
private def orb84 : Orbit := (14874452121375, 14597921723338, [
  (28991639,3588670791644,1), (31611179,7224647976869,0), (64365840,14786803655038,0), (71777459,3478489664819,1), (74594520,8474999104063,0), (117879300,14597921723338,0)
])

set_option maxRecDepth 4096 in
private def orb85 : Orbit := (14874452121375, 7089091802654, [
  (27817020,1076350310204,1), (31729201,1882385696683,1), (33180840,8521446451379,0), (42439021,5405933160658,1), (42955801,3299000184433,1), (46680181,12221422862833,0),
  (48052321,6114240404533,0), (52293481,12929730106708,0), (59278921,7530854892283,0), (59795701,5423921916058,1), (67110120,10992651724454,1), (69133381,180199716958,0),
  (72473940,3563295744254,0), (78586200,12047242509779,0), (117879300,7089091802654,1)
])

set_option maxRecDepth 4096 in
private def orb86 : Orbit := (14874452121375, 5089471491673, [
  (19323479,8494545085349,1), (58616579,3536394378224,0), (106652700,3672857003923,1), (117879300,5089471491673,0)
])

set_option maxRecDepth 4096 in
private def orb87 : Orbit := (14874452121375, 12959240908798, [
  (16839900,209710519048,0), (67171548,12110334462613,0), (79028579,381207564599,0), (117879300,12959240908798,1)
])

set_option maxRecDepth 4096 in
private def orb88 : Orbit := (14874452121375, 6061715134813, [
  (997920,13790134173538,0), (10019819,4039411765019,0), (12639359,7675388950244,1), (62971007,2982011643689,1), (71351280,851721852088,1), (88191180,2976643583713,0),
  (91225559,12633539657369,0), (92098739,13845532052444,0), (96424020,10956905198038,1), (117879300,6061715134813,0)
])

set_option maxRecDepth 4096 in
private def orb89 : Orbit := (14874452121375, 10684424139958, [
  (11357939,3423065219204,0), (16597019,10695019589654,0), (34054020,1098666106183,0), (45280620,2515280593933,0), (50651039,13339366633454,1), (50893920,3223587837808,0),
  (56507220,3931895081683,0), (89944139,8381215926329,0), (117879300,10684424139958,0)
])

set_option maxRecDepth 4096 in
private def orb90 : Orbit := (14874452121375, 174868363454, [
  (2891581,6770545569433,0), (11476080,1229459148779,1), (13601401,10294093033408,0), (14118181,8187160057183,0), (17842561,2235130614208,0), (18216781,3273981238558,1),
  (68548429,2159669548423,0), (78586200,5133019070579,0), (83950020,12578115211754,0), (84823200,13790107606829,0), (117879300,174868363454,1)
])

set_option maxRecDepth 4096 in
private def orb91 : Orbit := (14874452121375, 7264786624048, [
  (30039779,13903436765849,1), (80371427,12485443865819,1), (117879300,7264786624048,0)
])

set_option maxRecDepth 4096 in
private def orb92 : Orbit := (14874452121375, 14656865804519, [
  (4365900,5842375658519,1), (6985440,9478352843744,0), (7858620,10690345238819,1), (16595161,1292819643838,1), (19838401,379890307288,1), (25451701,1088197551163,0),
  (41293681,10359152365438,1), (42291601,3213119282788,0), (46278540,4520202136619,0), (90191761,2315930107213,1), (117879300,14656865804519,0)
])

set_option maxRecDepth 4096 in
private def orb93 : Orbit := (14874452121375, 2911356725923, [
  (5613300,3619663969798,0), (7076279,9396027032099,1), (46369379,4437876324974,1), (96701027,13837666785944,1), (117879300,2911356725923,0)
])

set_option maxRecDepth 4096 in
private def orb94 : Orbit := (14874452121375, 1839992433463, [
  (3193139,1585377576644,1), (7559039,7645339552019,0), (11051759,12493309132319,0), (22453200,4673221408963,0), (38669400,108574726213,0), (46852139,2687188844894,0),
  (50344859,7535158425194,0), (55509300,2233496457838,1), (63367920,9174907447813,0), (68981220,9883214691688,0), (74594520,10591521935563,1), (77962500,5066725433338,0),
  (80207820,11299829179438,0), (81779339,6543528283769,1), (89637959,2577007718069,1), (117879300,1839992433463,0)
])

set_option maxRecDepth 4096 in
private def orb95 : Orbit := (14874452121375, 1309590877379, [
  (1093381,1828001707408,1), (33929280,3780796150454,0), (39293100,11225892291629,1), (84698460,14751688350029,0), (85809661,10345677389308,1), (89534041,4393647946333,1),
  (96519481,13869224853283,0), (102649561,12470599120933,0), (117879300,1309590877379,0)
])

set_option maxRecDepth 4096 in
private def orb96 : Orbit := (14874452121375, 3514749708808, [
  (925139,408108930629,0), (34854419,2879314203704,1), (40218239,10324410344879,1), (41091419,11536402739954,1), (46330499,3933904989029,1), (80384519,6578252032829,1),
  (85623599,13850206403279,1), (85714200,4886392308058,0), (90810720,7701632528158,1), (101039400,1389827977183,0), (102037320,9118247015908,0), (102554100,7011314039683,0),
  (106278480,1059284596708,1), (108167400,7719621283558,0), (111891780,1767591840583,1), (112266000,2806442464933,0), (113440619,7837464910829,1), (117879300,3514749708808,1)
])

set_option maxRecDepth 4096 in
private def orb97 : Orbit := (14874452121375, 1334965924769, [
  (2619540,4970943109994,0), (24589861,2212343672338,1), (29579461,11105534623213,1), (42785820,1224784797944,1), (48664681,4589107979563,1), (49662601,12317527018288,0),
  (55275901,13025834262163,1), (63259261,480925965088,1), (65504581,6714029711188,0), (74220300,233154656519,0), (78586200,6293116631894,0), (81205740,9929093817119,1),
  (103176061,12128645086588,0), (108789361,12836952330463,1), (117879300,1334965924769,0)
])

set_option maxRecDepth 4096 in
private def orb98 : Orbit := (14874452121375, 4014036717629, [
  (873180,5226029112704,0), (6112260,12497983483154,0), (27125161,12464999854183,1), (30849541,6512970411208,0), (32221681,405787952908,0), (33929280,6485241990704,0),
  (38351761,13881614341933,0), (39293100,13930338131879,1), (49061581,2530709684533,1), (54674881,3239016928408,1), (64529341,10762813874458,0), (70516861,12509971742683,1),
  (73222380,1527091283579,0), (79459380,10184179819829,1), (81743461,13926586230433,1), (117879300,4014036717629,0)
])

set_option maxRecDepth 4096 in
private def orb99 : Orbit := (14874452121375, 969306453838, [
  (2966339,6743857605269,1), (16216200,11279111892463,0), (37893539,10600197044144,0), (38669400,14112340867963,1), (40914720,5470992492688,1), (45752159,6633676478444,1),
  (77186639,5642046337019,0), (81552539,11702008312394,0), (95426100,13010529599713,0), (117879300,969306453838,1)
])

set_option maxRecDepth 4096 in
private def orb100 : Orbit := (14874452121375, 10541910751079, [
  (6237000,4324547165954,0), (9015181,292193939683,1), (12739561,9214616618083,0), (14628481,1000501183558,1), (29579461,11339538349708,1), (39293100,5583760043954,1),
  (46793581,14503310705683,0), (50769180,6638350829279,0), (101100828,4138579593149,1), (117879300,10541910751079,1)
])

set_option maxRecDepth 4096 in
private def orb101 : Orbit := (14874452121375, 5790099245099, [
  (44974321,8205463438048,0), (61814221,10330385169673,1), (112145869,12353902566238,0), (117879300,5790099245099,0)
])

set_option maxRecDepth 4096 in
private def orb102 : Orbit := (14874452121375, 14228759992708, [
  (1372140,8121577534408,1), (1888920,6014644558183,1), (5987520,1101465739558,0), (17878439,13246356591329,1), (22827420,3226387471183,0), (29354519,14300947376654,1),
  (57171539,8288205884204,1), (62535359,858849904004,1), (63408539,2070842299079,0), (68647619,9342796669529,0), (95426100,11395531017208,0), (101828459,10775151318254,0),
  (102411540,5996655802783,1), (102701639,11987143713329,1), (102928320,3889722826558,1), (108024840,6704963046658,1), (112640220,14559303373183,1), (114154920,5306337314308,1),
  (117879300,14228759992708,0)
])

set_option maxRecDepth 4096 in
private def orb103 : Orbit := (14874452121375, 4888617298349, [
  (15887221,3084933995173,1), (32727121,5209855726798,1), (83058769,3059119761238,0), (117879300,4888617298349,0)
])

set_option maxRecDepth 4096 in
private def orb104 : Orbit := (14874452121375, 5281453558319, [
  (8226241,12575342145088,1), (13839541,13283649388963,0), (17082781,12370720052413,1), (19452841,13991956632838,1), (25066141,14700263876713,0), (31434480,4289823416894,0),
  (41906041,1950733486963,1), (44151361,8183837233063,1), (70727580,14206124831144,1), (77713020,9027611870369,0), (93049441,140614974838,0), (110020680,9247974124019,1),
  (114386580,433483978019,1), (117879300,5281453558319,1)
])

set_option maxRecDepth 4096 in
private def orb105 : Orbit := (14874452121375, 923617029673, [
  (50331648,11942356460113,1), (98930279,12551213845724,0), (117879300,923617029673,0)
])

set_option maxRecDepth 4096 in
private def orb106 : Orbit := (14874452121375, 6788251102663, [
  (11226600,8204865590413,1), (19209960,10534409414713,1), (22453200,9621480078163,1), (33584339,13084280630744,0), (72877439,8126129923619,1), (103409460,6284565951463,0),
  (105185099,8346492177269,1), (112170539,3167979216494,0), (117879300,6788251102663,0)
])

set_option maxRecDepth 4096 in
private def orb107 : Orbit := (24350029028325, 11555120692177, [
  (97319,252426118976,1), (249480,4597969541227,1), (346799,21123879571826,1), (498960,21990847418602,1), (641520,18015332475202,0), (891000,11058181324252,1),
  (997920,8076545116702,0), (1389960,21493908050677,1), (1496880,18512271843127,0), (1639440,14536756899727,0), (1746360,11555120692177,0)
])

set_option maxRecDepth 4096 in
private def orb108 : Orbit := (24350029028325, 19969698764077, [
  (142560,15994183820677,1), (498960,6055396462177,0), (709679,12186827698076,1), (748440,23448274339552,1), (959159,8708252122601,0), (997920,16491123188602,0),
  (1140480,12515608245202,1), (1247400,9533972037652,0), (1389960,5558457094252,0), (1496880,2576820886702,1), (1639440,22951334971627,1), (1746360,19969698764077,1)
])

set_option maxRecDepth 4096 in
private def orb109 : Orbit := (24350029028325, 13039284953726, [
  (84121,693165337927,1), (226681,21067679422852,0), (333601,18086043215302,1), (583081,11128892064352,0), (832561,4171740913402,1), (1082041,21564618790777,0),
  (1224601,17589103847377,0), (1474081,10631952696427,1), (1496880,16517860529201,0), (1581001,7650316488877,1), (1746360,13039284953726,1)
])

set_option maxRecDepth 4096 in
private def orb110 : Orbit := (24350029028325, 14041781719027, [
  (476399,19790196446051,0), (605880,21495872237902,1), (725879,16311620870576,0), (855360,14538721086952,0), (997920,10563206143552,1), (1104840,7581569936002,0),
  (1247400,3606054992602,1), (1354320,624418785052,0), (1603800,18017296662427,0), (1746360,14041781719027,0)
])

set_option maxRecDepth 4096 in
private def orb111 : Orbit := (24350029028325, 13796258315902, [
  (29279,18923989879826,0), (249480,6839107164952,1), (278759,15445414304351,1), (498960,24231985042327,0), (641520,20256470098927,0), (891000,13299318947977,1),
  (1247400,3360531589477,1), (1746360,13796258315902,1)
])

set_option maxRecDepth 4096 in
private def orb112 : Orbit := (24350029028325, 7994049253252, [
  (142560,4018534309852,0), (392040,21411412187227,0), (498960,18429775979677,1), (748440,11472624828727,0), (891119,12860543916251,1), (997920,4515473677777,1),
  (1140480,539958734377,1), (1140599,9381968340776,0), (1496880,14951200404202,1), (1746360,7994049253252,0)
])

set_option maxRecDepth 4096 in
private def orb113 : Orbit := (24350029028325, 15569919380077, [
  (142560,11594404436677,0), (392040,4637253285727,0), (498960,1655617078177,0), (641520,22030131163102,1), (748440,19048494955552,0), (800399,19405215749951,1),
  (997920,12091343804602,0), (1049879,15926640174476,1), (1247400,5134192653652,1), (1496880,22527070531027,0), (1746360,15569919380077,0)
])

set_option maxRecDepth 4096 in
private def orb114 : Orbit := (24350029028325, 1916853979102, [
  (249480,19309731856477,1), (498960,12352580705527,0), (748440,5395429554577,1), (891000,1419914611177,1), (997920,22788307431952,0), (1140480,18812792488552,1),
  (1247400,15831156281002,1), (1322039,10358169391601,1), (1389960,11855641337602,0), (1496880,8874005130052,0), (1571519,6879593816126,0), (1746360,1916853979102,1)
])

set_option maxRecDepth 4096 in
private def orb115 : Orbit := (24350029028325, 17962299420127, [
  (249480,11005148269177,0), (392040,7029633325777,0), (498960,4047997118227,1), (748440,21440874995602,1), (891000,17465360052202,0), (997920,14483723844652,1),
  (1231319,24313719625226,0), (1247400,7526572693702,0), (1389960,3551057750302,0), (1480799,20835144049751,1), (1496880,569421542752,1), (1746360,17962299420127,0)
])

set_option maxRecDepth 4096 in
private def orb116 : Orbit := (24350029028325, 9861991304227, [
  (106920,6880355096677,0), (113519,2259825462926,1), (356400,24273232974052,0), (605880,17316081823102,1), (997920,6383415728752,0), (1104840,3401779521202,0),
  (1354320,20794657398577,1), (1603800,13837506247627,0), (1610399,5738401038401,1), (1746360,9861991304227,1)
])

set_option maxRecDepth 4096 in
private def orb117 : Orbit := (24350029028325, 8019583687177, [
  (106920,5037947479627,1), (249480,1062432536227,0), (294959,15940389485051,0), (356400,22430825357002,1), (498960,18455310413602,1), (544439,12461813909576,1),
  (605880,15473674206052,0), (855360,8516523055102,0), (1247400,21933885989077,0), (1354320,18952249781527,1), (1603800,11995098630577,0), (1746360,8019583687177,1)
])

set_option maxRecDepth 4096 in
private def orb118 : Orbit := (193367877577875, 45660352432382, [
  (972119,170156243304391,1), (27478440,6109825091057,0), (32343300,75476714507882,0), (44692560,132566278364207,0), (49183200,47852731996757,0), (67209059,173839440972541,0),
  (67529819,101754000895891,1), (68331719,114908278282141,0), (82863000,185972644552382,0), (101039400,73284334943507,0), (101209619,74130018384766,0), (102011519,87284295771016,0),
  (108747479,120433074784366,1), (117879300,45660352432382,0)
])

set_option maxRecDepth 4096 in
private def orb119 : Orbit := (193367877577875, 119677024459336, [
  (22922881,126969823690397,0), (24698520,176766588315661,0), (33679800,92053041948211,1), (41538420,66270658271161,0), (73442581,44097876157022,1), (78681661,74177323780247,1),
  (84199500,147301006970461,0), (95521561,46553341269122,1), (112361461,18929358757997,1), (117879300,119677024459336,1)
])

set_option maxRecDepth 4096 in
private def orb120 : Orbit := (193367877577875, 75156020504252, [
  (50331648,142746974506187,0), (60657779,147054420595426,0), (110989427,76519412399956,1), (117879300,75156020504252,1)
])

set_option maxRecDepth 4096 in
private def orb121 : Orbit := (193367877577875, 123045212712766, [
  (7537860,169348269112366,1), (8937421,62340461427932,0), (9311641,23053019634332,1), (16519140,84634722744916,0), (31978681,19019041235882,1), (33359040,167506670278291,0),
  (42617221,7092496405682,0), (42991441,161172932189957,1), (48818581,184762936302632,1), (50519700,178293177735016,1), (58057560,31228356556741,0), (65658481,157138953791507,0),
  (84199500,150669195223891,0), (93511141,78300984656582,1), (100718640,112258705256041,0), (108577260,86476321578991,1), (109976821,89964443939057,0), (117879300,123045212712766,0)
])

set_option maxRecDepth 4096 in
private def orb122 : Orbit := (193367877577875, 181039388772586, [
  (17962560,11612296037686,0), (22310521,24313427022572,0), (34285561,120690432672497,1), (34802460,94484243571061,0), (39150421,190057322089322,0), (67359600,125791423750336,0),
  (67965361,65442467650247,1), (72830221,134809357067072,0), (102162060,39236278548811,1), (117879300,181039388772586,0)
])

set_option maxRecDepth 4096 in
private def orb123 : Orbit := (193367877577875, 66377833569391, [
  (801900,79532110955641,1), (2891581,74922120467882,0), (19731481,47298137956757,0), (41217660,85056907457866,1), (47584141,161828046399707,1), (52074781,77114500032257,0),
  (67038840,83215308623791,1), (84199500,94001816080516,0), (114569521,90619558148807,1), (117879300,66377833569391,1)
])

set_option maxRecDepth 4096 in
private def orb124 : Orbit := (193367877577875, 78961991428007, [
  (1584479,114537046896616,1), (10638540,67035446597807,1), (15503400,136402336014632,0), (18424379,4041116852116,1), (27478440,39411464086682,1), (27852660,124022293082,1),
  (32343300,108778353503507,0), (44245559,2199518018041,1), (44566319,123481955519266,0), (50519700,189457921472507,1), (61406219,12986025474766,1), (62208119,26140302861016,1),
  (77925359,167943413084791,1), (78372360,110619952337582,1), (79048019,109012250394391,0), (84199500,134209956450257,0), (99702900,191650301036882,1), (111925919,68233990497016,1),
  (112727819,81388267883266,0), (117879300,78961991428007,1)
])

set_option maxRecDepth 4096 in
private def orb125 : Orbit := (193367877577875, 59218882657622, [
  (2047799,11284738932811,1), (4864860,128585772074447,0), (52765020,127358039518397,1), (81756659,81265494627661,1), (85124639,97839884134336,1), (117879300,59218882657622,1)
])

set_option maxRecDepth 4096 in
private def orb126 : Orbit := (193367877577875, 109877073621002, [
  (19323479,71825472175801,0), (53003279,44201489664676,0), (101039400,137501056132127,1), (117879300,109877073621002,0)
])

set_option maxRecDepth 4096 in
private def orb127 : Orbit := (193367877577875, 67458044110801, [
  (5170921,28096983103877,1), (38850721,166216895659502,1), (67359600,12210079088551,1), (117691248,5876263448581,0), (117879300,67458044110801,0)
])

set_option maxRecDepth 4096 in
private def orb128 : Orbit := (193367877577875, 14989773741286, [
  (4490640,166000878135436,1), (11900401,13940785368197,1), (18636361,80238343394897,1), (21330540,55504948090936,0), (44906400,171525674637661,1), (52316161,24990378372647,1),
  (59800561,12713052812147,0), (62420101,124436715412697,0), (67359600,153109686296911,1), (79260001,96812732901572,1), (88690140,256983068686,0), (93480361,150832965367772,1),
  (95426100,33405762082036,1), (105530040,83128930602061,1), (112939801,41564767879322,1), (117879300,14989773741286,1)
])

set_option maxRecDepth 4096 in
private def orb129 : Orbit := (193367877577875, 59362037244197, [
  (27800939,180085833645061,1), (33679800,4114072221947,1), (40415760,70411630248647,0), (45654840,100491077871872,1), (47900160,58134304688147,0), (56990099,1450746739786,0),
  (60358079,18025136246461,1), (73829999,84322694273161,1), (77197979,100897083779836,1), (85056599,75114700102786,1), (90935460,180907560293147,1), (95160539,124837868622811,0),
  (98419860,168630234732647,0), (101896499,157986647636161,0), (113014440,183363025405247,0), (117879300,59362037244197,1)
])

set_option maxRecDepth 4096 in
private def orb130 : Orbit := (193367877577875, 36236505640022, [
  (6368339,24452534548786,0), (11981639,116532476252536,1), (22078980,38691970752122,1), (23208239,107324482082161,1), (33679800,174356418195647,0), (40048139,190196429615536,1),
  (50519700,146732435684522,0), (56888039,79700499571036,0), (66991979,129423668091061,0), (73727939,162572447104411,1), (82709219,77858900736961,0), (84199500,91484470662272,0),
  (101039400,63860488151147,0), (108523800,51583162590647,1), (111143340,163306825191197,1), (117879300,36236505640022,0)
])

set_option maxRecDepth 4096 in
private def orb131 : Orbit := (193367877577875, 15868184521877, [
  (30039779,145198263667801,0), (80371427,76956155206456,1), (117879300,15868184521877,1)
])

set_option maxRecDepth 4096 in
private def orb132 : Orbit := (193367877577875, 160825475878411, [
  (1932541,53541226173122,0), (6797401,122908115589947,0), (30373261,161581691105522,0), (33679800,133201493367286,1), (37857661,149304365545022,0), (42661080,48487946999836,0),
  (57317101,40036168056572,0), (64053061,106333726083272,0), (72972900,4289574982036,0), (77463540,155300679376186,0), (80892961,78709743572147,1), (94303440,44804749331686,0),
  (101039400,77953528345036,1), (117879300,160825475878411,0)
])

set_option maxRecDepth 4096 in
private def orb133 : Orbit := (193367877577875, 5932285674002, [
  (40756079,67239672707551,0), (50519700,116428215718502,0), (57595979,150111620240926,1), (107927627,178171300612831,0), (117879300,5932285674002,0)
])

set_option maxRecDepth 4096 in
private def orb134 : Orbit := (193367877577875, 19976409197432, [
  (1458119,88347036600166,0), (1778879,16261596523516,0), (6201360,4278971516507,0), (9316739,62564652923116,0), (17214120,146432862470582,0), (21704760,61719316103132,1),
  (33679800,158096321753057,0), (35458679,182005491590266,0), (36260579,1791891398641,0), (38544660,34095333592007,1), (51977819,143595001622416,0), (67359600,102848356730807,0),
  (67733820,63560914937207,0), (68817719,33099071577916,1), (69940379,167535786465391,0), (107240760,31902954027632,0), (110356139,173060582967616,0), (117879300,19976409197432,1)
])

set_option maxRecDepth 4096 in
private def orb135 : Orbit := (193367877577875, 145758337469432, [
  (4864860,21757349308382,0), (12174419,74043709687291,1), (16839900,118134354958307,1), (17214120,78846913164707,1), (23041260,102436917277382,0), (34054020,51222930653582,1),
  (45854219,46419727176166,1), (50519700,62886389936057,0), (53712839,20637343499116,0), (62694119,129291674709541,0), (63014879,57206234632891,0), (80656679,153232459552516,1),
  (87392639,186381238565866,0), (117879300,145758337469432,1)
])

set_option maxRecDepth 4096 in
private def orb136 : Orbit := (193367877577875, 136026664731301, [
  (11294521,98630946353627,1), (44974321,43382981331377,1), (67359600,80778699709051,0), (117691248,103488280701331,1), (117879300,136026664731301,0)
])

set_option maxRecDepth 4096 in
private def orb137 : Orbit := (193367877577875, 192489817764932, [
  (6201360,176792380084007,1), (21359819,51660640854166,0), (21680579,172943078355391,1), (29218439,25878257177116,0), (33679800,137241852742682,1), (34054020,97954410949082,0),
  (71879519,106908605876416,1), (72200279,34823165799766,0), (90400860,38672467528382,1), (117879300,192489817764932,0)
])

set_option maxRecDepth 4096 in
private def orb138 : Orbit := (193367877577875, 191324681865661, [
  (6389161,162564362420147,1), (13873561,150287036859647,1), (28066500,71620757650786,1), (40068961,107316397397897,1), (47553361,95039071837397,1), (50519700,53204769310036,0),
  (67012801,179138751926822,1), (71850240,93719943659686,0), (78586200,126868722673036,0), (117879300,191324681865661,0)
])

set_option maxRecDepth 4096 in
private def orb139 : Orbit := (193367877577875, 91369712766676, [
  (32727121,70461035334377,0), (50519700,146617677788926,1), (66406921,15213070312127,1), (116738569,145476617046812,1), (117879300,91369712766676,1)
])

set_option maxRecDepth 4096 in
private def orb140 : Orbit := (193367877577875, 67178601184382, [
  (9161219,43667207631391,1), (26001119,126539155164766,0), (29189160,96644182529582,1), (35016300,120234186642257,0), (50378879,62346281519866,0), (62868960,41396217507332,0),
  (77322719,1573519995391,1), (100898579,117594246542116,1), (102375900,9738256597757,1), (117879300,67178601184382,0)
])

set_option maxRecDepth 4096 in
private def orb141 : Orbit := (193367877577875, 113643595898176, [
  (18949021,117738444138002,0), (69280669,53105513472062,0), (117879300,113643595898176,0)
])

set_option maxRecDepth 4096 in
private def orb142 : Orbit := (193367877577875, 12159845257247, [
  (2456039,128739437694211,0), (10314659,102957054017161,0), (20418599,152680222537186,0), (50519700,122655775301747,1), (52765020,80299002118022,1), (55384560,192022664718572,1),
  (70938299,14560309981561,1), (83287559,139789030698661,1), (86655539,156363420205336,0), (89064360,136774699696322,1), (95800320,9704380145147,0), (100127459,29293100654161,0),
  (101039400,39783827768372,1), (103284720,190794932162522,0), (103495439,45867490160836,1), (117879300,12159845257247,1)
])

set_option maxRecDepth 4096 in
private def orb143 : Orbit := (193367877577875, 68561547601891, [
  (7537860,114864604001491,1), (18122821,156130979123807,1), (33359040,113023005167416,0), (33679800,40937565090766,1), (35336941,89219554819082,1), (74843881,57561593909507,0),
  (83878740,168270970189666,0), (84199500,96185530113016,1), (91683781,29937611398382,0), (102322321,18011066568182,0), (108523681,2313628887257,0), (117879300,68561547601891,0)
])

set_option maxRecDepth 4096 in
private def orb144 : Orbit := (193367877577875, 143499406620257, [
  (5370419,33783301974766,1), (16839900,115875424109132,0), (39050219,6159319463641,0), (46029060,145341005454332,1), (62626079,122180046010366,0), (67359600,33003476575757,1),
  (89569919,61407284485891,1), (101039400,171123389131382,0), (106409819,144279232019266,0), (117879300,143499406620257,1)
])

set_option maxRecDepth 4096 in
private def orb145 : Orbit := (193367877577875, 193087831896647, [
  (2619540,111443616919322,0), (14594580,14452744991372,0), (26236019,79933429067836,0), (33679800,137839866874397,0), (39707939,146230987094536,1), (90039587,177762772778116,1),
  (90227639,8111074538911,1), (93595619,24685464045586,0), (94718279,159122178933061,1), (98794080,69700710013622,1), (117879300,193087831896647,1)
])

set_option maxRecDepth 4096 in
private def orb146 : Orbit := (193367877577875, 178855674740086, [
  (16839900,68359744695586,1), (17962560,9428582005186,0), (29692861,27555029186372,0), (48778081,150942151069397,1), (51397621,69297936092072,0), (63372661,165674941741997,0),
  (67359600,123607709717836,1), (80831520,189905267744536,0), (92058120,180697273574161,1), (97052461,110426976719747,1), (108653281,52723546585397,1), (117879300,178855674740086,0)
])

set_option maxRecDepth 4096 in
private def orb147 : Orbit := (193367877577875, 188447447986141, [
  (16519140,150036958018291,0), (16839900,77951517941641,1), (22715521,22269308931557,0), (23089741,176349744715832,0), (33359040,39541027973791,0), (34481700,173977742861266,1),
  (39555421,188013203998307,0), (41217660,13758644296741,0), (50519700,50327535430516,0), (61260181,36388233326132,0), (62596681,144691783806257,0), (68161500,146353760350141,0),
  (73235221,132765238976057,0), (78100081,8764250815007,0), (91737360,69006609318991,0), (94939981,174508145881757,0), (96276481,89443818784007,0), (100718640,177660940529416,1),
  (101841300,118729777839016,0), (107289241,38229832160207,0), (113116381,61819836272882,1), (117879300,188447447986141,1)
])

set_option maxRecDepth 4096 in
private def orb148 : Orbit := (193367877577875, 69478364019752, [
  (16261679,97702483460926,1), (33101579,180574430994301,1), (50519700,179974294064252,0), (100851348,174956756485562,1), (117879300,69478364019752,0)
])

set_option maxRecDepth 4096 in
private def orb149 : Orbit := (223116781820625, 130228938267014, [
  (48212939,36854138835307,0), (98544587,32085687297142,1), (148876235,114630386930902,1), (196465500,105438184731389,1), (246797148,168605653857059,1), (288149400,34371357929264,1),
  (338481048,23166566448059,1), (388812696,46756950250079,0), (392931000,80647431195764,1), (423306119,171920460161782,1), (473637767,53114542359742,1), (476694839,102254507686432,1),
  (484614900,9580604393639,1), (534946548,221492594733059,1), (578340119,189459496676782,1), (589396500,55856677660139,0), (589834019,30731216216032,0), (605658179,113151196269982,0),
  (643222739,184182045561307,1), (693554387,179413594023142,0), (712453439,42756699200932,0), (746739119,146961062044282,1), (797070767,134401230823492,0), (844303619,65674373580532,1),
  (894635267,169985237599117,1), (944966915,138492470969002,0), (965051939,202125829072807,0), (1015383587,48612856320892,1), (1060913700,40982225538764,0), (1074011400,158325125607389,1),
  (1096902119,1926721631782,1), (1147233767,106237585650367,0), (1150290839,155377550977057,1), (1200622487,1864578225142,0), (1250954135,158781538465777,0), (1279254179,166274239560607,1),
  (1329585827,123965504097067,1), (1360727219,84090361921282,0), (1386049439,95879742491557,0), (1436381087,165483551560267,0), (1486712735,99283729980277,0), (1537044383,55503330594337,1),
  (1587376031,127871096093947,1), (1637707679,102390115121857,1), (1688039327,163258947998317,0), (1738370975,91458020532952,1), (1768189500,130228938267014,0)
])

set_option maxRecDepth 4096 in
private def orb150 : Orbit := (223116781820625, 204351537605932, [
  (9355500,28455238710307,0), (59687148,7812865935892,0), (99168300,80161667513182,0), (149499948,59519294738767,0), (199831596,172048067818777,0), (250163244,46840331720962,1),
  (300494892,33371337943072,1), (317842261,51564839696264,0), (330939961,168907739764889,0), (351766800,16414015564432,0), (384448680,163521560036782,1), (434780328,28841720998492,1),
  (485111976,27333027814627,1), (535443624,11204607273562,0), (585775272,106814929052422,0), (636106920,13742399507707,1), (686438568,54641447520292,0), (707881680,138562161919282,0),
  (758213328,110128409462242,0), (808544976,214865802859627,1), (858876624,81866687079187,1), (909208272,60606313618672,1), (959539920,73779870655207,1), (1009871568,220925005249042,0),
  (1025118061,140811552424514,1), (1025362800,69537058855057,0), (1075694448,48894686080642,1), (1126026096,161423459160652,1), (1128879180,32316075338032,1), (1179210828,3882322880992,1),
  (1221583561,116020798888889,1), (1271915209,74244010952684,0), (1279832400,104480216219557,0), (1313267461,44953972086764,1), (1363599109,151921705364309,1), (1408795740,115376904803107,0),
  (1418049061,91230045353264,1), (1468380709,49453257417059,1), (1490268780,33193027163782,1), (1509732961,20163218551139,0), (1560064609,127130951828684,0), (1610396257,175414101998204,1),
  (1614514561,66439291817639,1), (1645570080,192326054621032,1), (1695901728,206390736796492,1), (1746233376,130509783005752,1), (1768189500,204351537605932,1)
])

set_option maxRecDepth 4096 in
private def orb151 : Orbit := (223116781820625, 50326783418782, [
  (50331648,117598497886117,0), (100663296,81696308690377,0), (150994944,204905641223062,1), (201326592,136485443560672,0), (251658240,55759297199707,0), (301989888,172500413341042,1),
  (352321536,169800036837427,0), (402653184,165330004585987,0), (452984832,169798141779472,0), (503316480,138637665187507,0), (553648128,132598774950967,1), (576298800,103213724294782,0),
  (614718720,136488424595932,0), (665050368,169053084113392,1), (672818281,62225843588264,1), (723149929,126275197227059,0), (764502181,214275798606764,1), (798086520,214166119007557,0),
  (848418168,172358517918142,0), (869283781,37435090052639,1), (919615429,101484443691434,1), (928920960,100636835083732,1), (960967681,189485045071139,1), (1011299329,179162138103059,0),
  (1061630977,176295986511329,1), (1065749281,12644336517014,0), (1116080929,76693690155809,1), (1119915720,8993120698432,1), (1154201400,113197483541782,0), (1204533048,63598502769742,1),
  (1219084020,107920032426307,1), (1269415668,66112431336892,0), (1319747316,144247708405027,1), (1370078964,158377725380962,1), (1406799900,49449831593032,0), (1418293800,113838332952907,1),
  (1468625448,106737786813367,0), (1518957096,219580118831377,0), (1537266481,220886666216264,0), (1587598129,61819238034434,1), (1637929777,133325347049579,0), (1640081520,1673945845057,0),
  (1690413168,182983126576267,1), (1740744816,38001621823777,0), (1768189500,50326783418782,0)
])

set_option maxRecDepth 4096 in
private def orb152 : Orbit := (223116781820625, 10118573315182, [
  (50331648,88541227515142,0), (100663296,204009615638902,1), (150994944,64985688835462,0), (166527900,92046111190057,1), (210436380,161948166080032,0), (252598500,169487703187057,1),
  (302930148,24793575566392,0), (353261796,140261963690152,1), (365737680,97964411716657,0), (416069328,136721860259617,1), (419126400,28298459241307,1), (469458048,32348852834392,0),
  (519789696,73444980351277,1), (570121344,83165574761587,1), (618336180,34216759767907,1), (668667828,72974208310867,1), (718999476,148777390777627,1), (769331124,193205040137812,0),
  (775241280,150446605596157,1), (825572928,146705619506617,1), (875904576,180010367340877,1), (906218161,25186694037014,1), (943640280,107948170963657,0), (993971928,104207184874117,0),
  (997902061,177236649055514,1), (1048233709,199543469073059,1), (1098565357,110252635195079,0), (1102683661,395940501389,0), (1153015309,97075021125809,0), (1194367561,152445895519889,0),
  (1196238780,44200519014907,1), (1246570428,40459532925367,1), (1296902076,73764280759627,1), (1299149161,198721968786389,1), (1347192000,116364659896432,1), (1397523648,194787314096392,0),
  (1447855296,87138920399527,1), (1498186944,171231775416712,0), (1548518592,200387199773197,0), (1598850240,132575762171107,0), (1649181888,124657603023817,1), (1699513536,108415399885327,1),
  (1749845184,103631808695887,0), (1768189500,10118573315182,0)
])

set_option maxRecDepth 4096 in
private def orb153 : Orbit := (223116781820625, 79667559514514, [
  (50331648,74048036616434,0), (85152179,117812585839357,1), (135483827,122243729571442,0), (166625219,35628708200032,1), (216956867,186679451414242,0), (267288515,91690999839127,0),
  (310432619,130373234297407,1), (337750679,54064933890607,0), (388082327,58496077622692,0), (419223719,194997838071907,1), (444545939,206787218642182,0), (471517200,64793107393139,1),
  (478831619,87874799664907,1), (484614900,182136007461764,0), (534946548,102144223956809,1), (574525019,131014083708532,0), (624856667,207692566315867,0), (675188315,38331854133877,1),
  (706499939,190260049618432,1), (731430119,24127147716157,1), (781761767,58307195690992,0), (832093415,69564830697127,0), (882383339,96291288597682,1), (932714987,212634976862017,0),
  (983046635,82939470337027,1), (995522519,24767997127282,0), (1045854167,101446479734617,0), (1092819719,25004099541907,1), (1143151367,176054842756117,1), (1193483015,81066391181002,1),
  (1243814663,191929340529937,1), (1248121019,184137126999157,1), (1298452667,37698827785867,1), (1348784315,91454897424502,1), (1370740439,196162609984057,0), (1375258500,129249066585764,0),
  (1425590148,123629543687684,0), (1466942400,58182239783639,0), (1517274048,201307238099309,1), (1548494939,200884658276557,1), (1571724000,104458313050139,0), (1622055648,98838790152059,0),
  (1672387296,29243377067204,1), (1722718944,138070823694824,1), (1768189500,79667559514514,0)
])

set_option maxRecDepth 4096 in
private def orb154 : Orbit := (223116781820625, 141264474705532, [
  (11226600,64058985123157,0), (61558248,88118358447367,0), (111889896,9885712621627,0), (162221544,64308053130562,0), (166527900,75230759782,0), (189053881,141693436937639,1),
  (239385529,72578229094559,0), (289717177,122919109794704,0), (340048825,203526252002324,0), (385519381,116902683402014,1), (435851029,47787475558934,1), (474386220,188469217469557,1),
  (477203281,45835856599889,1), (527534929,125465169970559,1), (577866577,101433790063829,1), (581984881,92111929866389,1), (603349560,199365906053107,1), (640914120,47279973523807,1),
  (673668781,21045103064264,1), (724000429,100674416434934,1), (744430500,10058990006782,1), (778450381,67321176330764,1), (828782029,221322750308309,0), (879113677,48546849187829,0),
  (929445325,129153991395449,0), (979776973,180309670288544,0), (1030108621,92596975604489,0), (1080440269,149783058040034,0), (1094593500,88141431414907,0), (1105820100,10935941832532,1),
  (1156151748,34995315156742,1), (1206483396,179879451151627,1), (1249967581,52446724209389,1), (1263065281,169789624278014,1), (1313396929,26302155828059,1), (1347192000,24393779466157,0),
  (1397523648,48453152790367,0), (1418026500,63182033297407,1), (1468358148,193487493202867,0), (1513719900,106321317341032,0), (1564051548,56008430058367,0), (1614383196,126520305446377,1),
  (1645694820,165567283250932,1), (1670625000,222551163169282,0), (1720956648,129739841254117,1), (1768189500,141264474705532,0)
])

set_option maxRecDepth 4096 in
private def orb155 : Orbit := (223116781820625, 59946008809889, [
  (10813619,115602101979157,0), (26637779,198022082033107,0), (76969427,63997357204567,0), (104781600,106222082076389,1), (155113248,45925719364559,1), (196465500,35155255274264,0),
  (246797148,123603413776184,1), (297128796,58123461752579,1), (301247100,81431328540764,0), (311187539,132349633256557,1), (318671939,80879306868307,0), (369003587,58767126572017,0),
  (386031539,63879933015307,0), (436363187,41767752719017,1), (485199839,162806844743182,1), (535531487,66322403840017,0), (585863135,222945402576277,0), (636194783,113611587714712,0),
  (684409619,168725145269782,0), (734741267,106947759316492,0), (772764300,66556876419389,1), (785862000,183899776488014,1), (816384539,4854329359057,1), (866716187,131486670276517,1),
  (917047835,64992887192152,0), (937008119,104977493321032,0), (938879219,203668302634282,0), (950105819,126462813051907,1), (975428039,138252193622182,1), (1025759687,116140013325892,1),
  (1076091335,124018490848402,1), (1093913219,221207339149282,0), (1144244867,116931518563492,1), (1158795839,215929888033807,0), (1160666939,91503915526432,0), (1210998587,69391735230142,0),
  (1261330235,77270212752652,0), (1311661883,42308658497962,0), (1359876719,97422216053032,1), (1410208367,110017090706617,0), (1455302819,222084290975032,1), (1480040100,155803589147639,1),
  (1489980539,57977372649682,0), (1514910719,114961252568032,1), (1542228779,38652952161232,0), (1579793339,109683801452557,1), (1630124987,13199360549392,1), (1676505600,131012835612014,0),
  (1726837248,70716472900184,0), (1768189500,59946008809889,1)
])

set_option maxRecDepth 4096 in
private def orb156 : Orbit := (223116781820625, 75543081227407, [
  (2794381,16367848905764,1), (53126029,163314346778309,1), (94478281,168417803924264,0), (98152560,38023034651857,1), (148484208,114768708460192,1), (166527900,157470619102282,0),
  (199259881,214693877190764,1), (221787720,186495475940182,1), (272119368,152036912460142,1), (298502820,216716585012182,1), (348834468,107885760925267,1), (350751060,197392164523732,0),
  (395725381,189903123655139,0), (446057029,113732839707059,1), (474386220,122747823991432,0), (524717868,88289260511392,0), (575049516,20325669905152,1), (587525400,51224532521032,0),
  (637857048,200217545204617,0), (688188696,92588748941377,1), (710144820,63250015505932,1), (760476468,28791452025892,1), (810808116,183944643240277,1), (840123900,210593662392907,1),
  (867242581,175028671533764,0), (880340281,69254789781764,1), (895383720,16501737410182,1), (937421100,210829764807532,1), (962743320,222619145377807,0), (1013074968,188160581897767,1),
  (1063406616,120196991291527,0), (1113738264,129329662693087,0), (1140497820,4224411849682,1), (1190829468,118510369583392,1), (1241161116,199291300190902,1), (1291492764,134051710985587,1),
  (1341824412,106472564997697,1), (1358418600,104583678226282,0), (1408750248,104832169696117,0), (1418026500,220577421639907,1), (1468358148,103955217870367,1), (1518689796,176944768795252,1),
  (1526817600,62085243593782,1), (1552139820,73874624164057,1), (1568979720,69624780700807,1), (1574518381,41158602441389,0), (1624850029,188105100313934,0), (1675181677,3864700522829,1),
  (1725513325,205290021028574,1), (1768189500,75543081227407,1)
])

set_option maxRecDepth 4096 in
private def orb157 : Orbit := (223116781820625, 48801601555139, [
  (50331648,107559648115184,1), (100663296,114688187672204,0), (147551339,49803376405807,1), (197882987,13581043899517,0), (214910939,32804002552807,1), (224266439,80024485477807,1),
  (274598087,192546674185267,0), (276514679,60700064989357,1), (314079239,131730914280682,1), (364410887,21136321167517,0), (400149839,209172506277682,0), (450481487,172950173771392,0),
  (471517200,33927149433764,0), (484614900,151270049502389,1), (501795119,73260713447407,0), (552126767,177991522472242,1), (602458415,80777362364002,1), (610586219,137885317221907,1),
  (660917867,136370039665492,1), (711249515,156026574796627,0), (761581163,174291650267437,1), (811912811,130564218972547,1), (813662939,154396746084682,1), (863184719,74137665273157,0),
  (913516367,72622387716742,0), (950110679,113823108279982,1), (987675239,184853957571307,0), (1020357119,108844720223032,0), (1070688767,107329442666617,0), (1121020415,126985977797752,0),
  (1171352063,145251053268562,0), (1178793000,123173862162014,0), (1229124648,181931908722059,1), (1279456296,189060448279079,0), (1318859939,26901442187182,1), (1369191587,139423630894642,0),
  (1419523235,50000850469027,1), (1466942400,27316281824264,0), (1477903439,160299306450307,1), (1528235087,124076973944017,1), (1571724000,73592355090764,0), (1596388619,20137670156782,0),
  (1646720267,124868479181617,1), (1663407900,2525528288639,1), (1713739548,210028096062434,1), (1764071196,142784375012579,1), (1768189500,48801601555139,0)
])

set_option maxRecDepth 4096 in
private def orb158 : Orbit := (223116781820625, 137538287111557, [
  (50331648,116307991328392,1), (100663296,97729933457152,1), (126479761,137107637469389,0), (131850180,160455961491157,1), (139577461,31333755717389,1), (168399000,95039852479057,1),
  (218730648,73809556695892,0), (269062296,55231498824652,0), (314202240,101686697599357,0), (364533888,191660639104567,0), (414865536,61170036701077,0), (420997500,31292200530307,1),
  (471329148,10061904747142,0), (521660796,214600628696527,1), (552847680,54209874909907,0), (603179328,67686634076617,0), (606236400,207660704255182,0), (656568048,186430408472017,0),
  (673596000,190661330402182,0), (723927648,169431034619017,0), (735199740,218557392838732,1), (785531388,85414552523317,1), (833755561,3237568377014,1), (884087209,210152213142059,0),
  (934418857,11801661140954,1), (984750505,190297984305449,1), (1025362800,2723808360682,1), (1075694448,130238033791267,1), (1094593500,84415243820932,1), (1103949000,131635726745932,0),
  (1121904961,130496769859889,1), (1172236609,39922372197434,1), (1222568257,213433123230704,0), (1226443680,107332918200532,0), (1276775328,120809677367242,1), (1318370461,105706016324264,1),
  (1321869780,8878211301907,1), (1372201428,22354970468617,1), (1422533076,38483967547252,1), (1423152061,151982089590764,0), (1473483709,135779952535184,1), (1479042180,43585266251782,0),
  (1529373828,57062025418492,0), (1579705476,73191022497127,1), (1630037124,197282239542937,0), (1680368772,102405506486797,1), (1730700420,146025076476457,0), (1768189500,137538287111557,1)
])

set_option maxRecDepth 4096 in
private def orb159 : Orbit := (223116781820625, 119010313435807, [
  (50331648,115417707915142,1), (100663296,13942505810152,0), (113139180,47487021965407,0), (163470828,4229210787742,0), (199209780,124928613962407,1), (249541428,156043063391617,0),
  (270044280,163716867793657,0), (320375928,77960621983492,0), (327027661,65851368808889,0), (365737680,206856151837282,0), (367608780,82430179329907,1), (417940428,113544628759117,0),
  (468272076,46776481604002,1), (518603724,203497425635437,1), (523493161,41060615273264,1), (573824809,91881701215184,1), (587525400,94691764729432,1), (615177061,193110570291764,0),
  (620207280,18682527381157,0), (631433880,164593819619407,1), (681765528,195708269048617,1), (719958661,16269861737639,1), (770290309,67090947679559,0), (811642561,168319816756139,0),
  (861974209,144768642091184,0), (912305857,92516957764454,1), (916424161,214595890022639,0), (966755809,42300194143934,0), (1017087457,64420770424079,1), (1067419105,99169917949199,0),
  (1087109100,117357596533432,0), (1137440748,39392730405892,1), (1187772396,86662049514652,1), (1238104044,134303677989337,1), (1288435692,67039728910822,1), (1338767340,140035851904357,0),
  (1339707600,53609944584682,1), (1364637780,110593824503032,0), (1401039061,93947556149264,1), (1451370709,70396381484309,1), (1460331180,153733108546657,1), (1510662828,110475297368992,1),
  (1513719900,84067156071307,1), (1557628380,153969210961282,0), (1607960028,185083660390492,1), (1617236280,46846172554282,1), (1667567928,184206708564742,1), (1717899576,567866170252,1),
  (1768189500,119010313435807,1)
])

set_option maxRecDepth 4096 in
private def orb160 : Orbit := (322279795963125, 9630348370358, [
  (274259,54009078594829,0), (468299,106369598531554,0), (2093699,265822510024429,1), (2225999,108537136904554,1), (2240820,212486700919208,1), (2392020,20456011193333,0),
  (3076499,126310142780179,0), (4282020,219329004887708,1), (4848059,229302004653079,0), (5642820,130476107254208,0), (6565979,268009959864004,0), (6759180,16481471924633,0),
  (7416479,243746470614004,1), (7654500,105349813461608,1), (7796459,20947378548454,1), (7928759,298039121726704,0), (11581499,262003706410804,1), (11634120,40538092462583,0),
  (11824380,218213513435633,0), (12502559,151052251821829,0), (12598020,26643200952083,1), (13282499,45330747408304,1), (14203559,60488778196204,0), (14458500,319657082262233,1),
  (14600459,107082765385954,1), (15226380,276324570189383,1), (15243059,41731753034329,1), (15450959,166892266387204,0), (15860880,83763935047508,0), (16301459,100592282011579,1),
  (17284259,129225895269829,0), (17561999,34895521357054,1), (17815680,128275498644008,0), (18438120,30650720593208,0), (19262999,294636173778304,0), (19954199,50544701653804,1),
  (20157059,58790333948704,1), (20804699,250475853073804,0), (20936999,93190479953929,0), (21655199,100102878446929,0), (21840120,298944252975083,0), (24619680,118388126774633,1),
  (24806459,320358835893454,0), (25242120,118848504016958,1), (25449059,128898338164954,0), (25789259,82761313356079,0), (25983299,135121833292804,0), (26639759,282692464776079,1),
  (26917499,188362090863304,1), (27150059,192468679999954,0), (27767880,287152633685633,1), (28459199,158213935200679,0), (28534799,244489511087179,1), (29458080,180795169097258,1),
  (29797020,304857804493958,0), (30160199,81662626616929,1), (30319380,281693348604383,1), (31169880,233166370104383,1), (32319000,141320436274733,1), (32860080,182857565683508,1),
  (33103559,288855391045579,1), (33311459,91736108435329,1), (33443759,102596715817954,1), (34049520,160308067287083,0), (34571880,53070621146258,0), (34632479,83850076456504,0),
  (34804559,282364907671204,0), (35995259,113879238319204,1), (37339380,79547672371883,1), (37451520,78297473622083,1), (37973999,279289516827679,0), (38017559,277889641876204,0),
  (38113020,112172000558333,1), (38797499,158155972420804,0), (39647999,77843823003304,1), (40514580,278577030774758,1), (40741380,207719554335008,1), (42365520,289902059314583,0),
  (43066080,259105580651633,0), (43843799,73977840382804,0), (44255520,292604742422708,1), (44777999,197278923162679,0), (45544799,319706327762179,0), (45628380,136840317781883,1),
  (45882180,82235527792133,1), (46395299,169333353135304,1), (46468080,22961171526008,1), (46732680,33708549292133,1), (47170199,142867278250054,1), (48152999,311622541927054,0),
  (48179880,271502683119383,1), (48223559,196910246504329,1), (49018320,135753416166083,1), (49074059,242707582463704,0), (49924559,120358937920579,1), (50134680,175892596297133,1),
  (50321459,26831274691579,0), (50757120,92279983288208,0), (50964059,101601912758704,0), (51569820,214367121336083,1), (51581880,77394769119383,0), (52022459,76389451484704,1),
  (52348799,139610578804054,1), (53282999,38717020913929,0), (53515559,267018250720579,0), (53536680,262027983134633,1), (54159120,150391040041958,1), (54983999,4202207455804,0),
  (55675199,208500016671304,1), (55834380,241112662833758,0), (56525699,296333847756304,1), (57561120,306587252088833,0), (57834000,86727585462233,1), (59224320,268050091301708,0),
  (59296979,164890130551504,0), (60385500,95280465422858,1), (62003880,199591285436258,1), (62116020,114268096435208,1), (62360759,6270663495454,1), (63628020,15542654620208,0),
  (64255799,304359670811554,1), (64638000,48815883509108,0), (65030699,39686790214429,0), (65179080,314547653587883,0), (65518020,32257502770208,0), (66863999,296275884976429,1),
  (67995180,53604610477133,1), (68040000,92914775220983,1), (69502979,55886405095879,0), (70353479,311866216683379,1), (70865759,71903401916704,0), (71376059,317971578145579,0),
  (72844499,13119039755179,1), (73667999,88155805934554,0), (74799180,309948374403383,1), (77084820,89713445314208,0), (77096880,204960063851258,0), (77157479,299916448227754,1),
  (78086520,241496398260833,0), (78201180,129852625445258,0), (78246000,197187120272858,1), (78387959,164951187247204,1), (78787080,252736414723508,1), (78858479,209352974602129,0),
  (79370759,207596965547329,1), (79708979,143052990226504,1), (80498999,103015267426429,1), (81265799,43284526481554,1), (81349499,176836933469554,0), (84739320,87347755112333,1),
  (85627620,260547281236958,1), (86668380,95440257830633,0), (86892959,272620420794079,0), (87518880,130986269581883,1), (87743459,318417756753454,1), (88069799,171456408444679,0),
  (88141320,201507472033583,1), (88386059,70908598857454,1), (89236559,242815420193704,0), (90920880,175085161293758,1), (91396199,240345846311929,1), (91555499,320052178767679,1),
  (92378999,72809148983929,1), (92659680,5502243039008,0), (93097199,177806702770054,1), (93584520,308497327881458,0), (94150559,231849671024329,1), (94322880,289244878215008,1),
  (94957380,194769398366258,0), (96061680,7564639625258,1), (96684120,176170997370083,1), (97425299,2643181987804,1), (100060499,161490276518929,0), (101734499,226275718490179,0),
  (102599820,35120594501708,1), (102655559,45263438691829,0), (103506059,63036444567454,1), (104528880,225371242764383,1), (104545559,44279419405579,0), (104753459,169439932758454,1),
  (105163380,158920092999383,1), (105223979,115756564820254,1), (105930299,180373240744054,1), (106246559,177910586449954,1), (106586759,103749231557329,1), (107704080,60084310078508,1),
  (108481799,93570607952179,1), (109256699,249262678611304,0), (109403820,319488688511708,0), (109555020,309616144330208,0), (110107199,224999189361304,1), (111142620,79844945047583,0),
  (111445020,116148516852083,0), (111956580,237814368834758,0), (112295520,277804013980208,0), (112805820,41307784260458,1), (112817880,16432752378758,0), (113922180,123483459517133,1),
  (114108959,626706301579,1), (114544620,194004661968833,1), (115585380,84946298730008,0), (115697520,13635274770833,1), (116452559,209028511413079,1), (118174680,287201353231508,0),
  (119621880,314813011430633,0), (119665559,134492420408704,1), (119761020,245742508879583,0), (120460320,249124569686708,0), (120472380,14067062176883,0), (120611520,85118210044583,0),
  (121348620,184117290099458,1), (122389380,243204907363133,1), (122406059,11159756579329,1), (123084479,222758552412754,1), (123352020,151391234987708,0), (123464459,154093275807829,1),
  (123862320,12980160561083,1), (124314959,241927106892829,1), (126754020,139441466532083,1), (127117199,244167345868804,1), (127276380,130289175684383,1), (127276499,225788523031429,0),
  (127967699,233916021660679,0), (128950499,108415819458304,0), (129817080,17441227721633,1), (131668020,280985227015208,0), (132368580,11981942640383,0), (132678000,286234125820358,0),
  (132952259,276383957571079,1), (133146299,6464681544679,1), (133219080,285734760103508,0), (133445880,18706973077508,0), (133996799,318493153299679,1), (135184680,115355190618383,1),
  (135622199,1532453368804,1), (135697799,213917514632179,0), (135770580,14044339226633,1), (137323199,65102795203804,1), (137621520,263576173478333,1), (138320820,126836583866708,1),
  (138332880,284119697529383,0), (139227059,94882274208079,0), (141100380,212511593461883,0), (142839180,253111150835258,0), (143158259,97319406906079,1), (143352299,149679926842804,1),
  (143461620,99437712616958,0), (144286499,216932349455179,0), (144614520,311408946591458,0), (145124820,60900551829833,0), (145136880,246207995576258,0), (145136999,276741850456429,1),
  (145180559,275341975504954,1), (145276020,121088832857708,0), (147136500,35774258037233,0), (147677580,189408707781008,0), (148526820,203084598834833,1), (149528520,74624250943958,0),
  (149643180,187175118798383,1), (149829959,32472535942204,0), (150229080,1791277155383,1), (150472559,149279669134954,0), (150680459,274440182487829,0), (151306380,148637958011258,1),
  (151663259,261037300620454,0), (151940999,320840742168304,1), (152791499,198492097625179,0), (152930520,118723142655833,1), (153631080,129963159118508,1), (154492499,107928623999554,1),
  (155183699,60007462461304,0), (155342880,84249204832508,0), (155386559,40228764672454,0), (157087559,103799106507454,0), (157342500,182083098214733,1), (158805479,58434071467129,1),
  (159828059,302746238641204,0), (160445999,106230179752054,0), (160699680,46750174764008,1), (161018759,92224074163579,1), (162475020,259181785980833,1), (162970499,244837287766429,0),
  (165026520,267734665941458,1), (168126120,107384005346333,1), (168399000,55670319222233,0), (168673259,238168962002329,1), (169183559,133933012184329,1), (169523759,171868977626704,0),
  (169801499,259696749258304,1), (170034059,151706018059954,0), (170651999,305494085217679,1), (172352999,32772466047679,1), (173203380,200168024724383,0), (174026999,321752548688929,0),
  (174053880,53555890931258,1), (174193020,222692194092083,1), (175158180,62521442776508,0), (175203000,312014083148483,0), (175744080,143368736929133,1), (176195459,205107261955954,1),
  (176665979,25314408640879,1), (176821380,23984281989383,0), (176933520,8721918197708,1), (177443820,234627134859833,1), (178539059,287399581690579,1), (178879259,3055751169829,1),
  (179073299,55416271106554,1), (179182620,107080711730708,0), (180223380,264253484287508,0), (180698699,130796192348179,1), (180830999,141656799730804,1), (180857880,309899654857508,1),
  (182531999,275287966775179,0), (182584620,235252593693833,1), (182887020,47361524828333,0), (183625380,84745078133,1), (184259880,129803905899383,0), (185249520,138315910225208,1),
  (185364180,194818117912133,1), (185986620,279351485405708,1), (186193559,223161993901204,1), (186871979,196553984022754,0), (187139520,155030758375208,0), (188512499,244350092307679,1),
  (189352080,193654818399758,1), (189661500,215688030825983,1), (190541520,213141815128958,0), (191036999,60677404358929,1), (193604580,91141576318508,0), (193641120,164888474868833,1),
  (195232799,196933072157179,1), (195304320,126351314081708,0), (195376979,9967751690254,0), (196465500,9630348370358,0)
])

set_option maxRecDepth 4096 in
private def orb161 : Orbit := (580103632733625, 528069951261361, [
  (210719,26449670085593,1), (19295939,216134349995318,1), (46029060,487554776911711,0), (69815639,547622140128818,1), (76551599,205084756990868,1), (84199500,86086231083361,0),
  (127071299,536572547124368,0), (130228560,45571056733711,1), (139584060,60917713684336,1), (168399000,224206143638986,1), (171977699,573404523805868,0), (202289519,192193565152343,0),
  (237255480,569198991889036,0), (248107860,238938934311586,1), (254095380,16719341666536,1), (257463360,254285591262211,0), (307795008,402058335029041,0), (322414139,464750192595443,1),
  (353637900,528069951261361,1)
])

set_option maxRecDepth 4096 in
private def orb162 : Orbit := (580103632733625, 439480231607926, [
  (2818919,75627880637063,1), (8271839,212695451001788,0), (24698520,247953952864126,0), (35376059,160341427004513,0), (56881440,68704999680826,0), (85895759,491829217138013,0),
  (136227407,385025483900903,1), (168399000,135616423985551,1), (204056820,210683500269751,0), (218369639,136400642161538,1), (225280440,344944824792076,1), (255417419,572859565837313,1),
  (286278300,328984301563426,1), (287974559,77469479471138,1), (309479940,483064737347701,1), (353637900,439480231607926,1)
])

set_option maxRecDepth 4096 in
private def orb163 : Orbit := (580103632733625, 146615296038839, [
  (272160,51897913053614,0), (2007180,245717091531539,0), (5214661,215220969186478,0), (8446680,113817297755789,1), (17632080,530142378051914,0), (28785661,72737094778603,0),
  (29087100,468713115832589,1), (30316561,312399709845478,1), (31094280,492149220099164,1), (35725741,437861360059378,0), (37533780,435915117549539,1), (38544660,33663900882239,0),
  (38894461,519084776808853,0), (40595580,19808408656664,0), (41606460,147217030572239,0), (48079861,191527671933853,0), (50592481,130404129679078,1), (55185181,445841621673703,0),
  (56341861,552935810525353,0), (56716081,408063368911453,1), (57119580,297143556996914,0), (57872761,464713763612353,1), (59403661,225160334247103,1), (60181380,536806172063789,1),
  (61236000,273816638431964,1), (63243180,473806022226164,1), (63559080,442684631050289,0), (63996361,36159884734228,0), (66304980,7255519182539,0), (69366780,549580899153914,0),
  (70693560,519758644516739,1), (72744480,480681255215789,1), (74105161,3291522332353,1), (75636061,469951211077603,0), (82741381,497268087139078,1), (85803181,270380199162328,1),
  (87334081,383933328852328,1), (89268480,531019329877664,1), (89307241,477604955450878,0), (93083461,529024141869478,0), (93384900,507692411312714,1), (93657060,362531234176739,1),
  (93899941,389492094239503,0), (95707980,172122462423539,1), (96145261,100361077289728,1), (98453880,215909394987914,1), (98492641,150047850575878,0), (100023541,566263745170378,1),
  (101661361,306936958551478,0), (101831580,474894413029664,0), (102842460,400527858342239,1), (103192261,92605426261603,1), (110846761,458595898108603,1), (111016980,159784478139914,0),
  (116348400,577462074651089,1), (116421181,221028262027828,0), (116620560,381857103364364,1), (119482981,574244006784703,0), (122744160,558519568593614,0), (123701461,456160302853,0),
  (125533800,111020757309089,0), (127856880,380776338228914,1), (133980480,78222759026039,0), (136726380,273341074042664,1), (137042280,544882447771289,0), (142995661,497575193588728,1),
  (143165880,141441280266914,0), (151559100,395231138638964,0), (151631881,461891919812578,1), (154620900,508784268328964,0), (157954860,300622941355364,0), (164321341,240671982924628,1),
  (167490061,221007811372603,0), (170551861,120229408772728,0), (172082761,82451156010478,0), (175144561,334779312465853,0), (180646200,137225325699089,1), (180918360,219061222241489,0),
  (183780781,248652244538953,1), (185753941,569320944815878,1), (188815741,317211159763753,1), (190346641,228989112850753,0), (199289160,118501191044864,1), (201024180,34879501693664,1),
  (202350960,383385703187114,0), (202700761,58321115951353,1), (207463680,508305237726914,0), (208824361,58539487354603,0), (209733300,55772792286839,0), (210525480,445305087889289,1),
  (212795100,522432481032089,1), (213067260,579046480499114,0), (217086361,117284861041603,1), (218918700,118991313527714,0), (220925880,218093109020414,1), (221980500,232544443217714,0),
  (223987680,558643312388789,1), (224740861,331943950436353,0), (227088241,179855547119503,1), (230427180,199746444934664,0), (233173080,243533377499039,1), (233318761,412519532022853,0),
  (234499860,188489225786489,0), (234849661,248631793883728,1), (239442361,110075138521603,0), (239612580,187299274949414,0), (242674380,351296198790164,0), (245016781,301279752722203,0),
  (245216160,31043444043239,1), (248005800,441089133321464,0), (251339760,409481085875489,1), (251582641,483391797637003,1), (253074780,250193705298164,0), (253827961,194260780687228,1),
  (254644441,382613395037128,0), (256452480,408291135038414,1), (259237141,17059665996628,0), (259514280,572288058879164,0), (265321980,225190179626039,0), (266648760,422364998667239,0),
  (271591261,451717198906228,1), (273122161,413938946143978,1), (280154700,246192655920839,0), (280227481,491699616356203,0), (281758381,176480495764828,0), (282161880,446182039715039,0),
  (282200641,434039860502503,1), (282915061,561015552445603,1), (285539580,326838601626164,0), (286550460,328137738164864,0), (288324241,106373569925878,1), (291347280,282403487277539,1),
  (292916941,320923473619003,1), (296085661,99484125463978,1), (300678361,440143514533978,0), (303910380,226278570429539,1), (306180000,177296478195464,0), (306252781,328685363830078,0),
  (307783681,114353831540203,1), (309314581,76575578777953,0), (312303600,480068428801589,0), (312376381,328903735233328,1), (314349541,573906744284128,1), (318427200,328846232050964,1),
  (321187561,221884763198353,0), (321489000,164958493911839,1), (323534941,372459124786003,0), (332827261,226903839260353,1), (338401681,518996041762453,0), (341463481,418217639162578,0),
  (342994381,380439386400328,1), (344724660,64345083038864,1), (345681961,197536351735978,1), (347212861,84092407747603,0), (348743761,348976919889853,1), (349560241,461663843013628,1),
  (349837380,138820823427914,0), (350274661,8535902223103,0), (350576100,209615445876464,0), (353637900,146615296038839,1)
])

set_option maxRecDepth 4096 in
private def orb164 : Orbit := (580103632733625, 392045273176184, [
  (2109121,32305317507718,0), (29665321,159397474199218,1), (31196221,399060089266093,0), (32148900,424145869453934,0), (63345121,463261281821593,1), (64297800,153583700827184,0),
  (66406921,286817187995593,1), (70999621,173482429708843,1), (90323100,362128390930934,0), (98555821,426684071777218,1), (105632100,526343686174934,1), (155963748,548747647046954,1),
  (161322721,63204871067593,0), (162853621,529864559812843,1), (167446321,38201345395468,1), (169929900,363547805052059,1), (192893400,130654703485934,0), (193471621,26518475321593,1),
  (215856900,402199543427309,1), (218918700,364421290665059,1), (221980500,124867861299809,1), (224089621,456382582619218,0), (227151421,330382282943968,0), (248005800,30749786499059,0),
  (254707621,280921160107843,1), (257191200,194855896041434,1), (292401900,113512548330809,1), (315365400,334613594121434,1), (318427200,120282061831559,1), (325129021,207766740019093,1),
  (353637900,392045273176184,1)
])

set_option maxRecDepth 4096 in
private def orb165 : Orbit := (580103632733625, 175270244466826, [
  (25544279,171274555260563,0), (30997199,308342125625288,0), (44157960,131685738727051,0), (60997860,159309721238176,0), (62975880,179128832500126,0), (76063979,502762345394063,0),
  (84199500,313390157022451,1), (132036599,391214073158663,1), (159140819,338860049161388,1), (164015280,344872727566876,0), (185238900,479134052089201,0), (227623079,337018450327313,1),
  (231374880,455368657611376,1), (260180219,421731996694763,0), (283595699,225470178091913,0), (310699919,173116154094638,1), (313596360,573669458905051,0), (353637900,175270244466826,0)
])

set_option maxRecDepth 4096 in
private def orb166 : Orbit := (580103632733625, 208936529043751, [
  (8903639,376201559117138,1), (59235287,207489533058653,0), (82838819,511427530647788,0), (105423120,481317766121701,0), (122263020,508941748632826,0), (160462739,210457664050388,0),
  (210794387,41745637991903,1), (228944999,208616065216313,1), (233780580,575853172937551,0), (252598500,43192633977001,0), (284917619,97067792980913,0), (335249267,11227714455803,0),
  (353637900,208936529043751,0)
])

set_option maxRecDepth 4096 in
private def orb167 : Orbit := (580103632733625, 388297765707479, [
  (7348320,25233470664029,0), (8402940,64906701936704,0), (10165381,528721495280233,0), (10410120,138786600354029,1), (10539601,383849053666333,1), (11464740,1906552099079,0),
  (13471920,101008347591779,0), (13601401,333514445217208,1), (16159500,127259016611354,0), (19316761,138668921144008,1), (22378561,365775180524008,1), (22963500,54517075839854,1),
  (27311461,145960099663633,0), (30033061,227327710863508,0), (33435061,196622265217633,1), (34428240,298673289115829,0), (36435420,347331290457779,1), (39497220,511328214298529,1),
  (39626701,347053472218708,1), (42314281,315481820006608,1), (43613640,488001295733579,0), (43845181,252481670168983,0), (45376081,88593932029858,1), (45620820,133108943869529,0),
  (52996561,442532728766383,1), (54432000,436909666419854,0), (55112400,439724231172854,1), (57589261,354419867555008,1), (59460361,210161292219133,0), (60991261,449823907286008,0),
  (65583961,386932943150008,0), (67359600,112057940596229,1), (68584320,152434813057154,1), (69638940,242551838480579,0), (71775601,386032767698833,0), (75994081,39241994895358,0),
  (83614561,292293203330383,1), (88547461,22034328319258,0), (91609261,249140587699258,0), (92704500,116012889343979,0), (93140161,514025099841508,0), (95664240,526762219810454,1),
  (96446700,358490069163854,0), (100862701,551012362854208,1), (104849640,362983667372954,0), (105455401,109792942587583,1), (106612081,519549896343733,0), (109673881,343105802517733,1),
  (111204781,280105652680108,1), (112606200,122673217143104,1), (119165461,451898435616883,0), (124853400,97669691470979,0), (129881761,61341180904258,0), (135943920,456298620679529,0),
  (137604301,527100694198333,0), (140291881,243310071232483,0), (143353681,66865977406483,1), (144755100,432214681249979,0), (147912361,420695588441383,1), (162030661,201208064685883,1),
  (163806300,82250244052604,0), (166085640,364075524389204,0), (169753201,490414298452333,1), (172991700,246356353594979,1), (174216420,538952196809654,0), (175502581,206732861188108,1),
  (179965800,426537024765479,1), (180095281,143841897052108,0), (181592161,144455763330133,0), (183463261,197187994258,0), (184994161,113750317684258,1), (186184861,5899107968008,0),
  (186769800,688524938729,1), (192893400,126907196017229,0), (195172740,156513505600079,1), (197179920,381724786469654,1), (198234540,572729400194579,1), (201296340,358397867904704,1),
  (203058781,359046914954983,1), (203303520,180058795568279,0), (203433001,214174473341083,0), (204358140,270175820991704,0), (206365320,419721410635154,0), (206494801,441280732721083,1),
  (210481740,396394492070204,0), (212114700,155974856138729,0), (212210161,95103826195633,1), (215176500,118196603376479,0), (215856900,398452035958604,1), (218333761,347541168352633,1),
  (218918700,360673783196354,1), (221300100,143527686153479,0), (230485500,509408972298854,0), (232520101,278266480194958,1), (233445240,87835699277954,1), (235452420,413934568449029,0),
  (235581901,26156695142833,0), (237289500,83560472472104,1), (238269481,423357293212108,0), (239800381,309913349223733,0), (247761061,254709058482133,0), (251067600,392774379474104,0),
  (253449000,528734841486479,1), (253884661,507146400639133,0), (255075361,525404676299758,1), (257191200,191108388572729,1), (261477720,319816493648279,1), (262634400,238846803672104,0),
  (263138101,52361263532833,0), (264669001,468577158127333,1), (267356581,512671197141358,0), (268655940,82158042793454,0), (268887481,474892944379108,0), (269438400,443545730729729,0),
  (270663120,483922603190654,1), (279848520,194034565376279,1), (286278300,84433958085104,1), (287224261,337386898101508,1), (290626261,104906275852633,0), (292401900,109765040862104,1),
  (294681240,341146527047954,1), (298348801,192337333016083,1), (299879701,305890462706083,1), (300804840,391699506900329,0), (301587300,475646327007479,0), (304098181,110431072354858,1),
  (305499600,88279721131229,0), (311718661,262594692488383,0), (313589761,118336117152508,0), (315365400,330866086652729,0), (325775520,207464406676154,1), (326932200,429157481604479,1),
  (327435901,559092104774458,0), (328837320,43576668537029,1), (332028601,496201140638458,1), (333736200,205084158380729,1), (337648500,473486876464229,1), (339077340,297799803502829,1),
  (340805761,175355316890008,0), (345738661,182537309708008,1), (346929361,150351791217883,1), (347269561,422199924774883,0), (348800461,6093215882008,0), (353637900,388297765707479,0)
])

set_option maxRecDepth 4096 in
private def orb168 : Orbit := (580103632733625, 477932732074306, [
  (50331648,27942875631361,0), (98930279,311061577500428,0), (149261927,457262952068768,0), (199593575,369157266042683,1), (249925223,504270861956798,0), (300256871,286343141932238,1),
  (350588519,562810425300878,1), (353637900,477932732074306,0)
])

set_option maxRecDepth 4096 in
private def orb169 : Orbit := (580103632733625, 452178609585211, [
  (39707939,366897966799118,0), (73347120,340454946984661,0), (83491679,460819507336943,1), (88690140,133582011290236,0), (105530040,161205993801361,1), (155861688,466424519311441,0),
  (165445859,354006774960593,1), (191267039,201154071732368,0), (235050779,295075612270193,0), (252598500,286434714518461,1), (302930148,11549607294916,0), (353261796,146691344835271,0),
  (353637900,452178609585211,0)
])

set_option maxRecDepth 4096 in
private def orb170 : Orbit := (580103632733625, 227011002996286, [
  (15343020,20138067301861,0), (32182920,47762049812986,0), (36169859,319969952240693,1), (86501507,16129701851108,0), (87567480,22593532413961,0), (137899128,115336682561791,0),
  (162411480,145366788018961,1), (187728959,154226057173943,1), (188851619,97136493317618,0), (194464919,391792306769618,1), (238248659,485713847307443,0), (284781420,462121787479861,1),
  (320202839,378901114931093,0), (353637900,227011002996286,0)
])

set_option maxRecDepth 4096 in
private def orb171 : Orbit := (580103632733625, 346437744826928, [
  (50331648,141825460074143,1), (51097921,434804379932431,1), (101429569,106338209398111,1), (135297421,572924292488056,1), (185629069,244458121953736,1), (235960717,353533592992816,1),
  (286292365,91385280034921,1), (303118200,14949954693428,1), (353449848,390441302674268,0), (353637900,346437744826928,1)
])

set_option maxRecDepth 4096 in
private def orb172 : Orbit := (580103632733625, 14111871571306, [
  (50331648,102953452647736,1), (62188679,370021856377928,1), (112520327,511637431478018,1), (162851975,561105729499433,0), (213183623,49621600390298,0), (213747779,204277961311178,0),
  (252598500,428471609238181,1), (302930148,517313190314611,0), (353261796,289332400437316,0), (353637900,14111871571306,0)
])

set_option maxRecDepth 4096 in
private def orb173 : Orbit := (580103632733625, 246043283963986, [
  (5517839,322917966184568,1), (55384560,220874766564961,0), (57160199,17212559728118,1), (107491847,119215562278658,1), (107679899,348700349861618,0), (157076939,157174071117818,0),
  (168399000,522283109075236,1), (185238900,549907091586361,0), (235570548,545584152989566,0), (257463360,552362556698461,0), (258116339,240046018651193,1), (308447987,342049021201733,1),
  (353637900,246043283963986,0)
])

set_option maxRecDepth 4096 in
private def orb174 : Orbit := (580103632733625, 390147427967806, [
  (30039779,308113563556553,0), (80371427,48471685184768,1), (130703075,533590932689933,1), (181034723,294961871941673,1), (231366371,267344829849488,0), (281698019,55424469849503,1),
  (332029667,336220172661218,1), (353637900,390147427967806,0)
])

set_option maxRecDepth 4096 in
private def orb175 : Orbit := (580103632733625, 171885024650093, [
  (19085220,361569704559818,0), (38027761,345586674961036,1), (88359409,325977738136741,0), (138691057,537549466814596,1), (139067161,511330570027786,0), (170644320,195825809493068,0),
  (202078800,337628919716843,0), (238609681,442577546888986,1), (288941329,229600732486816,0), (303118200,420500867250218,0), (307466161,207466762405411,1), (339649081,28217809222111,1),
  (353637900,171885024650093,1)
])

set_option maxRecDepth 4096 in
private def orb176 : Orbit := (580103632733625, 221056141924126, [
  (170219,49572012774038,1), (50501867,193021907661428,0), (58708919,139021099000538,0), (67359600,331552071968626,0), (90080100,120206681962876,1), (140411748,404992923175531,0),
  (159748319,221893046533913,0), (174279600,258326594518501,1), (210268019,553380836667413,0), (233780580,7869153084301,1), (252768719,546803697974288,1), (275319000,424070489585251,0),
  (290662020,217197553890826,0), (297835499,161120285009438,0), (330392639,245833831376888,0), (353637900,221056141924126,0)
])

set_option maxRecDepth 4096 in
private def orb177 : Orbit := (580103632733625, 178073392921178, [
  (50331648,386183060310893,1), (61814221,37695983122306,0), (112145869,472765424051611,1), (151559100,12329497854428,1), (201890748,220439165244143,1), (252222396,15395592777683,1),
  (302554044,178023985501298,0), (314412721,452055720789181,0), (353637900,178073392921178,1)
])

set_option maxRecDepth 4096 in
private def orb178 : Orbit := (580103632733625, 52326681370718, [
  (2817061,369716715020161,0), (53148709,320300081652241,1), (103480357,265895441171596,0), (153812005,353876557137976,0), (170644320,76267466213693,1), (203398981,466707586948111,1),
  (249428041,426192412598461,1), (278419680,396705663342743,0), (328751328,189167201786408,1), (353637900,52326681370718,1)
])

set_option maxRecDepth 4096 in
private def orb179 : Orbit := (580103632733625, 16161188076788, [
  (8019000,354226116903413,0), (11833981,356375354577751,0), (50519700,347648978210288,1), (77623920,295294954213013,0), (96033481,494495267133376,1), (111376501,287622331438951,0),
  (146106180,293453355378938,1), (172374361,271661808210301,1), (174352381,291480919472251,1), (178663320,378166901746388,1), (191192281,319104901983376,0), (196625880,44837512778813,0),
  (202078800,181905083143538,1), (210097800,519970011970163,0), (256573861,409781720765926,1), (260617500,271354169370038,0), (264432481,190631459511001,0), (275391781,457224814539001,1),
  (296615401,11382506327701,0), (346947049,322919244438481,0), (353637900,16161188076788,0)
])

set_option maxRecDepth 4096 in
private def orb180 : Orbit := (580103632733625, 123175400750911, [
  (1571519,13136293534118,1), (26270039,497476786895843,1), (76601687,81284449534133,0), (78211980,483514905951586,1), (87567480,498861562902211,1), (95051880,511138888462711,1),
  (96997619,381456060349118,0), (101039400,288919295817661,0), (151371048,202816266703741,0), (185238900,427039208373286,1), (188606880,84501825235336,1), (203650319,178880188600868,1),
  (205446780,112125807746461,1), (228348839,83117049228968,1), (248556719,215712165282368,0), (269438400,565159120928911,1), (278868539,414604839362468,0), (329200187,578516134734383,0),
  (329388239,165988996762343,0), (353637900,123175400750911,1)
])

set_option maxRecDepth 4096 in
private def orb181 : Orbit := (580103632733625, 528529200437993, [
  (5613300,243081381156368,1), (30203161,573702295493836,0), (30311820,147318241784468,1), (39558661,8945319710836,1), (50519700,279913357837868,1), (100851348,193898582190158,1),
  (135733201,282729679709986,0), (181762261,242214505360336,0), (181870920,561677979451343,0), (187749781,19994912715286,1), (191117761,257561162310961,0), (200956140,171259026627443,1),
  (219932701,420849592265611,1), (251475840,502746816760943,0), (265961761,380334417915961,1), (288789181,185738807782036,1), (308731500,491697223756493,1), (353637900,528529200437993,1)
])

set_option maxRecDepth 4096 in
private def orb182 : Orbit := (580103632733625, 519642454865288, [
  (11469481,179276146542001,0), (37047780,375997745807438,0), (50519700,271026612265163,1), (95668981,317396059097626,0), (101039400,22410769665038,0), (138330061,39314635152301,1),
  (188661709,12266512523956,1), (202078800,105282717198413,0), (252410448,548774920151303,1), (264067981,13532251475251,0), (280907881,41156233986376,0), (331239529,14108111358031,0),
  (353637900,519642454865288,0)
])

set_option maxRecDepth 4096 in
private def orb183 : Orbit := (580103632733625, 335123775419203, [
  (3061800,467893588595203,0), (3591540,410875428721528,1), (4592700,256837627354078,0), (4913579,397874953454864,1), (5122440,124153776254278,0), (9642359,476862316359314,0),
  (10157400,4512937111453,1), (12417419,390262803634589,0), (16839900,31259967796828,1), (21432600,533077452465328,1), (29257319,528382716190214,1), (30788219,284134301655089,1),
  (30836819,309208884688589,1), (31181760,199897110646003,0), (32148900,64561606792453,0), (36741600,440269606084078,1), (40260359,182279293375064,1), (41791259,568578305724314,1),
  (47778779,192278277294989,1), (50519700,3635985285703,0), (52371479,39636666423239,0), (52614360,170853714013753,1), (57100259,320399205930689,0), (57615300,246468451912453,1),
  (61454819,418176214910339,1), (66392460,541320799627378,1), (68890500,220151231608078,1), (70951140,355627463699278,1), (72409259,198329591513939,1), (81137700,549455307709078,0),
  (81307919,118390406588339,1), (82668600,313177449392578,1), (84763260,556060869346753,0), (90780059,16535398308314,0), (92072819,325368368529089,1), (95134619,114312407287964,1),
  (100038240,53183070198028,1), (106089059,474569416625189,0), (111925919,202135839734714,0), (112319460,288119157559003,1), (113286600,531112109836078,1), (113607479,358458915168239,0),
  (114817500,521831325197953,1), (115347240,136928503344403,0), (116348400,285553466881453,0), (116669279,349178130530114,1), (116878140,329422895309278,1), (116912160,209833009493878,0),
  (119867159,319307348914439,0), (120382200,42509561276953,1), (124221719,164865387140339,0), (130690260,504634403881378,0), (132221160,117025163112628,0), (135176159,172015837422314,0),
  (136707059,457427261470064,0), (137222100,318749386388203,1), (138753000,410356190051578,0), (141013019,50913642984089,0), (142543919,235437478730339,0), (144468360,17556988932253,1),
  (145605719,478375664845964,1), (147496140,169029099622153,1), (151000200,134334736343578,1), (155077859,477408244867439,0), (156370619,357468964806839,0), (160744500,41632609451203,1),
  (163806300,199624319702578,1), (167397840,578038737909403,1), (167840100,410574561454828,0), (170386859,153563453847689,0), (170901900,291125403877078,0), (176223719,511677303841589,1),
  (176374379,357367058151989,1), (176617260,226210864737628,0), (177584400,317872434562453,1), (179115300,409479238225828,0), (179679060,232871192536753,0), (180967079,330834932657114,0),
  (181175940,141405117111028,0), (184164959,553183121795189,0), (184680000,106710753832453,0), (185695859,6271942355564,1), (190050419,53605157184464,1), (191532719,465273380650964,1),
  (191926260,511731474487003,0), (194745179,377348041549364,1), (196484940,174706756106653,1), (197486100,172000337191453,0), (198015840,417644942222278,1), (201004859,111199401617189,0),
  (202535759,144391854911189,0), (206890319,191725069740089,1), (210054179,53503250529614,0), (213115979,346885230795989,0), (215298000,551642487954328,1), (218359800,79086771321328,1),
  (223730219,329844982295714,1), (224075160,417722585387878,1), (225363179,486315371771114,0), (226743419,345933408774839,1), (228104100,566488277162578,1), (228633840,383360631912028,1),
  (229955879,485005143351614,0), (234684659,387439226728439,0), (235977419,317943740818589,0), (240521519,493334105968589,1), (242445960,180243684353503,0), (247004640,423322598706778,0),
  (247446900,331524113478328,1), (248977800,524018505443203,0), (250508700,312962544202078,0), (254299619,539847214860839,1), (255830519,371264491551839,0), (256224060,298491799213378,1),
  (259285860,456483509464753,0), (260253000,245482314385078,0), (260782740,365017434039028,1), (268126319,333994038957464,1), (269657219,14079933196214,0), (272821079,531627437945489,0),
  (273063960,574731624324628,0), (274201319,189470298346214,0), (279595800,363624709756078,0), (281126700,303900130967203,1), (291041219,327590210901839,1), (291191879,425498935965989,0),
  (292931640,271008544939903,0), (294253679,163999180574114,0), (294462540,337393451527903,1), (297966600,36323344828,1), (298982459,167320852252439,1), (301806119,30130231335089,1),
  (306350219,205520596485089,0), (308031779,563618848521614,0), (308274660,58610812743253,0), (310772700,494098156985203,1), (311302440,33529643905528,0), (312760559,62502578692439,1),
  (318597419,344950737460214,1), (318646019,168250143890714,1), (320176919,428439670863089,0), (323190119,343640509040714,1), (323340779,365883542878739,1), (325080540,151777758765403,1),
  (326402579,154827581637614,1), (326611440,243384562428778,0), (328069559,16098655501814,1), (330115500,32136919622578,0), (332424119,12988076179964,1), (333955019,474952779755339,1),
  (336968219,188378441329964,0), (337118879,563728034223239,0), (338328900,579263004252703,1), (338499119,70239512171714,1), (341954460,30986830232128,1), (343451340,519624387540028,1),
  (350746319,7894476543839,1), (350794919,32969059577339,0), (352277219,41086929837839,1), (353637900,335123775419203,1)
])

set_option maxRecDepth 4096 in
private def orb184 : Orbit := (580103632733625, 279598970244479, [
  (20479921,507917669922433,0), (30618000,237234918013979,0), (32148900,270427371307979,0), (35788921,11559470335183,1), (50519700,113855075177729,0), (52628821,287799295446433,0),
  (79606800,315739437482354,0), (81137700,71491022947229,0), (96446700,453859350037979,1), (98555821,9375756302683,0), (112333921,228511459464058,0), (113864821,294896366052058,0),
  (127064700,209720121204479,0), (128595600,293356368649229,1), (160744500,485959946315729,0), (162853621,477127302064183,0), (164384521,543512208652183,1), (176631721,368378343245683,0),
  (211842421,54032708267308,1), (259300321,422097708445183,0), (270969300,50964111041729,0), (272500200,462485020466354,1), (275562000,528869927054354,0), (287809200,189084023597354,1),
  (291449221,75869848592308,1), (292980121,394473725934058,0), (308289121,352109673703558,1), (323598121,259301827322308,1), (335267100,436171266374729,0), (353637900,279598970244479,1)
])

set_option maxRecDepth 4096 in
private def orb185 : Orbit := (580103632733625, 192617506984411, [
  (3367980,430183756580086,0), (9736319,350338135385993,1), (60067967,484441734214283,1), (60256019,101722292785868,0), (65869319,396378106237868,1), (87567480,568303669135711,0),
  (99542520,123864483845611,0), (104407380,15824018913211,1), (110775719,433210082919368,0), (160172759,241683804175568,1), (161295419,184594240319243,1), (162411480,110973292007086,0),
  (171766980,126319948957711,0), (191607239,383486914399343,0), (211815119,516082030452743,1), (255966480,264439861513336,1), (306298128,263174122562041,0), (353637900,192617506984411,1)
])

set_option maxRecDepth 4096 in
private def orb186 : Orbit := (580103632733625, 321771966925163, [
  (2444461,471144085079176,1), (4422481,490963196341126,0), (8019000,79733263018163,1), (27142981,279617806335376,0), (77474629,401608166425156,1), (77623920,20802100327763,1),
  (101039400,404643914458538,0), (109845601,183240800685451,1), (126685501,210864783196576,0), (154003561,139656294945676,0), (172821481,187099388718751,0), (195541981,555857631446626,1),
  (210885001,348984695752201,0), (229183020,435161837994638,1), (247145580,101832449027063,1), (260617500,576964948218413,0), (279702720,186545995394513,0), (297665280,433320239160563,1),
  (347996928,260022413633828,1), (353637900,321771966925163,1)
])

set_option maxRecDepth 4096 in
private def orb187 : Orbit := (580103632733625, 217647722494711, [
  (9294059,85737506067968,0), (9355500,232994379445336,1), (21330540,368658826888861,1), (35115239,512988435573368,0), (59813759,417225296201468,1), (80021639,549820412254868,0),
  (93555000,371114292000961,0), (130541339,301204569654743,0), (174386520,271667954960911,0), (179938379,109678290910943,1), (230270027,440971266873983,1), (231580739,384076517188118,0),
  (258586020,409787867516536,1), (261954000,67250484378586,0), (312285648,377819109268291,0), (353637900,217647722494711,1)
])

set_option maxRecDepth 4096 in
private def orb188 : Orbit := (580103632733625, 408018480543428, [
  (50331648,366202076913518,0), (100663296,117593409498683,1), (144482821,348875232753556,1), (194814469,501918006385486,0), (228682321,486995145309181,0), (279013969,59934286207486,1),
  (303118200,76530690409928,1), (353449848,34714286780018,1), (353637900,408018480543428,1)
])

set_option maxRecDepth 4096 in
private def orb189 : Orbit := (580103632733625, 425607569170538, [
  (27104220,373253545173263,1), (77435868,378801898908278,0), (101039400,508479516703913,1), (103930981,148775207448376,0), (146106180,122796103739063,1), (194011081,47925747487126,1),
  (244342729,114886513957906,1), (260617500,100696917730163,1), (270351961,405195921297676,0), (289169881,452639015070751,0), (310393501,6796706859451,1), (353637900,425607569170538,0)
])

set_option maxRecDepth 4096 in
private def orb190 : Orbit := (580103632733625, 144261227908306, [
  (50331648,38206331584111,1), (100663296,436187169122941,0), (118831979,356592015078053,1), (169163627,2941247607143,1), (219495275,407809004417933,0), (252598500,558620965575181,1),
  (302930148,452566069250986,1), (320910779,522335910144803,0), (353637900,144261227908306,0)
])

set_option maxRecDepth 4096 in
private def orb191 : Orbit := (580103632733625, 111152748490538, [
  (8019000,449217677317163,0), (40716961,32435935949926,1), (45066780,305572968259313,1), (50519700,442640538624038,0), (59534881,79879029723001,0), (109866529,542310407479531,1),
  (141756361,198179831016676,0), (166454881,6653552272876,0), (196625880,139829073192563,1), (246957528,363202901669453,1), (297289176,379784466361418,1), (328973281,521862749901001,1),
  (353637900,111152748490538,1)
])

set_option maxRecDepth 4096 in
private def orb192 : Orbit := (580103632733625, 355763015725888, [
  (1435439,358765282159169,1), (1769040,139900457264338,1), (8505000,18354934215388,0), (14873339,204534412741544,1), (15547140,308592366274963,1), (15791879,279938058283769,0),
  (16404239,288170660186294,1), (26746319,34869537811994,0), (28277219,421168550161244,0), (29808119,25588753173869,0), (29937600,266752405412263,1), (31713239,342654325297169,0),
  (31944780,146970838031788,0), (32631779,418057970839394,1), (33584339,551368859825669,1), (33917940,373776230145088,1), (35210700,394523939802763,0), (40653900,252230707096138,1),
  (45722880,416550335343913,1), (46409879,237574006053269,0), (47253780,180272477027413,0), (47940779,270766459347269,1), (48553139,480774237852794,0), (51614939,421049659063919,1),
  (53486039,49660560858794,0), (59024700,266970776815513,1), (61957019,117304742538869,0), (62562780,112686527721538,1), (65393039,38790517674794,1), (67359600,300515050703638,0),
  (72802800,435662685826138,1), (75864600,543210601926763,1), (77395500,130379464082638,1), (78075900,285993352387513,0), (78558779,177958612966019,0), (79171139,413188288546919,1),
  (82906740,253344401252713,1), (84437640,42288440011588,0), (92704500,239346794304388,1), (94105919,7245555300869,1), (95636819,393544567650119,1), (99508500,181284264529138,0),
  (109414919,465279573617744,1), (109544400,515586619415638,1), (110224800,469425331117513,0), (115300379,243142476836144,0), (115912739,453150255341669,0), (123798780,195449289553288,0),
  (124723919,191878576748744,0), (128500139,389774021420669,1), (129078479,12214717899269,1), (130126500,273109439595763,1), (131895540,309465851887963,1), (141693300,169358759562763,1),
  (142169580,184967462197288,0), (148735440,5602044265588,1), (155471400,464160153950263,0), (157478580,167825307042163,1), (161227379,431815369244144,1), (162513540,98628262050088,1),
  (163710839,346099740770669,1), (164044440,341566448165713,1), (172311300,160296346327888,0), (174522600,281407552919263,1), (175005479,326997095684144,0), (175617839,183898315134419,1),
  (179115300,203121404854138,1), (180210539,81700498413419,0), (189021719,577085732081744,1), (190682100,48926930670388,1), (190926839,440157156848294,1), (191158380,140201324531038,1),
  (191845379,465117008239769,1), (192797939,68768058643169,0), (192893400,497922799241638,0), (193376279,44315314177019,0), (194662440,307282137855463,1), (195955200,479361229965388,1),
  (196193340,71004279538963,0), (205861619,135102011903744,1), (205991100,132672363816763,0), (209297639,460138140245669,0), (211264200,386553383584138,0), (213033240,347244104650213,1),
  (214230539,180355845703919,1), (221776380,206804602522288,0), (222701519,273221924459369,1), (223075739,430985557911794,0), (224946839,59596459706669,0), (225042300,530023395519388,1),
  (225525179,161253200617394,1), (226137539,18154420067669,0), (228008639,226868954596169,0), (228104100,82689575961763,0), (238616280,483044427633538,0), (240147180,221544672241663,1),
  (241446539,274413261781544,1), (241786739,197716372262294,1), (253925280,390236581252288,0), (255224639,93929296995419,0), (256143179,446773810366769,1), (257095739,302643831523919,1),
  (258960240,194930050883338,0), (260157539,41144076132044,1), (265696200,73384527834388,1), (268758000,130488649784263,1), (270159419,318533990633744,1), (270765180,86372773629913,0),
  (275800140,471169875994588,0), (277331040,537554782582588,0), (284067000,416009259533638,1), (285468419,19911096689369,1), (286999319,456653903189369,1), (287605080,362612598741163,0),
  (289244639,243028438436669,0), (292640040,167306068372213,0), (300777419,74394761800244,0), (302308319,158031009244994,1), (303601079,189423111636644,0), (304213439,172433816463794,1),
  (305131979,20840388327644,1), (306084539,381148350992294,1), (307949040,351939089820088,0), (308806139,246789279270419,0), (309479940,443545893483463,0), (318223080,202218803054038,0),
  (319753980,142494224265163,1), (320440979,327543024192269,1), (321489000,449771904825013,0), (322584239,66305314484294,0), (323019900,440491120186888,0), (324455339,275019849012794,1),
  (329994000,213251411616013,0), (332926319,191332648240619,0), (333055800,18136562812138,0), (335749979,3698233172519,1), (340955039,237617680333919,0), (342826139,446332214862419,0),
  (348841080,167934492743788,1), (350371980,511760267160913,1), (351426600,360761294511388,1), (352589879,141818145728144,1), (352828019,572390746911869,1), (353637900,355763015725888,0)
])

set_option maxRecDepth 4096 in
private def orb193 : Orbit := (580103632733625, 467207321489663, [
  (7484281,18735036813001,0), (11868001,125372378824201,0), (45066780,81523908524813,0), (72865861,109411855595551,1), (74843881,129230966857501,0), (77623920,166237454892263,1),
  (101039400,550079269023038,1), (112907401,291116273890951,0), (163239049,52357075811731,0), (202078800,52847583822788,1), (252410448,260498671265678,1), (260082781,433094774479876,1),
  (279702720,331981349959013,1), (330034368,456760489868528,0), (353637900,467207321489663,0)
])

set_option maxRecDepth 4096 in
private def orb194 : Orbit := (580103632733625, 561642762729803, [
  (50331648,398302673191268,1), (100663296,314782786633433,0), (150994944,312322398500048,1), (201326592,160888770765113,1), (251658240,182844183645878,0), (292980121,532853139991681,0),
  (343311769,424505343933361,0), (353637900,561642762729803,0)
])

set_option maxRecDepth 4096 in
private def orb195 : Orbit := (580103632733625, 440270758291118, [
  (44906400,477102734972618,1), (53540881,533604453159286,1), (103872529,486480719525491,0), (131752861,313840325626336,1), (141108361,329186982576961,1), (148592761,341464308137461,0),
  (151559100,274526863224368,0), (157948261,356810965088086,0), (176257620,178763723852468,1), (196465500,311358839905868,0), (246797148,493613333150783,0), (297128796,274179085210148,1),
  (347460444,78481842340838,0), (353637900,440270758291118,1)
])

set_option maxRecDepth 4096 in
private def orb196 : Orbit := (580103632733625, 51890124333556, [
  (50331648,571796855425486,0), (86683079,312699363024803,0), (137014727,491001333870893,1), (185238900,355753931955931,0), (187722479,395571310558178,0), (238054127,573873281404268,0),
  (288385775,102853339779308,1), (338717423,123321948987173,1), (353637900,51890124333556,0)
])

set_option maxRecDepth 4096 in
private def orb197 : Orbit := (580103632733625, 566082959059126, [
  (5880600,327113586542251,0), (21223620,120240650847826,1), (38442719,566457124266788,0), (46461719,324418420359788,0), (65546939,514103100269513,1), (83509499,180773711301938,0),
  (88962419,317841281666663,0), (101039400,151723221392251,1), (106920000,492857481609001,0), (122263020,285984545914576,0), (147501119,407290367893163,1), (149581080,214776057663676,0),
  (166420980,242400040174801,1), (166586339,16871415069263,0), (174279600,23249778919876,1), (185238900,289843133947876,0), (190001819,400713229200038,1), (217106039,348359205202763,0),
  (235068599,15029816235188,0), (285400247,460814918922203,1), (290662020,562224371025826,0), (299060219,241546472826413,1), (349391867,107227942779803,0), (353637900,566082959059126,1)
])

set_option maxRecDepth 4096 in
private def orb198 : Orbit := (1826252177124375, 937687255327831, [
  (9450961,1233561616883612,1), (13121881,1274807584421387,0), (13193161,1807526586836987,1), (17933281,708296704986887,1), (18711000,1459473591649081,0), (31904161,1024847082355112,1),
  (37422000,155007750845956,0), (55034521,398206539401687,1), (59097481,1543154843100887,1), (74844000,1198580423488456,1), (84294961,1755347953204862,1), (96519481,1804048011261512,1),
  (101574000,639523634572831,0), (106676881,1013914416260762,0), (120285000,1161309970894081,0), (125459161,763953914194487,1), (130977000,937687255327831,0)
])

set_option maxRecDepth 4096 in
private def orb199 : Orbit := (1826252177124375, 867926200762637, [
  (2673000,756114842979512,0), (7484400,189603963545012,1), (11664119,1313043434025331,0), (19683119,232200308788456,0), (30375119,8577593222206,1), (37422000,1128819368923262,1),
  (38394119,753986645109706,0), (47650680,871404776338112,1), (49086119,530363929543456,0), (56133000,346139864441387,0), (57105119,1275772981430956,1), (63296640,923086470602312,0),
  (67359600,241782597177137,1), (67797119,1052150265864706,1), (73846080,1236655211762987,0), (86508119,1573936602185956,1), (92557080,453975707281112,0), (94527119,493093476949081,0),
  (103783680,349618440016862,1), (114939000,1538794347461387,1), (115010280,245261172752612,1), (119429640,401300134281062,1), (123930119,791257097704081,1), (129979080,714868875441737,0),
  (130977000,867926200762637,1)
])

set_option maxRecDepth 4096 in
private def orb200 : Orbit := (1826252177124375, 263136257582206, [
  (751561,1111673978636237,0), (8235961,433351741418612,1), (10692000,39513542015956,0), (20460481,482051799475262,0), (29403000,561299878337206,0), (35429281,951659502164387,1),
  (38173561,1372567146796862,1), (45657961,694244909579237,0), (46655881,847302234900137,0), (48114000,1083086214658456,0), (49400161,1268209879532612,1), (57882481,742944967635887,1),
  (64368961,1737817582221737,0), (65366881,64622730418262,0), (72530521,641569336579187,1), (74844000,524029425742831,1), (85536000,300406710176581,1), (93555000,1045815762064081,1),
  (95304481,1003838135796512,0), (104247000,822193046497831,1), (105461881,213704540795762,0), (105533161,746423543211362,1), (109952521,902462504739812,0), (110273281,1473445838485637,0),
  (112266000,1567602098385331,1), (122958000,1343979382819081,0), (124172881,1257277213438262,0), (124244161,1789996215853862,0), (130977000,263136257582206,1)
])

set_option maxRecDepth 4096 in
private def orb201 : Orbit := (1826252177124375, 12210358506362, [
  (2115839,607703801527831,0), (4740120,739232653780637,1), (20826839,1129490137849081,0), (33679800,1525390733837987,0), (34677720,1678448059158887,1), (37422000,273103526666987,0),
  (44906400,1421033466573737,1), (60552360,1472715160837937,0), (66267839,1092219685254706,1), (71101800,1786283901998612,0), (74844000,533996694827612,0), (76959839,868596969688456,0),
  (93483720,1044850365054512,1), (95670839,1390383306009706,1), (102037320,1052304455573387,1), (103689839,309540180772831,0), (112194720,262170860572637,1), (114381839,85917465206581,1),
  (122400839,831326517094081,1), (130977000,12210358506362,1)
])

set_option maxRecDepth 4096 in
private def orb202 : Orbit := (1826252177124375, 547812787768262, [
  (119,1111812452824081,1), (4811400,1807554085458137,1), (7555680,402209552966237,0), (10692119,888189737257831,0), (18711000,1591385460410762,0), (18782280,297852285701987,1),
  (29403119,1409976073579081,0), (44977680,663102721126862,1), (48114119,105510232775956,1), (56133119,850919284663456,1), (56204280,558745453862612,0), (63688680,1706675393769362,1),
  (64686600,33480541965887,1), (74844119,1372705620984706,1), (85536119,1149082905418456,1), (102108600,294373710126512,0), (104247119,1670869241739706,0), (112266000,1330492292250137,0),
  (130977000,547812787768262,1)
])

set_option maxRecDepth 4096 in
private def orb203 : Orbit := (1826252177124375, 216879648433456, [
  (11151961,262172824759862,0), (18711000,738665984754706,1), (19634281,1563160089987512,0), (22378561,157815557495612,0), (26730000,1484075036642206,0), (29862961,1305745497402362,1),
  (37422000,1260452321075956,0), (38024521,209497251759812,0), (38345281,780480585505637,0), (41089561,1201388230138112,0), (42087481,1354445555459012,1), (45441000,179609195839081,0),
  (56133000,1782238657397206,1), (64152000,701395532160331,1), (67284961,1566638665562987,1), (74844000,477772816594081,0), (75446521,470390419920437,0), (79509481,1615338723619637,0),
  (86993881,937016486402012,0), (89666881,825205128618887,0), (93555000,999559152915331,1), (97222561,679601893816862,0), (98220481,832659219137762,1), (104706961,1279656599237,0),
  (112266000,1521345489236581,1), (115933561,1723174566459362,0), (130977000,216879648433456,1)
])

set_option maxRecDepth 4096 in
private def orb204 : Orbit := (1826252177124375, 1531575959409512, [
  (7290119,274626752848456,0), (15040080,707650487389862,0), (15309119,1020035804735956,1), (23522400,182385575493137,1), (26001119,796413089169706,0), (44712119,1318199425490956,0),
  (52462080,968543655550487,1), (52731119,237356300254081,0), (56204280,1542508625503862,1), (60623640,1698547587032312,0), (63423119,13733584687831,1), (63688680,864186388286237,0),
  (71173080,185864151068612,0), (74844000,227110118606387,0), (82134119,535519921009081,1), (90153119,1280928972896581,0), (90882000,1382494149032012,1), (100845119,1057306257330331,0),
  (101110680,1125079556446862,1), (108595080,446757319229237,1), (112337280,1020722289182612,1), (116756640,1176761250711062,0), (117077400,1747744584456887,1), (119556119,1579092593651581,0),
  (130977000,1531575959409512,1)
])

set_option maxRecDepth 4096 in
private def orb205 : Orbit := (1826252177124375, 1679864238148112, [
  (4837439,213786053554081,1), (15966720,476277089033762,0), (23548439,735572389875331,1), (42259439,1257358726196581,1), (44906400,1262435169091112,0), (48577320,1303681136628887,0),
  (50278439,176515600959706,0), (53388720,737170257194387,1), (57130920,1311135227147762,0), (60970439,1779145062517831,0), (67288320,521001632147012,0), (68989439,698301937280956,1),
  (71778960,1209759596091062,0), (82328400,1523328337251737,0), (85999320,1564574304789512,1), (90810720,998063425355012,0), (94552920,1572028395308387,1), (98392439,996465558035956,1),
  (106411439,1741874609923456,1), (109200960,1470652764251687,0), (113263920,789348890826512,0), (119750400,1784221505412362,0), (125122439,437408769120331,1), (130977000,1679864238148112,1)
])

set_option maxRecDepth 4096 in
private def orb206 : Orbit := (1826252177124375, 1569811809013456, [
  (18711000,265345968210331,0), (23327881,437474570403887,0), (28139281,1697215868093762,0), (37422000,787132304531581,1), (45441000,1532541356419081,1), (56133000,1308918640852831,1),
  (57078961,657121771026737,0), (58076881,810179096347637,0), (60749881,698367738564512,0), (64152000,228075515615956,1), (69303481,705821829083387,1), (76787881,27499591865762,0),
  (82863000,749861851937206,0), (87016561,1596337176404987,0), (88014481,1749394501725887,0), (93555000,526239136370956,0), (98243161,1491979909140737,1), (102662521,1648018870669187,0),
  (102983281,392750027290637,1), (112266000,1048025472692206,1), (114209881,288392760026387,1), (116882881,176581402243262,1), (130977000,1569811809013456,0)
])

set_option maxRecDepth 4096 in
private def orb207 : Orbit := (1826252177124375, 815841848117312, [
  (320760,1386825181863137,1), (10549440,1129410589277987,1), (11304479,1383164917957831,1), (11547360,1282467914598887,1), (18711000,33162343635437,1), (19323479,302321792720956,1),
  (29260440,346731084796112,0), (30015479,78699077154706,0), (47971440,1390303757438612,0), (48726479,600485413475956,1), (66682440,607624252956737,1), (67437479,1122271749797206,1),
  (67680360,760681578277637,0), (75456479,41428624560331,0), (86391360,1804254250920137,1), (89135640,398909718428237,1), (104104440,868517421117362,1), (104859479,339592245315331,1),
  (105102360,1021574746438262,1), (115331040,764160153853112,0), (122815440,85837916635487,0), (123570479,861378581636581,1), (130977000,815841848117312,1)
])

set_option maxRecDepth 4096 in
private def orb208 : Orbit := (1826252177124375, 1478395590292637, [
  (2673000,1366584232509512,0), (3159119,45700731774706,0), (11226600,1374038323028387,0), (18711000,695716085810762,0), (21870119,567487068095956,0), (26195400,17393848593137,0),
  (29889119,1312896119983456,0), (40095000,1627477400670137,1), (48600119,8430279180331,1), (48648600,1634931491189012,0), (59292119,1611059740738456,0), (63617400,278287016753762,0),
  (67359600,852251986707137,1), (73846080,20872424168612,0), (77588280,594837394121987,1), (78003119,306593899935331,1), (85072680,1742767334028737,1), (96714119,828380236256581,1),
  (111268080,281765592329237,0), (112266000,434822917650137,1), (114939000,323011559867012,0), (115010280,855730562282612,1), (115425119,1350166572577831,1), (123444119,269323447340956,0),
  (130977000,1478395590292637,0)
])

set_option maxRecDepth 4096 in
private def orb209 : Orbit := (2900518163668125, 292849836771214, [
  (50331648,367412841389134,0), (100663296,1830977898158404,0), (150994944,2109952575145774,0), (196465500,615129632734339,1), (209148361,2013400404173603,0), (259480009,1016629995117818,1),
  (284990281,2343251217565703,0), (296216881,2048595404113703,0), (346548529,2276488219717793,1), (392931000,937409428697464,0), (443262648,1011972433315384,1), (463617961,1135571626597853,0),
  (513949609,2072479993320818,1), (548815381,1219875928779953,0), (550686481,1170766626537953,1), (576298800,464732394618214,0), (589396500,1259689224660589,1), (637630261,2369442845428103,1),
  (646379881,2388414236591828,0), (696711529,268268538750293,1), (717214381,2601075054336203,1), (767546029,2828967869940293,0), (803284981,342047151204203,1), (853616629,2503618742587043,0),
  (890228761,1540723370094353,1), (940560409,2477631736817318,1), (990892057,130595556959858,1), (1041223705,906633311089223,1), (1067377381,40375723146203,1), (1117709029,820748188972793,0),
  (1126985281,547692354342578,1), (1165695300,1431571782507589,0), (1216026948,539295399236134,0), (1224282481,894526801426703,0), (1274614129,155580229141418,0), (1319975881,2112174411480578,1),
  (1362160800,1753851578470714,0), (1389812461,30612326152853,0), (1440144109,967520692875818,0), (1490475757,1521002676686483,1), (1540807405,2297040430815848,1), (1591139053,2733206332495538,0),
  (1641470701,2328107043745928,0), (1691802349,229648932324893,0), (1742133997,65157526001558,1), (1768189500,292849836771214,1)
])

set_option maxRecDepth 4096 in
private def orb210 : Orbit := (2900518163668125, 1738213383414953, [
  (50331648,1956825414380918,0), (88452119,2207421114765589,1), (138783767,940637774920384,0), (189115415,2037338874229654,1), (239447063,1720159620344524,1), (284917619,2529700910728714,1),
  (335249267,1262917570883509,1), (385580915,2359618670192779,0), (435912563,2042439416307649,0), (481383119,2851980706691839,0), (531714767,1585197366846634,0), (575033580,899730511087853,0),
  (577902600,244325948249828,0), (628234248,1844137104772043,1), (678565896,171468213384458,0), (728897544,1277938295864948,1), (779229192,760512674785763,1), (829560840,215801268891653,1),
  (879892488,2563530508576118,1), (930224136,2695077934592033,0), (980555784,434225080344773,1), (996031080,1452210161310353,0), (1031486519,1433949604454089,1), (1081818167,167166264608884,1),
  (1095199380,1749935306152478,0), (1145531028,191404462236068,1), (1154201400,2521769839722578,0), (1204533048,2187902220466043,0), (1254147419,445624896833839,1), (1304479067,1112520332767384,1),
  (1354810715,1242382044187279,1), (1405142363,2858881566080899,1), (1417028580,2004689811532853,0), (1450612919,767904692796964,1), (1500944567,1434800128730509,0), (1504097100,2039884811472953,1),
  (1515591000,2566932858748703,1), (1565922648,2785544889714668,1), (1600396380,92496355484978,1), (1639832040,1046386088080778,1), (1690163688,1458365996624618,0), (1740495336,1498384020926783,1),
  (1768189500,1738213383414953,1)
])

set_option maxRecDepth 4096 in
private def orb211 : Orbit := (2900518163668125, 751584693693278, [
  (19566360,569529494667578,0), (27658379,1420107283836964,1), (77990027,883230359354884,0), (128321675,2320044919226029,0), (128357460,1443411989027453,1), (178689108,1684953017334668,0),
  (213162840,1869493649431853,0), (224123879,1742387079800089,0), (274455527,1205510155318009,1), (324787175,2642324715189154,1), (372206340,595721122529978,0), (422537988,993798051733568,1),
  (472869636,309114179116733,1), (523201284,523391498385473,0), (573532932,409261463875163,1), (623864580,2010449442484928,0), (630152579,281385338100589,0), (680484227,711347801507884,1),
  (703391040,604929116700353,1), (753722688,1003006045903943,1), (801953460,1167172163916203,0), (826618079,603665134063714,1), (876949727,1033627597471009,0), (877403340,1838800335530603,0),
  (927734988,2236877264734193,0), (978066636,1552193392117358,1), (1028398284,1766470711386098,0), (1078729932,1652340676875788,1), (1094593500,1027824518804528,0), (1144925148,1462733424689618,0),
  (1195256796,814881528754283,0), (1206451379,453267895947589,1), (1219549079,1248224725989964,0), (1269880727,1678187189397259,0), (1290916440,2587717194721103,0), (1341248088,1052115348145943,0),
  (1376987040,328689291589103,1), (1377984960,2622912194661203,1), (1428316608,2311973572745918,1), (1466799840,871960947641228,0), (1476155340,626414436431228,1), (1526486988,1991330753524193,1),
  (1535157360,1398248970001328,1), (1543514940,1758997719387353,1), (1573186979,2408431991457214,1), (1623518627,2838394454864509,1), (1673850275,2341530238956904,0), (1724181923,522501659219899,0),
  (1768189500,751584693693278,0)
])

set_option maxRecDepth 4096 in
private def orb212 : Orbit := (2900518163668125, 2530974743914339, [
  (50331648,2513821759167259,1), (100663296,927830169550279,1), (107088361,959758383492353,1), (157420009,582070902650318,1), (183367800,2058297709835089,1), (196465500,2853254539877464,0),
  (246797148,2836101555130384,1), (292327261,1898973788870603,1), (331762921,2852863521466403,0), (382094569,1545168629416493,0), (432426217,966103725504908,1), (482757865,2054121424410773,0),
  (533089513,73716587258213,0), (544925761,1070254313536853,1), (550103400,1112943641676589,0), (600435048,1095790656929509,1), (603927781,1842088847106953,0), (614156461,2153728294250978,1),
  (664488109,809201425519568,1), (714819757,193304544926483,0), (765151405,1244490267150848,0), (772764300,124618934056339,1), (780684361,683518558381103,0), (831016009,305831077539068,1),
  (867752881,718713558321203,1), (918084529,1565689302139043,0), (968416177,240776870427083,0), (969229800,446898730019464,0), (1005358921,2576623696355153,0), (1055690569,1268928804305243,0),
  (1106022217,689863900393658,0), (1120351381,2790512246655578,1), (1170683029,736969826805293,1), (1209166261,1039560999635603,1), (1217915881,1058532390799328,1), (1268247529,2457987784839668,1),
  (1318579177,1685555003350208,1), (1368910825,2580204824678198,0), (1374820981,1912683469079828,1), (1375258500,1886415151988089,0), (1386314881,2439731516355578,1), (1436646529,938668746727793,0),
  (1486978177,166235965238333,1), (1537309825,1060885786566323,1), (1541348881,442473733209953,0), (1571724000,2208694947951214,0), (1622055648,2191541963204134,0), (1639519261,1346494138648103,0),
  (1689850909,968806657806068,1), (1740182557,1319749165102358,1), (1768189500,2530974743914339,1)
])

set_option maxRecDepth 4096 in
private def orb213 : Orbit := (2900518163668125, 2179142018044714, [
  (50331648,1015539166235134,0), (93724981,1279633436589953,0), (133766521,1969005266812028,1), (184098169,2094372708590243,1), (234429817,2031210244856783,0), (250630081,2133784514870453,1),
  (300961729,546465040958918,1), (337573861,431942570092478,1), (346323481,450913961256203,1), (386365021,1140285791478278,1), (405931381,958230592452578,1), (419126400,1513097106387589,1),
  (469458048,2283173030356759,1), (514722481,1832113086812453,1), (515328361,1567595184438728,0), (565660009,2622970037424818,0), (615991657,589296821231108,0), (658529881,129511117118828,1),
  (708861529,2409549194764793,0), (759193177,1600539203230958,1), (809524825,968226987333323,1), (825155100,52095364688089,0), (875486748,1789010676546634,1), (925818396,2690815298455279,0),
  (976150044,2419494039252649,1), (1003685461,352139953949228,1), (1021620600,374375160651214,1), (1071952248,2111290472509759,0), (1122283896,112576930750279,1), (1172615544,2741773835215774,0),
  (1179568861,1536901870537478,1), (1218086100,696654956614339,0), (1268417748,2433570268472884,1), (1318749396,434856726713404,0), (1345223581,2410024339981703,1), (1395555229,822704866070168,1),
  (1401453900,223977922535089,1), (1441522861,462635883993728,0), (1491854509,1518010736979818,0), (1500524881,1234470417563828,1), (1550856529,613990331541668,0), (1597822081,1581304864647953,1),
  (1648153729,2894503554404543,0), (1698485377,1118654174981333,1), (1748817025,2420020734862448,0), (1768189500,2179142018044714,1)
])

set_option maxRecDepth 4096 in
private def orb214 : Orbit := (2900518163668125, 2721725254631828, [
  (50331648,2800579587517793,1), (100663296,1315164174417083,1), (150994944,671387459848823,0), (167401080,1808701477115978,0), (217732728,2596571361120818,1), (233474519,2580399471516589,0),
  (265963500,2370944524331828,1), (266569380,2106426621958103,0), (316901028,960617730184193,0), (333928980,338491741246103,1), (341413380,142054532278103,1), (391745028,929924416282943,0),
  (409770900,668342554638203,1), (420997500,373686741186203,0), (422868600,324577438944203,0), (456135419,1592074763896339,1), (506467067,1525242284909884,0), (556798715,462796134584779,0),
  (607130363,141795381142774,1), (652600919,1914354559859464,0), (675467100,2396376127278578,0), (725798748,1508391072275168,1), (776130396,1956654434953208,0), (826462044,346038332495573,1),
  (840997080,1532461652004728,0), (891328728,2320331536009568,0), (930809880,2075733308056853,1), (979601040,2784076529442653,1), (1029932688,708260226460868,1), (1058629619,453352818159964,1),
  (1108961267,1353359727062884,0), (1159292915,1257752964627154,0), (1209624563,1903591599074524,1), (1232199540,1955357054108903,0), (1255095119,775632614123089,1), (1260123480,2134050604469228,1),
  (1261994580,2084941302227228,1), (1312326228,2872811186232068,1), (1349063100,2120136302167328,1), (1399394748,1232151247163918,0), (1445362380,172747846179353,0), (1451560619,1097912410086214,0),
  (1501892267,1997919318989134,0), (1552223915,1902312556553404,0), (1602555563,2548151191000774,0), (1604405880,1799493482945603,0), (1613155500,1818464874109328,1), (1634928419,625235376006964,1),
  (1648026119,1420192206049339,0), (1672763400,2325781505305703,1), (1723095048,2404635838191668,0), (1768189500,2721725254631828,1)
])

set_option maxRecDepth 4096 in
private def orb215 : Orbit := (2900518163668125, 2532163654887589, [
  (50331648,2327757191853634,1), (64370581,444657447242453,1), (114702229,947698230941543,1), (165033877,1239280111787708,0), (196465500,2854443450850714,1), (229900561,2481261135636728,0),
  (280232209,1759638694675943,0), (330563857,826557350862233,0), (380895505,758043702922223,1), (431227153,1392927581559413,0), (454575121,1473848109942653,1), (484370161,1603432358060978,1),
  (534701809,2815488692878943,0), (571438681,1638627358001078,0), (602494200,1393441709151214,1), (652825848,2155874634006634,1), (703157496,386451065659654,0), (726739981,463073435583203,1),
  (777071629,966114219282293,1), (798959700,1715721505114339,1), (849291348,2478154429969759,1), (899622996,708730861622779,1), (949954644,2260264891049524,0), (995425200,2038001301077464,0),
  (1045756848,2800434225932884,0), (1088129581,508236454609328,1), (1138461229,1563756888530918,1), (1157966161,1327192532949728,1), (1178793000,1565324266998214,1), (1191890700,2360281097040589,0),
  (1242222348,222195858227884,1), (1292553996,1353290453549029,1), (1342885644,4306319307649,1), (1393217292,1623965966542369,0), (1410564661,498473057615978,1), (1460896309,1710529392433943,0),
  (1500377461,1041744713668103,1), (1509127081,1060716104831828,1), (1509732961,796198202458103,0), (1545528600,619970198839714,1), (1595860248,1382403123695134,1), (1646191896,2513497719016279,1),
  (1696523544,1164513584774899,0), (1746855192,2784173232009619,1), (1768189500,2532163654887589,0)
])

set_option maxRecDepth 4096 in
private def orb216 : Orbit := (2900518163668125, 2482569082860589, [
  (50331648,1387753223074759,0), (100663296,225948084270904,0), (102910381,613600656677453,0), (153242029,1027109165044043,1), (172746961,1432556735017853,1), (196465500,2804848878823714,1),
  (246797148,1710033019037884,1), (297128796,548227880234029,0), (339274861,2862865162816103,1), (355508881,2685399345011828,1), (392931000,226610511118714,1), (425345461,603837259684103,0),
  (475677109,1173881668947068,0), (523907881,1166080306899953,0), (574239529,1579588815266543,0), (591873361,2034145687482353,1), (642205009,670511320966568,0), (680812981,2020231385180453,1),
  (731144629,914420855435168,1), (781476277,2096412133033208,0), (831807925,1678103892320573,0), (882139573,495737348345138,1), (932471221,2496144647329778,0), (933411481,1191511909846703,0),
  (983743129,85701380101418,1), (1012870861,2586625337704853,1), (1063202509,1222990971189068,0), (1088712781,15957987428828,0), (1139044429,2777505009241043,1), (1165695300,720772864928839,0),
  (1216026948,1559635780921759,1), (1266358596,2331509417896654,0), (1316690244,2090760155149024,0), (1362160800,1043052660891964,1), (1412492448,1881915576884884,1), (1462824096,2653789213859779,0),
  (1513155744,2413039951112149,0), (1563487392,1724513865994369,1), (1613819040,2459753898693814,1), (1664150688,393237581555359,0), (1714482336,2197262101918879,0), (1764813984,2133027736980499,0),
  (1768189500,2482569082860589,0)
])

set_option maxRecDepth 4096 in
private def orb217 : Orbit := (2900518163668125, 2710735557314903, [
  (4490759,2499289292730289,0), (10444140,201111910859978,0), (21209040,2628277128962603,0), (29203740,1100757031484228,1), (30882060,1530124546035203,0), (32412960,1200056170022828,1),
  (33508199,2674550483685139,1), (37590599,1645948383909889,0), (37686060,1464370490167703,0), (39507059,2322583499841664,0), (41162699,273010976443264,0), (48817199,393661176738889,1),
  (52899599,626153930732389,0), (56371140,1522804829030603,0), (64806599,43162942778014,1), (79435199,2641794773197639,0), (80115599,1671667682514889,0), (81521759,112325210102164,1),
  (88665959,645297014967664,1), (96830759,1740829949839039,1), (98094240,1128599385398603,0), (102298140,826745981171228,1), (106140899,1829659392766264,1), (108957960,334213556136578,0),
  (114231060,850746847035203,0), (126962759,15860509269664,0), (130126500,1264025010783653,1), (134592959,486431819103289,1), (136366740,569568593078603,0), (143681040,1192485152593853,1),
  (149926259,2395562876186539,1), (157104479,1354103553457714,0), (164758979,1600863239130214,0), (165235259,114673569240289,1), (169633559,2481994624214164,1), (172413479,1343184983295214,1),
  (184942559,2218857083297914,0), (193157460,1853532594248453,0), (200251559,2838485940019789,0), (206671500,524291882274278,0), (213644099,1268165856287389,1), (217216199,1912980214850764,1),
  (225551099,1315722295217389,1), (229048560,2452501089873953,0), (231429960,2051158714189703,0), (232303140,1534078685999978,1), (239957640,640393718199353,0), (242266259,1384884562541539,0),
  (248514599,290468556958639,1), (257575259,1373965992379039,0), (258838740,2790951692639228,1), (260517060,1328676926537078,0), (272373959,2027587997540164,1), (272884259,1110828451462789,1),
  (280052759,1672207602920914,1), (293660640,553781727108728,0), (295337459,1506772200788914,0), (303016259,1277501291546539,1), (304425540,1845961576819478,1), (333157979,219664113573964,0),
  (339587640,236051335379978,1), (342698040,2043587696760728,1), (343770599,1427576980659889,1), (353341559,837657957741664,0), (354775140,981053107269353,1), (359175060,249133631081453,1),
  (360996059,1336636614167914,1), (362429640,1474572478614353,0), (364788360,1897364587578578,0), (372442860,1255898590531703,1), (386295599,318310910873014,1), (388965240,2227007543746103,0),
  (393950099,2835041333329264,1), (395356259,2158465258554664,0), (410154959,416007041555164,0), (413343000,103381002509903,1), (419243040,421088170613228,1), (421261560,973277467747703,0),
  (423787140,1755370373491853,0), (428916060,1466796839092703,1), (433628759,1878949862394664,1), (435284399,2225457561156889,1), (454405140,1333367636711228,0), (457515540,2258137600453853,0),
  (457855740,489317102384228,1), (481647060,1209421876873328,0), (482233500,1266208724816153,0), (486724259,2533682788742164,0), (493902479,1492223466013339,0), (494378759,132143281500289,1),
  (500332140,2276732098751228,1), (503442540,1940407208725103,0), (504515099,304056110938639,1), (512169599,46377855103639,0), (514646460,2403828530438453,1), (528160500,570149876956778,1),
  (531050699,680273643504514,0), (533187360,2035484500134203,1), (538604640,2852686674823103,0), (539385599,1470220063016764,1), (546359699,1930449927110764,0), (556100759,1539382330340914,1),
  (562349099,1453842207773014,1), (571459860,1476453707814203,1), (573065399,613876605171889,1), (579064259,1523004475097164,1), (579987540,2461768933984478,1), (580327740,2206262260437353,1),
  (589660560,1111397380303328,1), (594373259,1512085904934664,0), (596028899,597498749928139,1), (599719140,505549376692478,0), (604119060,530286812765828,1), (615149640,95201780283728,1),
  (627933060,1561242470998328,1), (646992479,2265804162026464,1), (647468759,401286036005914,0), (651867059,1633621722587914,0), (653422140,40608929471228,0), (655123259,1152483663185914,0),
  (661076640,912456756946853,0), (672181740,2831896330748603,0), (672914099,1823375149050514,0), (673860060,2630716418415203,0), (674830559,1238915411213539,0), (690139559,975777870297289,1),
  (691795199,313409686044514,1), (695877599,1302559352299264,0), (700130099,2112231988571764,1), (707104199,50272145128264,1), (714536640,2107303619531228,0), (722413199,669901001850139,1),
  (730748099,72643082216764,1), (732154259,2296585171110289,0), (733809899,1255888530726889,1), (740732040,1097493592180103,0), (741464399,2133195643283764,0), (745276140,2431775795058728,1),
  (746952959,554126954110789,0), (747463259,141805349540914,1), (748386540,2599888846540103,0), (748726740,2344382172992978,0), (749118899,1371079445941264,0), (750405060,2017092775282703,1),
  (751935960,425929545501578,1), (757209060,2707995631676453,0), (764863560,1814310663875828,0), (770476860,562023456704828,1), (779736899,2105899217877514,1), (785225459,526830528704539,0),
  (785249759,429128389920289,1), (790208460,371336694689078,0), (796332060,1699362383553953,1), (798736140,726104493974978,0), (800082479,769414121255839,0), (816403860,2262044831006078,1),
  (825271740,721882646845478,1), (834604560,635893649726453,1), (843229559,2758234449325414,1), (844885199,1843647294318889,1), (850884059,1743899281229164,0), (856622099,2070680763231139,0),
  (860194199,1832728724156389,1), (874407960,1890655732800953,0), (900553259,915386045554039,1), (901476540,363765677260103,0), (909131040,1235613504735728,1), (909863399,751996517727514,1),
  (911149560,2796678684885203,0), (914456099,1581043550166139,0), (915862259,1661124387652789,1), (917953560,2604815143640828,1), (921208140,46969429867478,0), (930685259,703730429507164,1),
  (931221360,1593828337061078,1), (933849000,117575143721153,0), (936638640,2411030511749978,0), (945994259,818921344721539,0), (947743740,1177732951129853,0), (950952960,1024813118914703,1),
  (976135979,265522108256464,1), (986748599,968997033834889,1), (996879960,328754271055328,1), (1002057599,1714735375933639,1), (1005407640,1566288467979353,1), (1020838140,1029831386193728,0),
  (1020938699,709207854435139,0), (1028492640,136146418393103,1), (1028593199,451529598600139,1), (1035152460,2544132157026578,0), (1044582599,227140850016139,1), (1045988759,1316097570517789,0),
  (1055298899,269941645053139,0), (1056321000,573425448005528,0), (1062221040,1017242101485728,1), (1064239560,2704416767012078,1), (1075200599,457522680444889,1), (1076096459,2715457917777664,1),
  (1078262399,2271315555839389,0), (1086352560,2742935056196453,0), (1097383140,2307850023714353,1), (1099620360,1731948249616703,0), (1100493540,1214868221426978,0), (1100833740,581033091749228,1),
  (1111697460,669413660125328,1), (1117821060,2375767805120828,0), (1137892860,2560121796442328,0), (1141755059,23132623619164,1), (1146420540,2536561139597603,0), (1147493099,349914105621139,1),
  (1149409559,2161534589944789,0), (1154415240,165159104228,1), (1159843979,2152251032336464,1), (1168510860,2012009574284828,1), (1171138500,2175179690844278,1), (1174028699,2365554948086389,1),
  (1184693040,2734187259538853,0), (1189337699,2228526892547014,1), (1196770140,1671652670047478,0), (1199078759,2215787751907789,1), (1201074599,59480139298639,1), (1223305740,2045759279048603,0),
  (1223697899,1789260683165014,1), (1235945099,1730082032884264,0), (1242697140,2362798161333728,1), (1244495459,1334258792221414,1), (1252710360,630810448728578,0), (1259804459,1449449707435789,1),
  (1267483259,841850342062789,1), (1274661479,52609990087714,0), (1275137759,1719157454619664,0), (1280969640,290453544491228,1), (1293610500,1496044626736778,1), (1297624979,1423436473989589,1),
  (1302499559,665144549174164,0), (1305279479,2426853071923339,0), (1308237599,991926031176139,1), (1310154059,1542451661731039,0), (1316838060,1461337554011453,1), (1318368960,1257378663375953,0),
  (1325463059,1909861547699164,1), (1326896640,981599035777478,0), (1336909860,2150129486840453,0), (1354260060,847471275986453,1), (1356641460,193909929548453,0), (1357514640,2577348065026853,1),
  (1365169140,1809772582603103,0), (1366071599,1385055215749264,1), (1373726099,2388471813683014,1), (1375182360,2726084062912328,1), (1376787899,2058403437670639,1), (1384442399,2809601064850639,1),
  (1387259460,276345134275328,0), (1388254140,1302076886228,0), (1389930959,1230532375677664,1), (1396689599,732670648539889,1), (1399751399,528711757904389,0), (1407841560,518822314095203,0),
  (1413454860,2167053270592328,1), (1420573259,1237102581945289,0), (1428203459,68250581879539,1), (1429637040,1249807645946978,1), (1429977240,2003176855414853,1), (1431655560,1801996943081453,1),
  (1433186460,2354694964707203,1), (1435405979,2586264196295839,1), (1439310060,2295516314426453,0), (1441714140,1196148939470603,1), (1443060479,1571929028199589,1), (1451191259,2476360295389039,0),
  (1454355000,2780068477846778,0), (1457144640,785801343061853,0), (1470898559,2184463587286039,1), (1481332979,1922961058923964,0), (1486207559,2299654502500414,0), (1492627500,2094928200149903,1),
  (1497654360,785854145036078,0), (1503172199,1374148777331389,1), (1503852599,2547882938055514,0), (1510726140,204933410416853,1), (1510826699,2503674860642014,1), (1511507099,1533547769959264,0),
  (1515004560,1879276156342703,0), (1515855060,420797817525203,0), (1522563599,460737592770514,0), (1535366459,370149046872664,1), (1535876759,2353907664463414,0), (1535926860,1487918206484828,1),
  (1543020959,112470791037664,1), (1544454540,2347123947278228,0), (1545186899,677204312114389,1), (1546473060,2773203759035828,1), (1552449240,2837355615829853,1), (1555658460,414465046830953,0),
  (1560495899,1927380595720639,0), (1560931560,300450910845203,0), (1573663259,1506245336450914,1), (1574199360,1433325355672328,0), (1583067240,2793681335179853,0), (1588947959,2349685817333914,1),
  (1592400060,2707692338060828,1), (1596626759,2877071820352789,0), (1606858560,2504910226653953,1), (1619590259,1095161169832789,0), (1623988559,2579715827168539,1), (1625543640,923921255617478,0),
  (1636648740,1456156490273603,0), (1646952059,1680571574286664,0), (1653372000,1739528741360528,1), (1663816140,869328404804978,0), (1666926540,406894029401978,1), (1683308099,2237734886717389,0),
  (1686658140,594535723516853,1), (1691644500,2189373832055528,0), (1696110959,1642708399312039,0), (1696621259,221510911727164,1), (1696671360,2771942057594828,0), (1698276899,568018610489389,0),
  (1705199040,1108958090850728,0), (1707217560,1408928417231453,0), (1718178599,503380675127389,1), (1719074459,617454661053289,0), (1726753259,1397059634825914,0), (1729330560,438570823400828,0),
  (1734407759,1139381378990914,1), (1737571500,358329615804278,1), (1742037959,1988281144955164,0), (1748015640,2388647442916853,1), (1749692459,91179579220789,1), (1751466240,31283084067353,0),
  (1754675460,2400552959389703,0), (1757371259,1375222494500914,0), (1763203140,737568992645603,0), (1768189500,2710735557314903,0)
])

set_option maxRecDepth 4096 in
private def orb218 : Orbit := (2900518163668125, 917818942323728, [
  (2796239,466091150016214,0), (53127887,2260328955227884,1), (103459535,1442458776542779,0), (153791183,552054589126399,0), (199261739,788370945979339,0), (249593387,2582608751191009,1),
  (299925035,1764738572505904,1), (350256683,874334385089524,1), (382629539,315693911900089,0), (395727239,1110650741942464,0), (418253220,962221936434203,0), (468584868,1163364255140168,0),
  (518916516,843506206886333,1), (569248164,1972905286708073,1), (573554520,2687186177684453,0), (584781120,2392530364232453,1), (635112768,659993907159668,1), (682345620,660550508376203,0),
  (732677268,2381011865194043,1), (749365139,2270858007409714,0), (799696787,1164577648953259,1), (839250720,1514701586656703,1), (889582368,1715843905362668,1), (934944120,2732349196710578,0),
  (972026039,1282533299789464,0), (1004780700,650787111382853,0), (1005778620,44491850786828,1), (1056110268,1212473557382168,1), (1106441916,1859454897017708,1), (1156773564,1055175201060698,1),
  (1168491539,1604813095752589,1), (1171308600,2081095539181103,1), (1221640248,2024414021116568,1), (1247150520,2410946352573203,1), (1258377120,2116290539121203,0), (1308708768,383754082048418,0),
  (1359040416,1030735421683958,0), (1395983160,1073682513487028,0), (1446314808,86993584214618,1), (1496646456,1479822451650533,0), (1546978104,1421390283493898,0), (1574520239,143811354053089,1),
  (1608540120,2456109371599328,0), (1658871768,1276052564749043,1), (1709203416,2475513554607083,0), (1759535064,2223713508872573,0), (1768189500,917818942323728,1)
])

set_option maxRecDepth 4096 in
private def orb219 : Orbit := (2900518163668125, 2393039088723728, [
  (50331648,1063798218219818,0), (67359600,625104208011728,1), (82403039,648164373348214,0), (95500739,1443121203390589,0), (143201520,954955021403828,0), (193533168,850377375559793,1),
  (243864816,1967403160690958,1), (251992620,1828837515763703,1), (252598500,1564319613389978,1), (302930148,235078742886068,0), (311600520,2336154146960078,1), (361932168,2231576501116043,0),
  (412263816,448084122579083,1), (449138639,2603328468857839,1), (488357100,1177583858234228,1), (538688748,2748861151398443,0), (589020396,2641223711869733,0), (639352044,1013538244724723,0),
  (664240500,2362345774822478,0), (714572148,66265516429193,0), (732598020,2888633797182578,0), (740955600,348864382900478,0), (791287248,1920141676064693,0), (829895220,334950080598578,0),
  (868265039,1937283557200714,0), (918596687,1159652160635509,0), (965630160,2241969520874528,1), (1015961808,2883239402830868,1), (1066293456,1845594552094283,0), (1082493720,2406748768932953,0),
  (1132825368,1335331735199543,0), (1161953100,901344033122978,1), (1178793000,459360312944978,0), (1218228660,1413250045540778,0), (1268560308,2054519927497118,0), (1274293739,476281815501214,1),
  (1324625387,665489806825384,0), (1374957035,1590223426075279,0), (1425288683,631032246635149,0), (1470759239,798561611464339,1), (1503491220,58710255487328,1), (1553822868,1887811385422043,1),
  (1590435000,1257386474377478,1), (1640766648,1861824379652318,1), (1667224739,1120841407427464,1), (1670019120,1489018683285578,1), (1720350768,1384441037441543,0), (1768189500,2393039088723728,1)
])

set_option maxRecDepth 4096 in
private def orb220 : Orbit := (2900518163668125, 2758302464676203, [
  (50331648,1427023461075293,1), (70858919,561543716725714,0), (88814880,1007351217656228,0), (98170380,761804706446228,0), (148502028,1106380641853568,1), (167401080,1845278687160353,1),
  (217732728,1223015234678318,1), (268064376,2143361175948983,0), (318396024,615034697282723,0), (368727672,569691654796163,1), (419059320,107269872693428,0), (420997500,410263951230578,0),
  (471329148,1979503111297793,1), (476887619,2001060138694339,1), (519167880,1314284356668728,1), (569499528,1658860292076068,0), (578169900,2086118890238828,0), (586527480,2446867639624853,0),
  (636859128,2791443575032193,1), (673596000,2482062639564953,1), (723927648,1150783635964043,1), (771766380,485564881334978,1), (811202040,1439454613930778,1), (861533688,854023138130243,1),
  (911865336,1811201056082408,1), (962196984,319706554097648,0), (1012528632,311195488292588,0), (1024364880,2557363569669353,0), (1053186419,2172942696541339,1), (1066284119,67381362915589,1),
  (1116615767,2297270117611009,0), (1166947415,11944109085904,0), (1192763880,1038044531557478,0), (1232199540,1991934264153278,1), (1282531188,1406502788352743,0), (1332862836,2363680706304908,1),
  (1347192000,2205822814453703,1), (1397523648,874543810852793,1), (1419922019,1227588628382839,0), (1470253667,556959219410134,1), (1520585315,1172151374553154,0), (1570916963,797649627314899,1),
  (1621248611,2188019301137119,1), (1642582919,239263920762589,0), (1692914567,1502313287568634,1), (1743246215,1150666054822279,0), (1768189500,2758302464676203,0)
])

set_option maxRecDepth 4096 in
private def orb221 : Orbit := (3287253918823875, 314183844105746, [
  (4724039,2166551637140698,0), (5132279,2996748758969773,0), (6123600,923003316366746,1), (7014719,464758219341223,1), (7620480,150759538611296,0), (14930039,339474501381823,1),
  (15338279,1884292040346523,1), (16624440,373677110963771,0), (17220719,2925403586396098,1), (18241319,2499724930994098,1), (20706840,1684742620842896,0), (21432600,1015811162747996,0),
  (25401600,2770841911093871,0), (26156639,2374441213034698,1), (27011880,1697556978298796,1), (29597400,1351156847672246,0), (33135480,3163920951122546,1), (34587000,968513534369996,0),
  (35115239,1941062943710698,0), (36135839,3087549206007073,0), (36362639,3262921662391198,1), (36741600,3252480260536121,0), (37156439,375085215771073,0), (37383239,1122154005863698,1),
  (38057040,3076241597585771,0), (38403839,1696943934451573,0), (46947600,1313414990143871,1), (47589239,2010634455220198,0), (48609839,3157120717516573,1), (48875400,2198526858409496,1),
  (49018079,1414684337657398,1), (50485680,410621508478796,0), (50900519,2455795883706973,1), (51030000,766467415470371,1), (56019600,383824102168121,0), (59224079,1874392536732523,1),
  (59489640,1634007664821146,1), (61530840,217141210067396,0), (64297800,703976798906996,1), (65613240,1528206719946521,1), (65733239,2033870790091948,1), (66980639,68475589948573,1),
  (67388879,1327444962059023,1), (69021839,2647296281395573,0), (69877080,99405863613671,1), (70042439,2793313959702073,0), (70421400,2313264855157871,1), (71918280,1541021077402421,1),
  (79001039,73150355544073,1), (80497919,2974282385490223,1), (83575800,2123043143352746,1), (85004640,2074535575644146,0), (85617000,3278810190287246,0), (85730400,1977300451257746,1),
  (87045840,2229834038588771,0), (87165839,1241291781996073,0), (89699400,2731862615613746,1), (91883279,2830932073435273,0), (93350880,384635311492046,1), (93765719,3014499118922098,0),
  (93895200,1026329385337871,1), (99474480,2279771534597171,1), (103971719,615725649454723,1), (105008400,2824670461994996,1), (106437240,60605309171021,0), (112295279,2892803971022773,1),
  (113173200,3160016146919246,0), (114177719,2504674682801098,0), (115327800,2156728954261496,1), (116824680,1384485176506046,0), (118865880,1682707722877796,0), (120317400,1774085640959246,0),
  (120845639,771684079306948,1), (122501279,2066195419253773,1), (122886839,2207112103336948,1), (123787440,22863451642646,1), (125404319,1252387475630098,1), (125828640,3179567666556896,1),
  (126441000,3240449613782996,1), (128482200,1966507242456371,0), (131278439,2550157402183198,1), (132678000,1118518512743246,1), (133092839,1094655384713698,0), (134340239,2416514103394198,1),
  (135610319,568703007288223,1), (138257280,228099410595671,1), (142278239,2980510823180698,1), (143525639,1015115623037323,0), (143933879,2417009078574898,0), (144319439,3129622096366573,1),
  (144954479,2848874923735648,1), (145816319,2743500207488848,1), (147261240,1022713316656646,0), (149302440,1320935863028396,0), (151343640,3191323327098521,1), (151463639,1007416009115323,0),
  (152711039,2329274727795823,1), (155160479,1164721871403898,1), (155607480,2905915138182671,1), (156181079,1596587716564648,0), (157042919,1491213000317848,0), (159689880,3073587980644796,0),
  (163182600,175934526274121,1), (165337200,1173584501596121,1), (165366479,2624898654468898,1), (166387079,3199688583056773,0), (167248919,1950921199392973,1), (171347400,3083913712886621,1),
  (172776240,2606633894896646,0), (177613679,1947401375885773,1), (181122480,2203050381588671,1), (187184639,1258615913320573,0), (187660919,1155248596417723,0), (188432039,2580474632001073,0),
  (194208840,1164399962132021,1), (194390280,854243014181171,0), (195576239,601192628176948,1), (196862400,2523973039719746,0), (198472680,307295439507671,0), (198638039,1610941996804948,0),
  (198903600,678334334684621,0), (201058200,389667559162496,1), (203394240,1648856920242146,0), (208202400,1862218721744996,1), (208231679,2897753722829773,0), (209252279,3043771401136273,0),
  (209517840,3115220893065896,1), (210114119,1937928100899598,1), (212155319,229026289532848,1), (214212600,342369930784496,0), (215822880,412477665406421,0), (216253800,2927377811990246,1),
  (217008839,809082204070948,1), (218295000,1653435440663621,0), (218823239,68200603737073,0), (219905280,2152315425566921,1), (220478879,1791484193965273,1), (227480400,422803397648246,1),
  (228008639,2096980125631198,0), (230049839,2103167315389948,1), (231297239,137772115246573,1), (231546719,1717045426512223,1), (232567319,2720607605381473,1), (235758600,314183844105746,0)
])

set_option maxRecDepth 4096 in
private def orb222 : Orbit := (3287253918823875, 3053335377113636, [
  (2041200,1779393005787011,0), (5035079,498005099878093,1), (15241079,2672802300078718,1), (19391400,3170891982529886,0), (26467679,1420515092907718,0), (38782800,1430435503393511,0),
  (45859079,2336837896178593,0), (46879679,2054083324203718,0), (54091800,1094471099493386,1), (60215400,274049737483136,0), (62256600,143500033573511,0), (79606800,3107163928014761,0),
  (80559479,1584475621514593,1), (100971479,1646347519102093,1), (110156879,387873122172343,0), (134651279,1176739816412968,0), (143836679,3205519338307093,1), (145945800,79153260082511,0),
  (165269279,126154995377218,1), (173502000,960827800704386,0), (182687400,301892091397511,1), (187722479,908834499859093,1), (188811000,624863396804261,1), (192893400,1935928906683386,0),
  (208134479,399010063738093,1), (209155079,545027742044593,1), (210243600,40173964602386,0), (214326000,2637556225325636,0), (220381679,2579994453697468,0), (235758600,3053335377113636,0)
])

set_option maxRecDepth 4096 in
private def orb223 : Orbit := (3287253918823875, 589569702233126, [
  (839160,2621002841068226,1), (1458119,315640529810413,1), (3499319,2036916720694663,1), (4082400,2043559295539376,1), (5731679,2625815406119713,0), (7772879,3203698929586963,0),
  (8793479,2920944357612088,1), (10154160,515462882421101,0), (12195360,384913178511476,1), (17350200,3124461346393001,0), (18121320,1877756359315451,0), (20162520,1032586238270201,1),
  (21008279,1340431644207463,1), (24244920,1200259080732326,0), (27063839,3150102152778388,0), (27504360,3193278610008101,1), (28395360,72499379439101,0), (29205479,2982816255199588,1),
  (33627960,1515312747435101,0), (34117319,2987269067638663,0), (35669160,1813535293806851,0), (37269839,36708266175388,1), (38782800,1539303330201251,1), (39311039,185819539361263,1),
  (39411479,2156207703430588,0), (41452679,2734091226897838,0), (41595120,2305909890620951,0), (42865200,277735338392126,0), (44906400,433033801336751,0), (46895760,2596214798288726,0),
  (46947600,445408180854251,0), (51658679,478241840857588,1), (51869160,643576994171726,1), (52821720,3088589395102826,1), (55549919,1051297392125788,0), (59142960,3099233325675101,1),
  (60215400,2669702899124876,1), (60844079,2507021362751713,1), (61864679,2938887207912463,1), (62852879,2324813534824588,1), (64297800,1551058990742876,0), (65136960,152314127326976,1),
  (68328360,1011056782096976,0), (69219360,1177531470351851,1), (70949639,2854354482310138,1), (71970239,1428207242918263,0), (72990839,3003465755496013,1), (74079479,1072526327653588,0),
  (76295520,1658729841855701,0), (76493160,3204415551573851,1), (78003119,1833976896607663,0), (79606800,357550086280001,1), (80135039,881259668244763,0), (81256079,1568424676349338,1),
  (81648000,1513317133214501,1), (82176239,1602067275139138,0), (84285479,1961006777010088,0), (85306079,3107493039306463,0), (87188519,2433515584230538,1), (88542720,1447127952106451,0),
  (90651960,2307931039275476,0), (97553279,2429995760723338,0), (102688679,2205086502524713,0), (103080600,1071551784439751,1), (104049360,2942697424778726,1), (105121800,2513166998228501,0),
  (106738679,2743686281491963,0), (107759279,602918624964463,1), (108002160,1269720597757226,1), (109204200,1394523089846501,0), (109641719,3216195088712413,0), (112794239,837330620957638,0),
  (112894679,1521402034182838,0), (113234760,854520881200601,1), (114125760,1020995569455476,0), (116166960,604597698691601,0), (117119520,2763761932768451,1), (117317160,2880206808215351,0),
  (117965279,1491399074320963,1), (118208160,3046681496470226,1), (119358360,3035505271159976,0), (119847719,102801202109413,1), (120868319,1963907881541413,1), (123000239,2440431487449763,0),
  (123243120,1657492403903951,0), (123440760,1202240945642351,1), (124121279,269114827011838,1), (125141879,2987766007006588,0), (128595600,1226231528408501,0), (129434760,542107082128226,1),
  (131407920,1992838088828201,0), (137288639,2197893648906763,0), (137389079,1881496478142088,0), (138552120,606907582868201,0), (138749760,866276541742226,1), (139640760,1032751229997101,0),
  (140593320,905130129239951,0), (141280319,1168235278566163,0), (142300919,885480706591288,1), (143904600,747343041081251,0), (145945800,902641504025876,0), (146716920,799329184365326,1),
  (147494639,3229298181690388,1), (149603879,1444376432154463,0), (150624479,875773693325338,1), (152069400,2654853643703876,1), (152840520,1408148656626326,1), (152908560,1113184696860851,1),
  (153527519,2920447418244163,1), (154949760,3126496244358101,0), (155759879,1651333019116588,0), (156099960,828534684213851,0), (157801079,3086761043146588,0), (160830479,192089224983463,1),
  (162025920,2607226031872076,1), (162712919,947352604178788,0), (166986479,399045811945588,0), (168149520,1500956503007576,1), (170015879,791627912606338,1), (172231920,2954946096313826,0),
  (173939519,2982319315831663,0), (179133239,2753503289242513,1), (181614960,2126607095599601,0), (183283679,974768729465338,0), (184145519,2155710764062663,0), (186186719,2733594287529913,0),
  (187738560,2020806150724976,1), (188419079,2607872555819338,1), (189439679,1181725316427463,1), (193489679,3149565929665963,1), (197814960,956648795964476,1), (198524639,1668888924533638,0),
  (198965160,2803485655206851,1), (199856160,2969960343461726,1), (201586439,248928874900513,1), (201686879,1504696621834213,1), (201897360,838473471572351,0), (203695679,322020209917213,1),
  (203938560,707923767662726,1), (204891120,2581239834885326,1), (205578119,2506524423383788,0), (207619319,2512711613142538,0), (208730639,985204456191763,0), (209171160,2722433469367226,1),
  (210243600,1864130792535626,1), (210771839,562619395669138,0), (211212360,2734807848884726,1), (212913479,252409414663213,1), (217825319,1686103061373538,1), (218356560,62560592080601,1),
  (219957239,3020171167844638,1), (220397760,217859055025226,1), (222098879,2138264853130213,1), (223019039,456818450794513,0), (224282520,2127100106593076,1), (226148879,1104699714399088,1),
  (228031319,1950009041788,0), (233717400,434271239288501,0), (234313679,557752139725588,0), (235758600,589569702233126,1)
])

set_option maxRecDepth 4096 in
private def orb224 : Orbit := (3792985290950625, 2343176745000193, [
  (34518960,1411990936997743,1), (36498719,2655952353943709,0), (63277200,3659239600453693,1), (65136960,2048795544475243,1), (70580160,2326917656425618,1), (79363919,2112241155451709,0),
  (117466200,1464475681654318,1), (125086799,3742108756715534,1), (132836760,1312980036268618,1), (148084200,3420579520766818,1), (149785319,1360354818461459,0), (165094319,2838855201965834,1),
  (167951999,1054536306816659,1), (218283647,2449277387979179,0), (224690760,419882991476743,0), (237119400,1008203299309693,1), (249259680,1237142465328718,1), (251906760,2635055571000493,1),
  (253682399,2770624777057034,1), (260253000,2643731385973318,0), (292912200,684391170679318,0), (298355400,962513282629693,0), (300215160,1660842882012493,0), (323530200,2475582605837443,0),
  (331853760,175013058332368,1), (354148200,2287825193543068,1), (357987719,1711454040386834,1), (377719200,3414154362171193,0), (400852919,1827392457712334,0), (435614760,2662897924914868,1),
  (436982159,883807944489059,0), (446575799,488836787797409,0), (454325760,1238019852652993,1), (459270000,846114792219568,1), (471274319,1900068140493959,1), (486583319,3708393331907084,0),
  (489440999,1759162032803534,0), (489888000,3791693055058318,1), (497372400,2463144767963443,0), (527990400,296438508216568,0), (542777760,2747852799679243,0), (553738799,3417281294381159,0),
  (558608400,933243115694068,0), (570748680,1821831897530593,1), (575171399,2815600887226409,1), (625503047,3730596793248929,1), (631984680,621755053169968,0), (634631760,3009142582567993,1),
  (642978000,2193256377768943,1), (665249760,2821385170273618,1), (673596000,356374925930818,0), (679476719,602043322875584,1), (699208200,3339194178555568,1), (708114960,3218174408878993,0),
  (714578760,3517523341078618,1), (722341919,2696930587653584,1), (738732960,61993725405868,1), (757103760,2093200529436118,1), (758471159,3072645306065309,0), (760444200,1149642910468693,1),
  (768064799,39075686103659,1), (769350960,1853185160563993,0), (792763319,1450307038800209,1), (810929999,1804138142972909,1), (861261647,2719134048995429,1), (872613000,1692094007310193,1),
  (875227799,1813133365006784,0), (892237680,3231083349504343,0), (896660399,881628149943284,1), (910715400,2814386771190943,1), (928843200,3497681423914318,0), (941333400,3121366570759693,1),
  (953473680,1371356889326218,1), (986738760,3406074602475493,1), (990079200,3781816215143068,0), (995085000,3249838013493943,0), (1000965719,2790880684451834,1), (1027744200,301023374473693,1),
  (1043830919,3236643909686084,0), (1079960159,3777271032052184,0), (1081933200,1734332342670568,0), (1089553799,413876604181784,1), (1096283160,242310645400618,1), (1114252319,1825107956878334,0),
  (1129561319,5360261295209,0), (1132418999,3663150696640409,1), (1140350400,1323749977005943,0), (1182693960,1050040336110868,0), (1196716799,2517759090993659,0), (1218149399,596779452203909,0),
  (1250332200,289385565165568,1), (1257379200,2933196679148068,0), (1277609760,3024134619291118,1), (1287997200,1920877247081818,0), (1293440400,549875319488443,1), (1296320760,1599256547029243,0),
  (1308227760,1022340763498618,0), (1311568200,2882294011755568,0), (1318615200,578733007106818,0), (1322454719,3495506410438709,0), (1325918160,3534133565892493,0), (1342186200,715587752008693,1),
  (1356536160,2191989325917493,0), (1366816680,898036872781843,0), (1401449159,29261851270934,1), (1410469200,3478621253265568,1), (1412328960,1868177197287118,0), (1417772160,2146299309237493,0),
  (1423737000,621234241372693,0), (1435741319,880609643321459,1), (1451050319,380161179373334,1), (1453907999,3378301998901034,1), (1504239647,1010041862559179,0), (1518205799,2562735201163034,0),
  (1523075400,3182048624162818,0), (1539638399,1466317582145159,0), (1589970047,2486257745229554,1), (1616789160,3646930794571243,0), (1617809760,1029559151550493,1), (1641963960,2026664442645868,1),
  (1643943719,3540482520608084,0), (1670722200,2294964258649318,1), (1686808919,3161683726070459,1), (1703199960,2310799233874618,0), (1721570760,219195939045493,0), (1724911200,3233536014983068,1),
  (1732531799,2152952864064284,0), (1733817960,1298479801808368,0), (1757230319,3564184216760834,1), (1807561967,2263357095105479,0), (1828733760,3767311296851743,0), (1839694799,628762463879909,0),
  (1859351760,3414641480602993,1), (1862692200,3130733477453068,1), (1905800400,752624768505943,1), (1938278160,603547339776868,0), (1954546200,1742899220798068,0), (1963452960,2611353874847743,0),
  (1965432719,1606509783324959,1), (1968896160,2559651178889368,1), (1999514160,1547331746823118,1), (2000534760,1403646163117993,1), (2008297919,2217185412513584,1), (2024688960,1411277030487118,1),
  (2044427159,1603425707199059,1), (2055306960,3037556061690868,0), (2066715000,636226278095818,1), (2078719319,1960036287386459,0), (2096885999,994568159924159,0), (2147217647,455336503803554,1),
  (2147575680,2789175219427468,1), (2153624760,2938545160961743,1), (2161183799,343913766140534,0), (2180840760,1195820045580493,0), (2182616399,1556269802483909,0), (2198531160,2553226020293743,0),
  (2239429680,3050465002316218,0), (2250423000,169331420147068,0), (2257907400,2633768424002818,1), (2259767160,2507536003613743,0), (2260787760,55076764547368,0), (2281041000,476311219715818,0),
  (2286921719,1321661085585584,0), (2290385160,1660128975501868,0), (2291405760,2835742623431743,0), (2306653200,1645094028842443,0), (2315559960,39862623576493,0), (2321003160,3286408006705618,1),
  (2329786919,1107774695002334,1), (2344318200,308162439579943,0), (2364548760,2872786439038618,1), (2365916159,2472963837140309,1), (2374936200,120405027285568,0), (2375509799,1253430660676784,0),
  (2388204000,66528882617068,0), (2398507200,1246734195913693,0), (2415517319,515089509881459,1), (2418374999,544807058230409,1), (2456924400,1495801446066568,1), (2482672799,1213451896081784,0),
  (2504105399,1931070720562034,0), (2518160400,295724601705943,1), (2530300680,689576171679343,1), (2536288200,1143931658383693,1), (2548778400,1922003632909693,1), (2550638160,476471980885618,1),
  (2573953200,796474492847443,0), (2581256160,288714568591243,1), (2582276760,2948539852110493,1), (2591536680,3447397022223718,0), (2597524200,108767217977443,1), (2604571200,2752578331959943,0),
  (2608410719,2191199215526834,0), (2611874160,2409730811658118,0), (2651275919,3296612056578584,1), (2687405159,3012677159172809,1), (2696998799,1298406770846159,0), (2704748760,3022072222704868,0),
  (2721697319,2709638123542709,0), (2737006319,1219715235868334,1), (2739863999,919607976308534,1), (2790195647,2704142012272304,0), (2793200760,1398569494597993,1), (2796602760,2293887581867368,1),
  (2801547000,252858481890193,0), (2823818760,3189760929756118,1), (2825594399,986572407005159,1), (2870267400,3001430276974693,1), (2882407680,3065457039039343,1), (2885054760,1330034469577993,0),
  (2927919960,242612072593993,0), (2929899719,2730912537559334,0), (2963981160,3466312447383118,1), (3008894159,2562916057479059,0), (3010867200,1614396048885568,0), (3017914200,2114345911461193,0),
  (3019773960,174077047573993,1), (3026237760,3606761654906743,1), (3043186319,775665386259584,0), (3058495319,1264691346037709,0), (3061352999,3768094953702284,1), (3092418000,530568114523318,1),
  (3112042680,3223944284398093,0), (3123036000,837547914092068,0), (3125650799,1303404116420534,1), (3130520400,3301984917947818,0), (3147083399,3670146980444534,1), (3173278680,3508079075626843,0),
  (3191756400,2101908073587193,0), (3203896680,2495759643560593,1), (3214890000,1263750100935193,1), (3245508000,1900554708412693,0), (3249408960,3465899968065868,1), (3251388719,2281151435865584,0),
  (3255872760,961738033041118,0), (3278167200,765776512890568,1), (3280026960,2123755728090868,0), (3294253919,253228601784209,1), (3295750680,1107925386905593,0), (3329015760,2647905888191743,1),
  (3330383159,2937716975557184,1), (3339403200,2204298131799943,0), (3339976799,2872570626774284,1), (3362974200,2341152876701818,0), (3364675319,490816688520209,0), (3379984319,3123703899705209,0),
  (3413907000,455607930907693,0), (3421391400,2920044934763443,0), (3447139799,1678205034498659,0), (3468572399,2065999051070159,0), (3470137200,117334096104943,0), (3497414760,1202959110686743,1),
  (3500755200,3062912358943693,1), (3507802200,759351354294943,0), (3513245400,2851509909743443,1), (3528032760,1015201698392368,1), (3531373200,896206099196818,1), (3536379000,2343176745000193,1)
])

set_option maxRecDepth 4096 in
private def orb225 : Orbit := (5478756531373125, 2415529288026874, [
  (1069200,3973434206471749,0), (3742200,5128818236897374,0), (10643519,3687728565848837,1), (26195400,4972282336000999,1), (43160040,5219261201859724,1), (57202200,842716188544249,0),
  (78003119,713546448817712,0), (84418319,5387261204152337,0), (100456319,3374656764056087,1), (116008200,4346138732415499,1), (122161079,3572935571858162,1), (167067479,3416399670961787,0),
  (169468200,60036684062374,0), (194594400,1058884813591624,0), (196684319,2256543186224837,1), (200747279,4668686878132787,1), (211559040,1305863679450349,1), (222785640,3966973994688724,1),
  (224532000,850170279063124,1), (226527840,1201506412186099,1), (228274200,3563459227933624,0), (235175519,2905049061366962,0), (252817319,691184177261087,1), (268855319,4157336268537962,0),
  (291308519,1339690052403212,1), (302535119,5409623475708962,0), (335466479,4199079175443662,1), (336798000,67490774581249,0), (346693079,2790256067376287,0), (381121319,1026618250610462,0),
  (391184640,53576472279349,0), (392931000,2415529288026874,0)
])

set_option maxRecDepth 4096 in
private def orb226 : Orbit := (5478756531373125, 702409507251962, [
  (6661321,273427948373599,0), (8407681,2635380764121124,0), (21704760,900688315054037,1), (29114521,116892047477224,1), (30860881,2478844863224749,1), (56133000,4615807029661337,1),
  (61867681,3828035247141124,1), (62794321,2621466461819224,0), (71597401,2116576064007424,1), (77837760,4814085837463412,0), (103958521,5073862242529099,0), (111517560,587616513261287,1),
  (116435880,335668253723312,1), (118927321,4969504975264849,1), (133970760,3248726828499662,0), (167650560,4501014035670662,1), (168399000,1485089011733837,1), (173064481,1487450824214374,1),
  (175060321,1838786957337349,1), (179625600,76265903666462,1), (202078800,2737376218904837,0), (252410448,5442804977388197,1), (253646521,4030289569886599,0), (279916560,1370296017743162,1),
  (285330481,704771319732499,0), (291891600,2424304417112087,0), (296129401,551217055043674,1), (298306800,1619262641073587,1), (311525881,3261524367706624,1), (328490521,3508503233565349,1),
  (336049560,5283693540152537,0), (340967880,5031745280614562,1), (341463481,3052809833178124,1), (358502760,2466047324017787,0), (392931000,702409507251962,1)
])

set_option maxRecDepth 4096 in
private def orb227 : Orbit := (5478756531373125, 439657113225349, [
  (14042160,1541868631282999,1), (53486039,3009901303811912,0), (65461079,4063909703180837,1), (69105960,2332002226283749,1), (71101800,2683338359406724,1), (75939239,192255087677162,0),
  (79904880,2178447961594924,0), (93555000,2526802458510349,1), (95301360,4888755274257874,0), (110367479,3907373802284462,0), (114537359,1192594035310187,0), (121594079,2498550694217087,1),
  (126308160,759189126801124,0), (128009279,1693508918178587,1), (151434360,1758037256330374,0), (166500479,2342014793320712,0), (181371960,1549322721801874,1), (221885039,3792580808293787,0),
  (224532000,4353054635634724,1), (237504960,3897361235247499,0), (238574160,5455266153692374,0), (240275279,4041547431624212,1), (278018039,2227221799330037,1), (278766479,4690053306766337,1),
  (289993079,3281230198698962,0), (304436880,613088952631174,0), (318087000,961443449546599,1), (319833360,3323396265294124,0), (339069359,409914530828312,1), (352541279,910829413696712,0),
  (392931000,439657113225349,0)
])

set_option maxRecDepth 4096 in
private def orb228 : Orbit := (5478756531373125, 4517205690402424, [
  (13650120,4865560187317849,0), (14405159,1113527642755037,0), (32361120,1995735337550974,0), (48833399,4828646357362337,0), (49076280,4253330886034249,1), (69783120,1734842169390349,0),
  (70538159,5026925165164412,1), (92991359,2209278949029662,1), (125916120,4082880682835974,1), (126671159,3461566156200662,0), (138646199,4515574555569587,1), (161342280,3470651381552374,1),
  (171577559,3305030255304287,1), (182049120,952162664908474,0), (182804159,1896207147236912,1), (187722479,1644258887698937,0), (215728920,3456737079250474,0), (217232399,132569330471087,0),
  (238182120,3300201178354099,1), (238937159,330848138273162,0), (239928480,183397462728499,1), (268119720,3091486643825599,1), (280665000,5299885194884299,1), (295070159,4244245660682537,1),
  (299988479,3992297401144562,1), (329498399,2480607843916712,0), (329741280,5036010390516124,1), (380072928,2864457209495719,0), (385631399,915248834952962,1), (385874280,1905292372588624,0),
  (392931000,4517205690402424,1)
])

set_option maxRecDepth 4096 in
private def orb229 : Orbit := (5478756531373125, 3561713065490599, [
  (2815560,2002814268309874,1), (12545280,291355085176174,0), (17492879,3956871320354462,1), (61650839,1337503912021787,0), (82328400,2987748095537224,1), (112266000,2779033561008724,1),
  (114012360,5140986376756249,1), (138461400,5335786608982849,1), (140207760,2218982893357249,1), (147400679,4091044949694212,0), (173916839,3685542425467412,1), (185143439,2276719317400037,1),
  (190061759,2024771057862062,1), (227347560,437455259346124,0), (241276439,711360308436287,1), (242024879,3174191815872587,0), (253251479,1765368707805212,0), (280665000,4344392569972474,1),
  (282411360,1227588854346874,0), (315799679,4873724454176087,0), (342315839,4468221929949287,1), (392647487,3024521236214897,0), (392931000,3561713065490599,0)
])

set_option maxRecDepth 4096 in
private def orb230 : Orbit := (5478756531373125, 4721896710058037, [
  (11226600,3313073601990662,0), (11975040,297148578053837,0), (16144920,3061125342452687,0), (23739361,542570702879224,0), (32542441,37680305067424,1), (45654840,1549435785224837,0),
  (56133000,3156537701094287,1), (67359600,1747714593026912,1), (78945721,4097178001646749,1), (81618721,5252562032072374,0), (131950369,1846664494181344,1), (134009521,4887311596647499,0),
  (145945800,2843465899301537,0), (157920840,3897474298670462,1), (179625600,4095753106472537,0), (180374040,1079828082535712,1), (190142521,1756593578719999,0), (191211721,3314498497164874,0),
  (192138361,2107929711842974,1), (193884721,4469882527590499,0), (198015840,4344719729802962,1), (200941441,1603039314031174,1), (233302561,4560325492552849,1), (236507040,4993225604945087,1),
  (240676920,2278445837970812,0), (244529161,1742679276418099,1), (247733640,3584402496877712,0), (289435561,1429607474625349,0), (300662161,4090717789863724,0), (303866640,2019043487913962,1),
  (310281840,1214001711875462,1), (328603921,3530667122212249,1), (336798000,808499187648662,1), (356795161,959999771936224,1), (358541521,3321952587683749,0), (370477800,2060786394819662,1),
  (382990561,3516752819910349,1), (384736921,399949104284749,1), (392931000,4721896710058037,0)
])

set_option maxRecDepth 4096 in
private def orb231 : Orbit := (5478756531373125, 4954865028440837, [
  (10478160,1083210412937162,1), (12104521,4149496092571849,0), (13850881,1032692376946249,1), (44906400,4798329127544462,1), (57010921,3836424290779099,0), (94432921,3575531122618474,0),
  (134719200,4485257325751712,0), (145197360,613602710248037,0), (156423960,4683536133553787,1), (174814200,4932502756884212,0), (180503521,236098570162474,1), (183319081,4155956304354874,0),
  (185992081,5311340334780499,1), (201330360,4527000232657412,0), (217475280,2866228865052062,0), (236636521,2584137083608099,0), (240378721,5297426032478599,0), (287080200,1801784738956712,1),
  (295585081,3373276799872999,0), (305314801,1661817616739299,0), (320711281,4372124929402249,1), (324822960,5466215638035662,0), (369729360,5309679737139287,1), (392931000,4954865028440837,0)
])

set_option maxRecDepth 4096 in
private def orb232 : Orbit := (5478756531373125, 1548817066248962, [
  (19546801,5135924666277424,0), (66876721,2510097046161724,1), (78586200,2644568372523587,0), (105209280,2590898920787687,1), (122083081,585947813556124,1), (145197360,2686311279429287,1),
  (147209281,1584795943085374,1), (156423960,1277488171361912,1), (161342280,1025539911823937,0), (164173921,1831774808944099,1), (168399000,2331496570730837,0), (175400521,4492885124182474,0),
  (178216081,2933986327001749,1), (178877160,3938598486600287,0), (201330360,1120952270465537,1), (212556960,5190885693771287,1), (220306921,4179813322389724,0), (231533521,1362167106254974,1),
  (237022081,958652339499874,1), (257728921,3918920154229099,0), (287080200,3874493308137962,0), (291408721,944738037197974,0), (313861921,788202136301599,1), (315608281,3150154952049124,1),
  (324822960,2060167675843787,1), (343213200,2309134299174212,1), (347276160,4721277991082162,1), (356344801,2787886152831799,0), (380955960,494808666880037,0), (392931000,1548817066248962,0)
])

set_option maxRecDepth 4096 in
private def orb233 : Orbit := (5478756531373125, 1038783321530974, [
  (9668279,4980232506451712,1), (29937600,830068787002474,1), (49763279,5427477937584212,1), (87506039,3613152305290037,0), (92424359,3361204045752062,0), (130977000,2865035498655349,0),
  (143949960,2409342098268124,0), (144387479,4510624803762587,0), (145945800,2760678231391099,0), (147692160,5122631047138624,1), (148557359,1795845036788312,1), (188545439,1891257395429912,1),
  (199772039,482434287362537,1), (202078800,5108716744836724,1), (210881880,4603826347024924,0), (224532000,4952180843940349,0), (234200279,4197553001969837,1), (255905039,4395831809771912,1),
  (257285160,3184567512231124,1), (259958160,4339951542656749,1), (267014880,1473108329097424,1), (267880079,5449840209140837,1), (278358239,1578185593637162,1), (280665000,1821462826012849,0),
  (282411360,4183415641760374,1), (290333279,2632193993006087,0), (316091160,1209233524729249,1), (330428279,3079439424138587,0), (334491239,12826584673412,0), (369551160,2401888007749249,1),
  (392931000,1038783321530974,1)
])

set_option maxRecDepth 4096 in
private def orb234 : Orbit := (5478756531373125, 1599840757792787, [
  (22453200,4260951073031162,0), (34428240,5314959472400087,0), (56133000,34481748829037,0), (67965361,3258540767311849,0), (70780921,1699641970131124,0), (108203040,1535735579330462,1),
  (125844721,2489775565131874,1), (157920840,775418346405212,1), (168399000,2382520262274662,0), (183973561,5189150211700474,1), (202827240,618882445508837,1), (220469040,3883774092776087,1),
  (236364361,4823899776275599,1), (239179921,3265000979094874,1), (246985200,3478271568549287,0), (264306121,4263849108624124,1), (296239561,4406470707218599,1), (332735040,753056074848587,1),
  (350376721,924416556168124,0), (351445921,2482321474612999,1), (352372561,1275752689291099,0), (392931000,1599840757792787,0)
])

set_option maxRecDepth 4096 in
private def orb235 : Orbit := (5478756531373125, 4331399471479099, [
  (11226600,1513753255344349,1), (14042160,5433610989536749,0), (18513479,3044260830938837,0), (29740079,1635437722871462,0), (52193279,4296548038109837,0), (72848160,3458277002034874,0),
  (92288279,4743793469242337,0), (95301360,3301741101138499,1), (127234800,3444362699732974,0), (134949359,2677519577410187,1), (151434360,171023083210999,0), (164459279,1165830020182337,1),
  (174937439,2772931936051787,0), (182441160,1520213467127374,1), (186164039,1364108827984412,1), (192170880,5287510815366799,1), (220592279,5079227542591712,0), (237504960,2310347062128124,1),
  (260687279,47716442351087,0), (297380160,1892917993071124,1), (299178479,696222317493212,1), (316820279,3961113964760462,0), (320883239,894501125295287,1), (349770960,1527667557646249,1),
  (350840160,3085572476091124,0), (353513160,4240956506516749,0), (366538079,3200796731835212,0), (392931000,4331399471479099,1)
])

set_option maxRecDepth 4096 in
private def orb236 : Orbit := (9861761756471625, 4277314465934584, [
  (19527480,7335312380230909,0), (20586841,7656748050922118,0), (22589280,9677782422893659,0), (30618000,3690768876805084,1), (33679800,4746922168623709,1), (36741600,4945530959879584,1),
  (46305961,3361229689012343,0), (50145480,7606311291664159,1), (52429561,9300931857412343,1), (78625080,3702695421635284,1), (81686880,4758848713453909,0), (84641760,4298515902841234,0),
  (84748680,4957457504709784,1), (84884641,4850238776353118,0), (86887080,8274527785609159,0), (93457681,2703778905247568,1), (101039400,5686137574001959,0), (110603761,3556126166412968,1),
  (115259760,4569514814274484,1), (116727361,1777927829748218,0), (131657400,5099591984872459,0), (145061280,1328788562436409,0), (145984680,4641910827013534,0), (149046480,5698064118832159,1),
  (149182441,6331452004597868,0), (151184880,9015134399731534,0), (155063160,7580201350882234,1), (157755481,2898675382648193,1), (159213600,455487351954709,0), (173540880,9859567950567409,0),
  (174901561,9753834147752843,1), (181025161,7118091310525343,0), (182726280,6167671821521284,0), (192893400,925095054643834,1), (195955200,9270376601245834,0), (210282480,8812695443386909,0),
  (213480241,6097576231717118,0), (223511400,1624866216358459,0), (239977080,4484255339398909,1), (240900480,937021599474034,0), (245322961,7312987787925968,0), (247024080,6050733935080909,1),
  (249978960,6447945625030984,0), (257191200,2094473919047584,1), (260253000,1864310460022084,1), (277642080,9751910848765159,0), (277778041,4577383707992243,1), (286351081,5003557338574943,1),
  (303497161,3712043348333468,1), (304274880,2223456201551659,0), (305091360,1447458862009234,0), (314276760,6331007738590609,1), (318427200,3922788492758209,1), (321489000,9695436537671959,0),
  (324550800,3033689324425834,1), (332754480,3465107334899284,1), (338878080,2576008166566909,1), (341832960,1686903105672859,1), (341939880,2345844707541409,0), (342075841,9488774938487993,0),
  (350648881,3054592564568693,1), (369496080,9707363082502159,1), (371634480,3162671606929909,0), (372450960,2386674267387484,0), (373918561,9417869743852718,1), (375512760,2156510808361984,1),
  (378574560,640030598492359,1), (388848600,772890186578584,0), (405314280,3632279309619034,0), (406373641,1965770910823868,1), (414946681,248083289999693,0), (432092761,2386747302009218,1),
  (433686960,4214988841098109,1), (433793880,4873930442966659,1), (438216361,7468904969846468,0), (453146400,5801219303514709,0), (461350080,4517548312862659,0), (466550280,5889366133611034,0),
  (470535480,1254424434097909,1), (470671441,7305934391600993,1), (476552160,3565333916429359,1), (479244481,1729296518244443,0), (495029880,4987156015551784,1), (496390561,2152871529128468,0),
  (497984760,2382961953532234,1), (502514161,4662395695277468,0), (504215280,1724032136787034,1), (511320600,4000747083718459,0), (530848080,8773833999140284,1), (533909880,6828581538989284,1),
  (534969241,7500830869001618,0), (540849960,4734712780833109,1), (543542281,1495420745363693,1), (559327680,4012673628548659,1), (560688361,632679005403593,1), (562282560,5267429819061484,1),
  (566811961,6143608923522218,0), (567589680,7298189241678409,1), (571467960,2004305940296734,1), (599267041,3836777093869868,0), (601269480,7767796944367534,0), (605147760,2473913642985859,0),
  (607840081,9836989978110443,1), (612360000,5409570191785834,0), (623625480,2609418991264159,0), (626687280,4951889033926909,1), (631109761,5909733150641468,1), (646039800,5879177894474959,1),
  (660260160,4762555134747484,1), (662505480,8738567017515409,0), (663321960,6676252927128859,0), (663564841,9605712824928368,0), (672137881,4886619452134568,1), (689283961,7882827964706843,0),
  (690061680,6667095886285909,0), (693123480,6865704677541784,1), (695407561,4389540626916593,0), (707275800,4277314465934584,0)
])

set_option maxRecDepth 4096 in
private def orb237 : Orbit := (9861761756471625, 273886850717554, [
  (2109121,3237832376463833,0), (30618000,7405241766652804,0), (66406921,1288867602457583,1), (101039400,1682709958784929,1), (125533800,270174536862304,0), (130704721,8344120084360208,1),
  (181036369,3681090846972323,0), (192893400,1209389942240554,0), (195002521,9825333312604958,0), (220449600,1710552312699304,1), (223511400,3624250105080679,1), (229635000,4450239937873804,1),
  (257191200,4093857807769804,1), (259300321,9591457539724208,1), (284747400,307297675414804,0), (318427200,776905378103929,1), (321489000,3119375420766679,1), (323598121,8071265015999333,1),
  (373929769,2004981141326948,1), (424261417,6197869183700888,1), (452193721,5459652218830958,0), (502525369,1459271004605198,0), (516491521,938053943136458,1), (566823169,8904316441309073,0),
  (575618400,8027054337407179,0), (578680200,6510574127537554,1), (629011848,8942610071301799,1), (645087121,7330658401876958,1), (676657800,9435877445474554,0), (707275800,273886850717554,0)
])

set_option maxRecDepth 4096 in
private def orb238 : Orbit := (9861761756471625, 8524513788966323, [
  (12859560,3160962730901123,0), (15859919,2074622664439399,0), (17146080,1658960545066973,0), (20418599,2494196625946099,1), (29944199,3159732004328974,1), (30012239,2916410455083199,0),
  (33074039,9546603000559699,1), (41851199,6885863916706849,1), (43416119,7292279787993274,1), (55724760,1432880631282248,0), (60562199,3859503166043599,1), (63692039,3386018157772324,0),
  (64297800,1001509761302198,1), (77157360,1640770207176248,0), (80157719,6245407280812774,0), (81443880,6999124025844098,0), (106148999,4625064778859599,0), (107713919,8461658652397024,0),
  (112272599,7594915863059599,1), (120022560,8488133113184873,0), (121798199,5687817739754224,1), (141393719,8931266355086149,0), (145741680,7194020503244723,1), (164731439,4794841265839699,1),
  (175073519,9400874057775274,0), (176570399,8764294727463349,0), (184320360,107584584957998,1), (186095999,3855790852188349,1), (192893400,6536569719479948,0), (195281399,5737933976800099,1),
  (205752960,8890919166479498,1), (208753319,8720003992774,0), (210039480,3529966728112973,0), (219775799,4325398554877474,1), (239371319,7140074919928024,0), (248618160,9735470568548873,0),
  (250393799,6740258717717599,1), (253455599,4795006257566599,0), (256585439,4750293499576699,1), (257191200,2872515944348198,1), (270050760,4369320890784998,1), (274337280,9298902459171473,0),
  (281011799,5296168628025349,0), (287135399,5264613960255724,1), (287203439,9309014913823699,0), (299042399,844073117287474,1), (302104199,8760582413608099,0), (317821439,7007380323568699,1),
  (323876999,8505463955888974,0), (332722199,1313680819976599,0), (334348560,4564217368185623,0), (338635080,7349937685165223,0), (354563039,386468562730324,0), (363340199,9731352486755974,1),
  (364905119,2419867852977649,1), (378989399,4362521693429974,1), (385786800,6692486901400448,1), (388174799,6673437068323099,0), (397019999,339198432973474,0), (398646360,900163593053873,1),
  (401646719,944223095515774,1), (421922639,1325683968108574,0), (441511560,5603665247655623,0), (446348999,5301737098808224,0), (449478839,969301838004574,0), (450084600,3885977626831448,0),
  (452472599,9557904933852349,0), (462944160,6669099324112373,1), (465944519,3828690961045024,0), (467230680,6024641638840973,1), (480028799,5771344801497349,1), (480096839,9386973504783949,1),
  (483158639,1438909540693699,0), (493500719,42130828690024,0), (496562519,2384600871352774,0), (505809360,1082066971961123,0), (513776639,9856581207473074,1), (514382400,5367190855076198,1),
  (516770399,8583422546849224,1), (527180519,511738531379149,0), (527241960,4720134550106123,0), (531528480,5790765865960223,0), (534800999,4131327036111349,0), (541332839,7785110076243574,1),
  (544394639,7983718867499449,0), (547456439,464427153690574,1), (562357199,344766903756349,0), (578680200,5133315082195448,1), (591478319,1252345145501524,1), (595826280,4270573342235348,0),
  (599098799,3156844649108224,0), (602500799,1281301193572474,1), (622096319,665799556372024,0), (626654999,1085373517878724,1), (631281719,4263031682109274,1), (634404960,7474671430701623,0),
  (639242399,234428686391974,1), (639310439,8137779892492324,1), (642978000,3613122558470573,0), (655776119,1135407259061149,1), (655837560,3394838503781873,1), (660124080,9181964572731098,0),
  (666798599,2450680057976224,0), (676052039,9663540887000074,1), (684829199,5716485052303099,1), (687890999,4200004842433474,1), (698702760,3381845405288498,0), (707275800,8524513788966323,0)
])

set_option maxRecDepth 4096 in
private def orb239 : Orbit := (16436269594119375, 9826217635440301, [
  (226800,7890520946138926,1), (2979601,73589156052602,1), (6463800,4324980981277051,1), (6721801,15518464711161602,1), (9791161,10735207889017802,1), (9897001,10151352581657477,0),
  (14780761,3934592638964177,0), (20412000,8551656545137801,1), (26485801,3170356197795977,0), (27133801,2250036273522227,0), (30309001,11175332486730602,0), (33289920,11020120032077251,0),
  (41050800,1053676262720176,1), (44581320,5866269530527501,0), (46897801,621234017190977,0), (49934761,15107282412209177,1), (53701920,14747901861724126,0), (58804920,9426918669199126,1),
  (66467520,8803259762453251,1), (67714920,11377405688304751,0), (69318601,3937489160391977,0), (74113920,16331822439964126,0), (83266801,3815395282485977,1), (86336161,16183028471597177,1),
  (88126920,812779175239126,0), (90508320,854645825940001,1), (103030801,2186593026154727,0), (106854001,11620810149360602,1), (110142601,983106050588852,0), (110920320,1009325569908751,1),
  (113884801,16427981605697852,0), (116023320,2834546548740001,0), (123442801,9642156685448477,1), (128950920,10412204085939751,0), (132806520,13236381224597626,0), (137472001,5653265627046227,1),
  (140452920,6472535559396001,0), (147987000,12734196822052801,0), (151744320,604064640710626,1), (154060801,7962334665947852,0), (157664761,1812386551712927,0), (164543400,9350079010228051,0),
  (165967920,16313260870687876,0), (167870761,6254788798495427,1), (169911961,4999407996445052,0), (180117961,12300291911770052,1), (181276920,14642719635825376,1), (187715761,7190773115888552,0),
  (188282761,12281111623517927,1), (190323961,306424564433177,0), (190429801,437189674208477,0), (200635801,4879591920990977,0), (210193801,9527693674911602,0), (210470400,765353219962426,1),
  (210841801,14324337087722852,1), (214326000,9306493695705301,0), (215886481,3493643737345952,1), (218333761,3367089844981052,0), (223186320,2574684578872501,0), (224223001,4824182199373727,0),
  (225892800,8488959688915801,0), (227203920,11774957182644751,0), (230605801,10551673579984727,0), (236113920,13725444201750376,0), (240067800,12209179397746426,0), (240811801,2130908318325977,0),
  (243598320,12734050162740001,0), (244635001,5133541687311227,1), (246504481,6816164637794702,0), (251294400,2503953542171176,1), (253026601,7436344968965102,0), (254054761,3908468948871677,0),
  (256525920,3160817688684751,0), (258907320,3202684339385626,0), (265827960,12494829836420026,0), (284422320,5182585062185626,0), (288439920,10809755580279751,0), (294878761,3812567507611052,0),
  (301303800,14817079881059551,1), (304834320,11768848560375001,0), (306651960,5657985153001276,1), (308851920,8820574072841626,0), (310974001,2565857937429977,1), (317633400,1220111667230551,0),
  (321180001,10581362269890602,1), (321489000,16192835897194051,1), (321715800,4967073785129551,0), (322864920,447734979472876,1), (328104961,1679980690875677,0), (330349320,15892610534581876,1),
  (331386001,1445976591096227,0), (333055800,6799856884777051,1), (334366920,2225029790014126,1), (336269761,10950865825386677,0), (338045400,660170994063676,0), (341901000,1340486881314676,0),
  (343461481,11144103874040327,0), (350761320,3184122770109376,0), (351692161,7341534306343427,1), (363688920,5759437387359751,0), (363873481,7165740859164077,1), (368386801,2635164283664102,1),
  (372990960,15093449535095026,1), (378869400,3113391733408051,1), (381629761,15846651588379802,1), (382951800,11148076354120801,1), (384100920,5914117131328501,1), (387956520,5165192184308251,1),
  (392402761,12516224834350427,0), (400705920,12375114589243501,1), (402608761,5524700406962927,0), (404649961,2125458353505677,0), (414313801,3331223131523477,1), (428237161,5643150717566552,0),
  (428780520,9762274175059501,1), (435373801,4149503529458477,0), (438443161,6512450878670927,0), (441529920,2679788237282251,0), (444931801,4509882780565352,1), (448755001,11085618235228727,1),
  (449064000,16087653671295301,1), (449290800,14151956981993926,0), (454295520,3166729892232001,0), (454393800,4543251286655176,1), (457924320,3638881217377501,1), (458855161,6821810366608427,0),
  (458961001,6237955059248102,0), (460830481,8635198426867202,0), (461941920,2119847564115376,1), (467352601,9255378758037602,1), (475939800,13599578429643301,1), (480153960,13404346730956276,1),
  (481194961,1141695181864427,1), (489359761,407894476476677,0), (489888000,2104604816520301,0), (491263920,2795773492918501,1), (495119520,4905330214440751,0), (500565960,12129785640653776,0),
  (501606961,8597258841158177,1), (507868920,15688354705054126,1), (511812961,10895799836533802,1), (511918801,13170426197715977,0), (522124801,15468967193091602,0), (523177920,6156988881699751,1),
  (525194161,4254126616727177,0), (525300001,12960336732129977,0), (528588601,893391799086977,1), (531959400,6417351064580551,1), (532330801,16338267354195977,0), (537190920,7074215211094126,1),
  (537375481,7651435255225952,1), (538794601,12481998217225727,0), (547381800,6280132945042051,1), (550595761,12769899614459177,1), (557787481,15106998914519702,1), (561458520,3621488339500126,0),
  (561556800,15717315990957676,1), (562300801,11291042756155352,1), (562690800,13185036715807051,1), (562948801,12514584083288477,0), (566904960,2985119177221276,1), (567993481,969270315775952,0),
  (574515601,1589450646946352,0), (575543761,11639362552429802,0), (576330001,5158290446346227,0), (576639000,10265508108311551,0), (581870520,3061547666333251,0), (583102800,13339716459775801,0),
  (586316761,15455139969756677,1), (588357961,8482795830621302,0), (592918801,8896600319519102,0), (593195400,9025251547893676,1), (594619920,2410645482776626,0), (598611481,2147929964817827,1),
  (602282520,1786986576030751,0), (608617800,5314931342677051,0), (608769961,9506775735694427,1), (616934761,2341391276086052,0), (618975961,1086010474035677,0), (622694520,5514768405677626,1),
  (627140761,11786136442817927,1), (632357161,15168329351162177,1), (638845801,9592659167378477,1), (642563161,9606045758045927,0), (643204800,15621414549697051,1), (648552960,15752385244401901,1),
  (649441800,12055874584835176,1), (649699801,966194398581602,1), (652769161,11904586753421552,0), (652875001,14179213114603727,0), (655855920,7877027634632251,0), (657758761,5103971503367927,1),
  (659257801,5614296152502227,0), (668621520,9078589706717626,1), (668719800,1879666095513301,1), (669853800,11495933911668301,0), (682706761,3973434441338552,0), (690265800,10221372821365801,1),
  (700358400,8765389578026176,0), (705726961,7403131217719427,0), (709317000,4124722272752176,1), (712296601,12967692613287602,1), (715780800,8628171458487676,0), (717091920,10484928117945376,1),
  (719108161,14339245923489677,1), (722194920,6593185759691626,1), (729955800,1629084910283926,1), (733486320,11444021098040626,1), (734303761,2690967497455427,1), (735303960,5333157690666901,0),
  (739520161,14648605411427177,1), (749726161,10515562652582177,1), (750269520,5409586179778876,1), (751516920,7983732105630376,0), (755715960,11919421188856276,0), (759001320,6992338066620001,1),
  (759932161,2094797390923427,0), (761907481,13912871291080952,0), (771928920,6709171015327876,0), (775784520,8818727736850126,0), (775882800,190563291374551,1), (779413320,5717776976317501,0),
  (780450001,13968848662806227,0), (791191800,9239328313546426,0), (796196520,2541823726598251,0), (797038801,11990195198894102,0), (809253601,8720186843905727,0), (810281761,5906931240947927,0),
  (817855920,10987612733503501,1), (819459601,3872523667925102,1), (822054960,4918615976830651,0), (829357920,12050287126909126,1), (831260761,4160425065158552,0), (831789000,1479698650886551,0),
  (836477161,15403442561994677,0), (837020520,11426628220163251,0), (841466761,8602827311941052,0), (846683161,8411918134607177,1), (850077601,12912007905458852,1), (853448400,9925487657791801,1),
  (856889161,4993495792897802,0), (857304000,14178905630720926,0), (857530800,4382384352927676,1), (858679920,4150768050084751,1), (860283601,3776622226664477,1), (861061320,4907255117921251,0),
  (861311761,9538811629334177,0), (869070481,4817702345718452,1), (874231801,7227630434436602,0), (877716000,6472760786197801,1), (882947520,5700384098440126,1), (884437801,236106007049102,0),
  (889482481,5841682250791577,0), (894272400,3088642974373051,0), (897032761,7936329481817927,1), (897819001,7172220712819352,0), (898128000,5912820113030926,0), (898354800,3977123423729551,1),
  (899375400,8486966038882426,0), (899503920,10891711292242876,0), (907238761,10234870477193552,0), (908805960,3789453845858776,1), (909846961,16213689434179427,0), (914407801,4478946831771602,0),
  (916416601,5341981235628227,1), (918766800,6990284836240801,1), (940464961,10246144911865052,0), (944183520,11166766250295751,1), (950128801,2161844267119727,1), (950776801,14819312268422852,1),
  (954732960,6638654729763151,1), (957240601,10248422714316977,1), (960334801,14465071102394102,1), (960611400,12524107356466801,0), (960982801,9257028675306602,1), (964158001,3889916545802477,0),
  (969698520,3141981133197001,1), (970540801,6044305840735352,1), (974258161,340729094317802,0), (976233481,10729562160204077,0), (979247761,9976383438383552,0), (981023400,12678787100435551,0),
  (984570001,4913896450875602,1), (990110520,1152799625758876,0), (994776001,12929400783336227,1), (996645481,319615391107202,0), (997756920,14398325640354751,0), (1001435400,6401883090183676,0),
  (1004195761,8845846376354177,0), (1005291000,2079856057485301,1), (1005517800,6575743122404551,0), (1009048320,13532197641618751,0), (1011364801,7377645233745977,0), (1011754800,3010203157542676,0),
  (1014968761,10517762542274177,1), (1017009961,8547761323088177,0), (1021570801,1815361640629727,0), (1025174761,15674785206192302,0), (1025929800,6730422866373301,0), (1027215961,9417061484192552,0),
  (1032181920,11897129628039751,1), (1037269800,4990103880342676,1), (1043683920,8672081518631626,1), (1043991601,10133959703780102,0), (1045019761,5176842849415427,1), (1051444800,15141907343393926,0),
  (1071630000,11515320439579051,1), (1075637761,14930947504084802,1), (1076861520,6455221249007626,1), (1088186400,9560443462025551,0), (1095799320,11688415093511251,0), (1098115801,6548561806073477,1),
  (1098763801,13489066470291602,0), (1101939001,10265815592194352,0), (1108598400,13288225291672426,1), (1110330601,420071782542602,1), (1118917800,1321100353403926,0), (1120536601,12723298617816977,1),
  (1123131960,8986693243208776,0), (1124172961,15174241554709427,1), (1129010400,14872145869912426,1), (1132337761,9438097929372302,0), (1132866000,11264739254349676,1), (1134241920,9812046679341001,1),
  (1134378961,6038855875915052,0), (1134426481,10983236940312827,1), (1137969000,1656033559010926,0), (1139344920,8064165572494126,1), (1144432800,4730241910475176,0), (1152182761,12517943498172302,0),
  (1163955960,8581432314010651,0), (1169058960,15408996212791276,0), (1171566601,5635872749168852,1), (1178793000,9826217635440301,1)
])

set_option maxRecDepth 4096 in
private def orb240 : Orbit := (49308808782358125, 1, [
  (10961039,36410916199295138,0), (40581119,47602607519754788,0), (90912767,43750020256506428,0), (93555119,19980193469899163,1), (102497519,38553636257924288,0), (127309439,47206324890362138,1),
  (158607839,29674716469285388,0), (163733519,29792575559534288,1), (185409119,15414047427941663,1), (187722479,46164298033065713,1), (188545439,36301402940565263,1), (193671119,36419262030814163,1),
  (218340479,37496045181056963,1), (221885039,755172817912013,1), (272216687,36579177320599778,1), (322548335,9834881808664868,0), (327369719,31297506348520913,0), (329048039,39019847880901388,0),
  (353808119,34198355535506663,1), (357624839,22639881713586638,1), (392688119,3658092258232913,1), (393368519,37671961717302413,1), (418860839,9591098512382888,0), (419223719,37450666563597788,1),
  (423306119,44298648188582288,0), (423986519,11852818854038663,0), (424304039,33014149021741388,1), (448798439,16217784983662763,1), (454922039,7195006158477638,0), (478593479,17412427224154463,0),
  (506898119,25158871297972913,1), (516158039,43455031739632013,1), (537516119,3627450937522913,0), (541695719,45654880183700288,1), (592027367,3407686872528803,0), (642359015,15530079987109643,0),
  (644679119,14021929732222913,0), (648858719,23891440207297163,0), (675297119,43943179405537913,0), (679113839,36672428086431638,0), (679476719,8791603601067788,1), (729808367,3379844518614428,0),
  (740349839,10760477376786638,1), (742391039,35623080703347638,0), (745475519,25885365226883663,1), (745793039,42758972891772638,0), (769464479,33681642694787588,1), (770287439,17387163848066513,0),
  (771330719,4225457559110288,0), (776093519,15073251123468038,1), (800905439,23725939755905888,1), (834245039,46063963421238263,1), (837329519,6312190425078038,1), (862141439,12821017806109013,1),
  (863184719,14666340277000913,0), (868265039,1654377729517013,1), (918596687,43780035001491653,0), (968928335,41657661134502368,1), (975428039,29199746535472013,1), (999099479,43704890103962588,1),
  (1000965719,7817121214064663,0), (1051297367,32614316128708178,1), (1058022119,34207636320144788,1), (1063880039,45367904573378888,1), (1066284119,29486515906134788,1), (1067282039,18202016739293888,1),
  (1088640119,44834134730797913,0), (1090953479,6980825290901963,0), (1092456839,35419522160284763,1), (1092819719,13970281429141538,0), (1096902119,20818263054126038,1), (1097900039,9533763887285138,0),
  (1121571479,17607323701555088,1), (1127520119,44307928973220413,0), (1128200519,48307740912593663,0), (1153012439,41953400785183388,1), (1154055719,30935555747634038,0), (1158138119,5625618601515413,0),
  (1183630439,22565841676140263,0), (1186352039,4263309411123263,1), (1236683687,29952697088978528,1), (1287015335,11394053627869868,0), (1293515039,31808678217078263,0), (1318275119,39850353380124788,1),
  (1357835519,43323959561920538,0), (1381824479,42544792024196963,0), (1383327839,2379928848559763,1), (1388453519,23936400452877413,1), (1410129119,37428068589574163,1), (1440747119,22328231983344788,0),
  (1446605039,35632361487985763,0), (1474501439,245554621449638,1), (1475181839,40691007834739763,0), (1480307519,25801838165140538,1), (1507841039,22583578286782013,0), (1558172687,22741527425155403,0),
  (1608504335,30493908413131118,0), (1609146119,41112540090909788,0), (1618406039,16531475504431388,1), (1643943719,23019046451313413,0), (1648026119,17003860567856663,0), (1698357767,24845061948645803,1),
  (1706858039,41275078547965763,0), (1734754439,31614606698312138,1), (1735434839,35614418637685388,0), (1740878039,44030440387195763,0), (1765372439,42241105108965263,1), (1792854119,46987276766842913,1),
  (1798712039,38852793757415138,0), (1849043687,16012958562514778,1), (1899375335,23375546595689243,1), (1930635119,40138057703906663,1), (1934814719,9274204402250288,0), (1985146367,26470436698269428,1),
  (2026305839,39020466599877263,1), (2028347039,48876041166590138,1), (2053107119,24759797558533538,1), (2056923839,28208352496461638,1), (2061369119,26470260898744163,0), (2086861439,34835038967741513,1),
  (2117479439,19735202361512138,1), (2123603039,23575591044768263,1), (2148097439,26073978269351513,0), (2150819039,22778474764182638,0), (2154221039,12763476941352638,1), (2204552687,6359911340571653,1),
  (2254884335,30158768967865493,0), (2305215983,32835576979760783,0), (2352920519,27444537046088663,1), (2376909479,43816259519620088,1), (2378412839,1507535092576013,0), (2378775719,35798686898011538,0),
  (2383856039,22786724350527638,0), (2409393719,35705879051630288,0), (2413476119,31834554419580413,1), (2414474039,20550055252739513,0), (2445092039,11881802400730763,0), (2466450119,23506891632386663,0),
  (2469586439,44394247145010263,1), (2470266839,37674752827349138,1), (2470629719,44095708364495288,1), (2472308039,15372408622958888,0), (2522639687,41841382210416653,1), (2572971335,49203970243591118,0),
  (2582873039,39334363360304513,0), (2604231119,16657672569450413,1), (2612493119,41950609675136663,1), (2662824767,16074720465617678,1), (2665467119,42198391893570413,1), (2673729119,26757965222526038,0),
  (2696085119,22810832784527288,0), (2705027519,45671998075366163,0), (2730519839,4727967362005388,0), (2730882719,43306841670254663,0), (2732561039,23158986934345763,1), (2735645519,26284438966323038,1),
  (2757321119,39776107103019788,0), (2761137839,38936939538134138,1), (2790252479,12549296073776963,0), (2791075439,45563626009414013,1), (2796881519,43249713284815538,0), (2847213167,34654645071485303,1),
  (2897544815,6953191303871768,1), (2899281719,12782340995461538,0), (2928033479,42145718284757588,0), (2928856439,30138961940850263,1), (2979188087,23735396340069278,0), (2986956119,490545729836663,1),
  (2995218119,19351899081302288,0), (2995898519,46934184786151163,0), (3019887479,22572543482951963,0), (3020710439,19141232144672138,0), (3052008839,27335958740477888,1), (3081123479,11667621533155088,0),
  (3088070039,46378478900641388,0), (3138401687,21654644424201653,1), (3188733335,3355862932960493,1), (3222449039,13098616386618263,1), (3225851039,18090647323636388,0), (3247209119,31859597806699163,0),
  (3251388719,31009802024739038,1), (3255471119,27138477392689163,1), (3305802767,16659409897819553,0), (3312261839,32978675800457888,1), (3317387519,45959702399148038,0), (3341376479,40892812358610713,0),
  (3347325119,3277580088069788,0), (3373497839,41368505113322888,1), (3377943119,28911107258571038,1), (3378623519,22191612940909913,0), (3402612479,21412445403186338,0), (3408561119,28818299412189788,1),
  (3409241519,2804053831866788,0), (3435096719,17589787438010288,0), (3439859519,30581442253774913,1), (3440177039,47455049918663888,1), (3490508687,1097706450754778,0), (3536379000,1,0)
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

private def orbList_4 : List Orbit := [orb80, orb81, orb82, orb83, orb84, orb85, orb86, orb87, orb88, orb89, orb90, orb91, orb92, orb93, orb94]
private def orbList_4_ok : PLift (∀ o ∈ orbList_4, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_5 : List Orbit := [orb95, orb96, orb97, orb98, orb99, orb100, orb101, orb102, orb103, orb104, orb105, orb106, orb107, orb108, orb109, orb110, orb111, orb112, orb113, orb114]
private def orbList_5_ok : PLift (∀ o ∈ orbList_5, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_6 : List Orbit := [orb115, orb116, orb117, orb118, orb119, orb120, orb121, orb122, orb123, orb124, orb125, orb126, orb127, orb128, orb129, orb130, orb131, orb132]
private def orbList_6_ok : PLift (∀ o ∈ orbList_6, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_7 : List Orbit := [orb133, orb134, orb135, orb136, orb137, orb138, orb139, orb140, orb141, orb142, orb143, orb144, orb145, orb146, orb147]
private def orbList_7_ok : PLift (∀ o ∈ orbList_7, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_8 : List Orbit := [orb148]
private def orbList_8_ok : PLift (∀ o ∈ orbList_8, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_9 : List Orbit := [orb149]
private def orbList_9_ok : PLift (∀ o ∈ orbList_9, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_10 : List Orbit := [orb150]
private def orbList_10_ok : PLift (∀ o ∈ orbList_10, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_11 : List Orbit := [orb151]
private def orbList_11_ok : PLift (∀ o ∈ orbList_11, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_12 : List Orbit := [orb152]
private def orbList_12_ok : PLift (∀ o ∈ orbList_12, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_13 : List Orbit := [orb153]
private def orbList_13_ok : PLift (∀ o ∈ orbList_13, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_14 : List Orbit := [orb154]
private def orbList_14_ok : PLift (∀ o ∈ orbList_14, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_15 : List Orbit := [orb155]
private def orbList_15_ok : PLift (∀ o ∈ orbList_15, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_16 : List Orbit := [orb156]
private def orbList_16_ok : PLift (∀ o ∈ orbList_16, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_17 : List Orbit := [orb157]
private def orbList_17_ok : PLift (∀ o ∈ orbList_17, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_18 : List Orbit := [orb158]
private def orbList_18_ok : PLift (∀ o ∈ orbList_18, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_19 : List Orbit := [orb159]
private def orbList_19_ok : PLift (∀ o ∈ orbList_19, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_20 : List Orbit := [orb160, orb161, orb162, orb163, orb164]
private def orbList_20_ok : PLift (∀ o ∈ orbList_20, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_21 : List Orbit := [orb165, orb166, orb167, orb168, orb169]
private def orbList_21_ok : PLift (∀ o ∈ orbList_21, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_22 : List Orbit := [orb170, orb171, orb172, orb173, orb174]
private def orbList_22_ok : PLift (∀ o ∈ orbList_22, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_23 : List Orbit := [orb175, orb176, orb177, orb178, orb179]
private def orbList_23_ok : PLift (∀ o ∈ orbList_23, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_24 : List Orbit := [orb180, orb181, orb182, orb183, orb184]
private def orbList_24_ok : PLift (∀ o ∈ orbList_24, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_25 : List Orbit := [orb185, orb186, orb187, orb188, orb189]
private def orbList_25_ok : PLift (∀ o ∈ orbList_25, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_26 : List Orbit := [orb190, orb191, orb192, orb193, orb194]
private def orbList_26_ok : PLift (∀ o ∈ orbList_26, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_27 : List Orbit := [orb195, orb196, orb197, orb198, orb199, orb200, orb201, orb202]
private def orbList_27_ok : PLift (∀ o ∈ orbList_27, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_28 : List Orbit := [orb203, orb204, orb205, orb206, orb207, orb208]
private def orbList_28_ok : PLift (∀ o ∈ orbList_28, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_29 : List Orbit := [orb209]
private def orbList_29_ok : PLift (∀ o ∈ orbList_29, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_30 : List Orbit := [orb210]
private def orbList_30_ok : PLift (∀ o ∈ orbList_30, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_31 : List Orbit := [orb211]
private def orbList_31_ok : PLift (∀ o ∈ orbList_31, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_32 : List Orbit := [orb212]
private def orbList_32_ok : PLift (∀ o ∈ orbList_32, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_33 : List Orbit := [orb213]
private def orbList_33_ok : PLift (∀ o ∈ orbList_33, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_34 : List Orbit := [orb214]
private def orbList_34_ok : PLift (∀ o ∈ orbList_34, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_35 : List Orbit := [orb215]
private def orbList_35_ok : PLift (∀ o ∈ orbList_35, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_36 : List Orbit := [orb216]
private def orbList_36_ok : PLift (∀ o ∈ orbList_36, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_37 : List Orbit := [orb217]
private def orbList_37_ok : PLift (∀ o ∈ orbList_37, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_38 : List Orbit := [orb218]
private def orbList_38_ok : PLift (∀ o ∈ orbList_38, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_39 : List Orbit := [orb219]
private def orbList_39_ok : PLift (∀ o ∈ orbList_39, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_40 : List Orbit := [orb220]
private def orbList_40_ok : PLift (∀ o ∈ orbList_40, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_41 : List Orbit := [orb221, orb222, orb223]
private def orbList_41_ok : PLift (∀ o ∈ orbList_41, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_42 : List Orbit := [orb224]
private def orbList_42_ok : PLift (∀ o ∈ orbList_42, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_43 : List Orbit := [orb225, orb226, orb227, orb228]
private def orbList_43_ok : PLift (∀ o ∈ orbList_43, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_44 : List Orbit := [orb229, orb230, orb231, orb232]
private def orbList_44_ok : PLift (∀ o ∈ orbList_44, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_45 : List Orbit := [orb233, orb234, orb235]
private def orbList_45_ok : PLift (∀ o ∈ orbList_45, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_46 : List Orbit := [orb236, orb237]
private def orbList_46_ok : PLift (∀ o ∈ orbList_46, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_47 : List Orbit := [orb238]
private def orbList_47_ok : PLift (∀ o ∈ orbList_47, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_48 : List Orbit := [orb239]
private def orbList_48_ok : PLift (∀ o ∈ orbList_48, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_49 : List Orbit := [orb240]
private def orbList_49_ok : PLift (∀ o ∈ orbList_49, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49)))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok.down (forall_append orbList_1_ok.down (forall_append orbList_2_ok.down (forall_append orbList_3_ok.down (forall_append orbList_4_ok.down (forall_append orbList_5_ok.down (forall_append orbList_6_ok.down (forall_append orbList_7_ok.down (forall_append orbList_8_ok.down (forall_append orbList_9_ok.down (forall_append orbList_10_ok.down (forall_append orbList_11_ok.down (forall_append orbList_12_ok.down (forall_append orbList_13_ok.down (forall_append orbList_14_ok.down (forall_append orbList_15_ok.down (forall_append orbList_16_ok.down (forall_append orbList_17_ok.down (forall_append orbList_18_ok.down (forall_append orbList_19_ok.down (forall_append orbList_20_ok.down (forall_append orbList_21_ok.down (forall_append orbList_22_ok.down (forall_append orbList_23_ok.down (forall_append orbList_24_ok.down (forall_append orbList_25_ok.down (forall_append orbList_26_ok.down (forall_append orbList_27_ok.down (forall_append orbList_28_ok.down (forall_append orbList_29_ok.down (forall_append orbList_30_ok.down (forall_append orbList_31_ok.down (forall_append orbList_32_ok.down (forall_append orbList_33_ok.down (forall_append orbList_34_ok.down (forall_append orbList_35_ok.down (forall_append orbList_36_ok.down (forall_append orbList_37_ok.down (forall_append orbList_38_ok.down (forall_append orbList_39_ok.down (forall_append orbList_40_ok.down (forall_append orbList_41_ok.down (forall_append orbList_42_ok.down (forall_append orbList_43_ok.down (forall_append orbList_44_ok.down (forall_append orbList_45_ok.down (forall_append orbList_46_ok.down (forall_append orbList_47_ok.down (forall_append orbList_48_ok.down (orbList_49_ok.down)))))))))))))))))))))))))))))))))))))))))))))))))

private def list_0 : List ℕ := [3383, 12525, 28875, 31635, 39293, 48953, 50535, 57225, 57939, 58193, 59775, 67389, 68483, 198975, 200265, 208425, 209603, 209715, 228503, 229133, 230085, 230183, 237489, 237743, 238065, 239535, 247193, 257483, 258435, 266093]
private def rows_ok_0 : PLift (checkRows orbitTable list_0 [
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(115,4,7),(204,7,11),(232,23,25),(129,11,14),(181,4,5),(157,38,39),(211,7,8),(49,0,2),(97,8,10),(75,40,63),(217,196,197),(192,18,24),(167,119,125),(160,8,27),(239,192,195),(221,35,42),(238,63,67),(224,58,61),(240,0,1),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(109,6,9),(208,4,11),(225,21,24),(147,10,19),(197,9,11),(159,9,11),(209,14,17),(52,1,7),(102,5,9),(74,9,130),(217,46,54),(183,123,141),(163,98,119),(160,212,282),(239,10,20),(223,90,119),(236,18,26),(224,242,246),(240,0,2),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(112,1,8),(202,18,14),(234,14,18),(143,11,8),(193,12,0),(152,28,31),(216,3,6),(24,0,3),(83,1,7),(74,82,171),(217,310,332),(183,32,72),(163,135,14),(160,317,149),(239,66,93),(223,123,25),(236,9,23),(224,102,110),(240,0,4),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,8,3),(200,4,26),(230,12,24),(134,12,11),(186,9,14),(155,48,1),(214,39,42),(16,1,4),(98,10,8),(74,168,77),(217,136,159),(183,37,91),(163,58,96),(160,259,109),(239,11,35),(223,37,116),(236,93,108),(224,229,238),(240,0,5),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(114,10,8),(203,4,2),(226,1,15),(128,10,11),(180,8,14),(156,3,8),(219,22,25),(34,5,10),(94,13,15),(75,87,76),(217,180,199),(192,103,14),(167,57,115),(160,136,16),(239,112,148),(221,8,89),(238,16,32),(224,107,116),(240,0,6),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(117,7,3),(199,21,3),(233,2,12),(132,1,6),(187,3,10),(149,13,19),(212,18,22),(31,0,3),(76,9,1),(75,98,17),(217,70,97),(192,127,49),(167,19,77),(160,107,30),(239,238,290),(221,111,63),(238,57,85),(224,188,201),(240,0,7),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(114,0,8),(203,23,0),(226,25,6),(135,0,7),(162,11,4),(156,1,6),(219,41,45),(48,4,1),(79,7,0),(74,132,29),(217,209,238),(183,146,55),(163,56,123),(160,106,38),(239,91,137),(223,41,157),(236,16,44),(224,43,56),(240,0,8),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(117,2,6),(199,20,7),(233,19,3),(118,0,7),(176,4,11),(149,9,15),(212,41,46),(45,3,0),(81,6,1),(74,128,90),(217,254,297),(183,27,112),(163,134,62),(160,241,222),(239,27,77),(223,127,93),(236,75,105),(224,71,84),(240,0,9),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(116,5,2),(207,5,14),(228,0,16),(126,3,2),(196,0,5),(158,3,9),(220,34,39),(50,3,2),(86,3,2),(74,184,160),(217,326,32),(184,26,13),(164,3,20),(160,14,333),(239,280,331),(222,0,22),(237,28,5),(224,68,80),(240,0,10),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(117,4,3),(199,19,5),(233,9,29),(132,2,10),(187,9,1),(149,6,12),(212,23,28),(18,8,1),(76,12,4),(75,57,36),(217,245,291),(192,53,128),(167,56,134),(160,304,288),(239,200,254),(221,11,126),(238,52,80),(224,167,181),(240,0,11),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(114,10,8),(203,19,2),(226,2,21),(135,1,12),(162,3,10),(156,46,0),(219,46,4),(15,1,5),(79,10,2),(74,7,189),(217,68,102),(183,57,149),(163,93,21),(160,302,294),(239,51,107),(223,96,62),(236,7,39),(224,21,36),(240,0,12),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(117,5,6),(199,12,4),(233,21,5),(148,3,2),(171,4,0),(149,29,36),(212,9,15),(33,0,1),(80,1,0),(74,62,136),(217,194,230),(184,6,21),(164,2,24),(160,113,146),(239,151,215),(222,1,29),(237,3,15),(224,223,241),(240,0,13),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(107,0,1),(205,14,4),(227,19,2),(138,2,0),(195,4,0),(153,14,19),(213,31,37),(63,1,0),(99,9,8),(75,85,143),(217,200,237),(192,17,102),(167,37,127),(160,226,274),(239,72,131),(221,122,112),(238,68,105),(224,25,42),(240,0,14),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(109,8,0),(208,8,7),(225,1,23),(147,11,0),(197,8,3),(159,22,38),(209,36,4),(70,3,1),(102,2,7),(74,121,83),(217,2,120),(183,0,125),(163,122,90),(160,181,278),(239,171,18),(223,150,111),(236,41,33),(224,176,219),(240,0,37),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,10,3),(200,24,20),(230,38,27),(134,13,4),(186,1,18),(155,9,28),(214,13,30),(47,5,3),(98,11,2),(74,159,142),(217,29,150),(183,14,145),(163,48,15),(160,325,103),(239,29,216),(223,94,53),(236,37,27),(224,76,121),(240,0,38),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(107,6,3),(205,15,19),(227,21,14),(121,5,0),(165,10,8),(153,41,13),(213,9,27),(57,3,2),(85,10,1),(74,5,59),(217,201,1),(183,41,31),(163,121,106),(160,272,82),(239,40,232),(223,152,128),(236,65,59),(224,81,129),(240,0,39),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(111,2,1),(198,16,5),(229,18,11),(119,9,7),(173,8,6),(151,23,42),(210,12,29),(25,2,0),(106,3,8),(75,64,121),(217,214,16),(192,48,41),(167,8,138),(160,211,25),(239,126,327),(221,131,113),(238,66,62),(224,108,149),(240,0,40),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(112,4,5),(202,2,7),(234,16,8),(143,5,1),(193,4,3),(152,34,5),(216,28,0),(66,1,0),(83,3,8),(74,39,109),(217,222,28),(183,60,46),(163,47,31),(160,79,230),(239,239,98),(223,97,72),(236,60,52),(224,231,27),(240,0,41),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(112,6,5),(202,11,4),(234,4,1),(122,3,6),(175,12,1),(152,30,4),(216,12,30),(42,2,1),(78,4,6),(75,35,83),(217,298,101),(192,140,10),(167,5,21),(160,44,300),(239,217,86),(221,136,9),(238,0,7),(224,168,221),(240,0,43),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(117,1,3),(199,17,9),(233,6,4),(132,5,9),(187,0,4),(149,30,1),(212,34,5),(31,1,2),(76,5,8),(75,51,97),(217,25,162),(192,75,93),(167,28,40),(160,6,273),(239,305,176),(221,0,19),(238,81,87),(224,198,249),(240,0,44),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(111,2,1),(198,9,5),(229,19,16),(137,5,7),(166,5,6),(151,15,36),(210,36,10),(35,3,2),(95,1,3),(74,40,116),(217,107,241),(183,2,18),(163,37,61),(160,42,310),(239,68,284),(223,64,98),(236,71,76),(224,22,79),(240,0,45),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(107,0,1),(205,14,4),(227,8,2),(138,4,9),(195,8,10),(153,38,11),(213,38,12),(53,4,2),(99,4,7),(75,123,30),(217,115,249),(192,111,130),(167,104,120),(160,55,321),(239,209,79),(221,64,88),(238,107,5),(224,74,127),(240,0,46),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(108,11,5),(200,23,18),(230,5,3),(127,1,3),(172,0,2),(155,21,45),(214,34,6),(65,0,2),(87,1,3),(74,100,48),(217,215,36),(184,28,3),(164,1,6),(160,298,276),(239,253,132),(222,6,14),(237,14,17),(224,47,105),(240,0,47),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(112,4,5),(202,8,7),(234,10,9),(122,5,9),(175,5,7),(152,25,0),(216,16,34),(32,0,4),(78,5,7),(75,140,103),(217,152,295),(192,60,91),(167,49,65),(160,257,229),(239,179,54),(221,37,74),(238,102,2),(224,146,207),(240,0,48),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(117,8,3),(199,2,23),(233,25,22),(118,4,13),(176,10,14),(149,16,38),(212,17,40),(22,4,6),(81,7,4),(74,73,33),(217,179,322),(183,52,86),(163,43,71),(160,329,307),(239,202,80),(223,102,146),(236,2,12),(224,205,2),(240,0,49),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,0,3),(200,19,17),(230,17,16),(134,0,14),(186,13,17),(155,48,19),(214,21,42),(16,0,3),(98,9,0),(74,122,85),(217,311,125),(183,47,82),(163,36,70),(160,135,123),(239,283,167),(223,66,121),(236,93,104),(224,182,238),(240,0,50),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(114,1,8),(203,22,25),(226,8,10),(128,2,14),(180,10,17),(156,3,27),(219,2,25),(34,1,9),(94,11,7),(75,52,86),(217,24,168),(192,109,6),(167,48,80),(160,5,31),(239,46,282),(221,38,98),(238,16,25),(224,57,116),(240,0,51),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(115,0,7),(204,13,24),(232,10,16),(129,5,6),(181,8,17),(157,14,35),(211,11,32),(58,0,2),(97,14,0),(75,80,41),(217,303,123),(192,67,122),(167,25,67),(160,268,9),(239,261,159),(221,3,83),(238,31,50),(224,165,225),(240,0,52),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(114,2,8),(203,11,21),(226,33,0),(135,8,10),(162,15,6),(156,1,24),(219,24,45),(48,3,0),(79,6,9),(74,76,37),(217,59,208),(183,156,49),(163,35,91),(160,297,56),(239,28,268),(223,70,3),(236,16,38),(224,248,56),(240,0,53),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(117,8,3),(199,8,23),(233,14,23),(132,7,12),(187,13,5),(149,6,33),(212,3,28),(18,3,0),(76,11,2),(75,23,45),(217,95,251),(192,56,119),(167,47,107),(160,175,306),(239,133,42),(221,40,137),(238,52,74),(224,120,181),(240,0,54),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_1 : List ℕ := [266415, 267983, 399233, 406875, 419085, 426489, 426953, 428535, 435225, 444675, 446483, 455093, 455303, 456885, 465383, 595875, 597165, 625403, 626033, 633675, 634853, 636225, 644093, 653543, 655433, 662993, 663833, 664883, 797183, 803775]
private def rows_ok_1 : PLift (checkRows orbitTable list_1 [
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(115,4,7),(204,23,11),(232,24,0),(140,6,8),(191,2,9),(157,0,24),(211,43,17),(17,3,0),(100,3,8),(74,115,152),(217,122,286),(183,48,120),(163,39,109),(160,256,53),(239,163,74),(223,107,47),(236,70,96),(224,175,234),(240,0,55),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(114,5,8),(203,24,13),(226,4,12),(128,6,13),(180,5,15),(156,3,29),(219,0,25),(34,2,0),(94,5,14),(75,62,99),(217,267,100),(192,11,71),(167,101,27),(160,64,203),(239,41,299),(221,67,26),(238,76,103),(224,203,8),(240,0,56),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,8,3),(200,2,26),(230,28,1),(142,14,12),(161,14,7),(155,22,10),(214,11,48),(37,9,3),(77,8,5),(75,74,37),(217,44,285),(192,45,138),(167,14,108),(160,207,72),(239,58,92),(221,22,96),(238,1,91),(224,15,114),(240,0,83),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(109,2,0),(208,21,24),(225,6,15),(147,21,2),(197,16,7),(159,22,7),(209,19,4),(70,2,0),(102,18,4),(74,67,98),(217,177,88),(183,9,122),(163,105,67),(160,57,289),(239,102,140),(223,16,117),(236,41,24),(224,126,219),(240,0,84),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(109,4,9),(208,10,18),(225,19,3),(147,7,18),(197,10,5),(159,15,3),(209,23,10),(23,2,3),(102,1,8),(74,34,179),(217,203,126),(183,62,34),(163,20,0),(160,85,52),(239,256,309),(223,100,59),(236,28,17),(224,159,6),(240,0,85),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(107,10,3),(205,20,7),(227,26,11),(139,1,0),(190,0,8),(153,12,2),(213,10,0),(43,2,1),(103,2,0),(74,91,108),(217,314,236),(184,12,8),(164,30,27),(160,0,11),(239,101,161),(222,12,8),(237,1,29),(224,190,31),(240,0,86),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,2,3),(200,22,10),(230,26,7),(142,0,9),(161,0,18),(155,6,46),(214,25,16),(37,4,2),(77,12,7),(75,91,108),(217,259,189),(192,99,87),(167,135,124),(160,171,180),(239,279,0),(221,15,142),(238,88,86),(224,213,64),(240,0,87),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(107,0,1),(205,17,4),(227,4,24),(121,2,15),(165,11,9),(153,36,26),(213,42,32),(69,2,3),(85,9,3),(74,111,154),(217,77,10),(183,117,104),(163,18,7),(160,170,188),(239,127,194),(223,101,82),(236,48,45),(224,72,169),(240,0,88),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(108,1,5),(200,21,16),(230,9,31),(134,3,2),(186,2,0),(155,4,44),(214,47,35),(62,2,1),(98,7,6),(74,107,24),(217,121,58),(183,1,159),(163,104,100),(160,312,35),(239,63,129),(223,19,18),(236,107,106),(224,98,199),(240,0,89),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(112,7,8),(202,0,1),(234,20,12),(143,9,0),(193,5,7),(152,28,19),(216,14,6),(24,1,2),(83,9,4),(74,186,187),(217,328,260),(183,45,59),(163,102,118),(160,65,173),(239,278,17),(223,21,39),(236,9,10),(224,257,110),(240,0,90),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(110,9,1),(201,10,12),(231,5,22),(146,4,8),(170,7,10),(150,9,1),(215,37,29),(40,2,3),(92,10,1),(75,71,88),(217,66,8),(192,131,1),(167,11,26),(160,296,94),(239,105,187),(221,27,49),(238,101,106),(224,55,153),(240,0,91),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(114,3,8),(203,10,16),(226,14,3),(128,8,1),(180,16,19),(156,3,45),(219,32,25),(34,11,7),(94,10,3),(75,18,93),(217,190,137),(192,116,142),(167,36,54),(160,217,48),(239,325,70),(221,65,106),(238,16,22),(224,4,116),(240,0,92),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(116,3,9),(207,16,22),(228,22,13),(130,3,11),(185,7,10),(158,36,27),(220,6,44),(13,3,1),(104,3,10),(75,118,50),(217,207,160),(192,96,117),(167,133,16),(160,98,263),(239,235,323),(221,17,60),(238,40,48),(224,186,37),(240,0,93),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(112,9,5),(202,13,17),(234,7,2),(143,2,7),(193,2,6),(152,22,15),(216,18,11),(38,1,2),(83,0,6),(74,153,69),(217,30,305),(183,108,138),(163,17,55),(160,96,271),(239,85,180),(223,106,149),(236,113,4),(224,40,143),(240,0,94),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(115,3,7),(204,2,15),(232,17,8),(129,13,8),(181,15,1),(157,14,6),(211,40,32),(58,8,1),(97,13,11),(75,44,48),(217,147,93),(192,78,115),(167,10,50),(160,139,23),(239,197,294),(221,34,90),(238,31,46),(224,119,225),(240,0,95),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(113,1,8),(206,22,13),(235,25,22),(124,0,9),(179,11,0),(154,16,21),(218,43,1),(30,1,4),(96,14,2),(74,61,163),(217,272,304),(183,66,142),(163,88,5),(160,101,32),(239,297,173),(223,43,73),(236,117,87),(224,10,148),(240,0,112),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(107,2,1),(205,8,3),(227,28,25),(121,3,11),(165,4,12),(153,0,4),(213,18,22),(41,3,0),(85,12,0),(74,102,17),(217,299,329),(183,85,4),(163,10,85),(160,237,183),(239,152,32),(223,155,22),(236,112,81),(224,162,52),(240,0,113),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(111,7,1),(198,3,10),(229,0,4),(119,8,0),(173,0,11),(151,23,31),(210,22,29),(25,3,5),(106,1,4),(75,1,135),(217,227,281),(192,58,27),(167,123,82),(160,284,62),(239,5,242),(221,45,128),(238,66,53),(224,5,149),(240,0,115),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(114,2,8),(203,6,21),(226,11,16),(128,12,0),(180,6,1),(156,26,33),(219,43,3),(46,3,1),(94,4,6),(75,13,8),(217,296,13),(192,0,104),(167,141,103),(160,254,20),(239,78,329),(221,54,139),(238,41,26),(224,33,180),(240,0,116),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(111,6,3),(198,2,13),(229,14,20),(137,9,3),(166,0,11),(151,20,29),(210,0,6),(20,0,2),(95,8,2),(74,182,52),(217,91,151),(183,116,84),(163,86,63),(160,110,248),(239,119,37),(223,50,6),(236,86,74),(224,137,35),(240,0,117),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,6,3),(200,11,3),(230,29,0),(142,4,15),(161,6,2),(155,6,15),(214,4,16),(37,10,1),(77,11,2),(75,56,116),(217,104,163),(192,108,80),(167,122,95),(160,41,199),(239,212,121),(221,48,4),(238,88,77),(224,164,64),(240,0,118),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(109,5,9),(208,20,16),(225,2,9),(147,16,6),(197,1,22),(159,9,19),(209,8,17),(52,1,4),(102,3,9),(74,58,156),(217,225,287),(183,148,119),(163,60,26),(160,168,328),(239,149,64),(223,17,138),(236,18,8),(224,99,246),(240,0,119),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,4,3),(200,7,5),(230,4,13),(142,6,3),(161,13,12),(155,0,11),(214,10,20),(26,2,1),(77,14,9),(75,14,139),(217,294,23),(192,37,22),(167,23,4),(160,250,131),(239,177,95),(221,93,66),(238,82,75),(224,144,45),(240,0,120),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(112,0,5),(202,12,15),(234,17,3),(122,2,1),(175,11,10),(152,25,35),(216,26,34),(32,2,3),(78,3,2),(75,68,117),(217,164,223),(192,79,73),(167,22,18),(160,332,265),(239,45,315),(221,94,91),(238,102,100),(224,54,207),(240,0,121),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(111,0,1),(198,1,7),(229,5,15),(119,1,2),(173,2,3),(151,17,28),(210,25,34),(14,1,2),(106,6,7),(75,111,27),(217,5,71),(192,33,36),(167,71,73),(160,219,159),(239,298,224),(221,118,120),(238,20,21),(224,133,32),(240,0,122),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(114,7,8),(203,26,7),(226,19,34),(128,15,4),(180,0,2),(156,3,15),(219,15,25),(34,5,6),(94,9,15),(75,129,96),(217,38,105),(192,125,136),(167,20,33),(160,93,68),(239,263,199),(221,95,110),(238,16,18),(224,211,116),(240,0,123),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(113,10,6),(206,7,20),(235,0,15),(125,3,4),(178,7,8),(154,34,43),(218,0,9),(71,1,3),(84,0,1),(75,95,72),(217,113,182),(192,42,50),(167,139,9),(160,258,242),(239,255,198),(221,61,75),(238,14,17),(224,161,67),(240,0,124),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,10,3),(200,8,20),(230,37,15),(142,11,2),(161,9,11),(155,0,13),(214,8,20),(26,3,7),(77,6,13),(75,24,9),(217,206,279),(192,70,88),(167,70,89),(160,303,290),(239,169,106),(221,121,141),(238,36,43),(224,41,197),(240,0,125),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(116,8,9),(207,11,8),(228,19,7),(130,12,10),(185,8,15),(158,31,6),(220,28,2),(64,2,8),(104,7,6),(75,106,25),(217,78,224),(192,3,47),(167,60,114),(160,166,213),(239,94,157),(221,138,133),(238,96,58),(224,240,174),(240,0,145),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(113,4,8),(206,9,5),(235,2,19),(124,10,11),(179,18,3),(154,16,38),(218,24,1),(30,0,3),(96,12,17),(74,23,170),(217,114,270),(183,75,133),(163,76,136),(160,293,49),(239,226,303),(223,74,87),(236,117,79),(224,215,148),(240,0,146),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_2 : List ℕ := [806325, 822675, 825225, 832125, 834885, 842753, 842865, 843383, 844335, 851025, 852203, 861189, 861443, 863235, 994583, 995633, 1002225, 1003515, 1004775, 1022303, 1023885, 1031289, 1033125, 1041203, 1042575, 1042785, 1050189, 1052025, 1052235, 1060215]
private def rows_ok_2 : PLift (checkRows orbitTable list_2 [
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(117,4,3),(199,6,5),(233,10,1),(118,5,8),(176,12,3),(149,0,24),(212,32,6),(22,5,3),(81,0,3),(74,92,66),(217,246,81),(183,109,13),(163,45,101),(160,26,134),(239,252,328),(223,42,57),(236,49,15),(224,173,111),(240,0,147),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(109,7,0),(208,1,9),(225,13,8),(147,17,9),(197,0,17),(159,22,46),(209,29,4),(70,3,4),(102,15,7),(74,177,117),(217,186,31),(183,20,106),(163,75,4),(160,137,324),(239,312,62),(223,78,129),(236,41,11),(224,28,219),(240,0,149),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(113,5,6),(206,21,4),(235,20,17),(124,17,12),(179,2,14),(154,6,29),(218,35,10),(68,0,4),(96,0,6),(74,51,25),(217,333,165),(183,50,140),(163,40,132),(160,201,74),(239,4,88),(223,44,104),(236,95,69),(224,236,177),(240,0,150),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(107,5,3),(205,6,23),(227,1,30),(121,12,10),(165,5,15),(153,41,20),(213,2,27),(57,3,1),(85,5,1),(74,53,87),(217,61,229),(183,67,12),(163,74,11),(160,221,133),(239,193,287),(223,81,153),(236,65,40),(224,191,129),(240,0,151),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(109,10,9),(208,13,5),(225,28,25),(147,3,1),(197,21,14),(159,15,41),(209,34,10),(23,4,1),(102,16,12),(74,141,4),(217,217,64),(183,79,23),(163,151,94),(160,164,89),(239,120,225),(223,158,71),(236,28,5),(224,70,6),(240,0,152),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,10,3),(200,28,20),(230,34,33),(142,13,1),(161,10,4),(155,6,34),(214,37,16),(37,6,0),(77,10,16),(75,21,124),(217,277,127),(192,114,69),(167,110,62),(160,247,216),(239,145,257),(221,70,10),(238,88,72),(224,118,64),(240,0,153),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(114,0,8),(203,3,0),(226,29,26),(135,6,9),(162,0,12),(156,13,38),(219,11,36),(15,0,4),(79,5,12),(74,174,113),(217,293,139),(183,135,93),(163,156,111),(160,124,83),(239,265,30),(223,27,122),(236,80,64),(224,247,193),(240,0,154),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(116,3,9),(207,2,22),(228,3,2),(130,14,2),(185,12,5),(158,5,30),(220,3,29),(13,2,0),(104,11,13),(75,32,142),(217,9,184),(192,52,15),(167,128,88),(160,210,176),(239,228,3),(221,82,20),(238,60,47),(224,142,89),(240,0,155),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(107,7,1),(205,21,18),(227,17,16),(121,17,4),(165,0,14),(153,36,16),(213,6,32),(69,4,1),(85,7,13),(74,26,172),(217,92,273),(183,129,90),(163,150,110),(160,244,223),(239,6,108),(223,0,99),(236,48,34),(224,226,169),(240,0,156),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(108,7,5),(200,27,0),(230,18,21),(134,16,8),(186,11,7),(155,4,32),(214,7,35),(62,3,0),(98,3,13),(74,21,38),(217,138,325),(183,16,139),(163,73,44),(160,58,71),(239,273,47),(223,86,32),(236,107,94),(224,253,199),(240,0,157),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(112,4,5),(202,6,7),(234,13,15),(122,7,0),(175,8,6),(152,30,11),(216,5,30),(42,2,0),(78,0,6),(75,78,101),(217,156,11),(192,21,134),(167,109,75),(160,330,15),(239,24,135),(221,71,33),(238,0,98),(224,23,221),(240,0,158),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(108,9,5),(200,15,25),(230,22,25),(127,2,0),(172,7,6),(155,21,2),(214,28,6),(65,0,1),(87,0,3),(74,158,74),(217,76,266),(184,1,29),(164,25,19),(160,255,322),(239,57,186),(222,20,16),(237,14,10),(224,151,105),(240,0,159),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(112,3,5),(202,3,9),(234,21,0),(122,8,4),(175,2,0),(152,25,6),(216,9,34),(32,0,1),(78,1,7),(75,34,128),(217,6,193),(192,84,65),(167,3,131),(160,208,280),(239,320,104),(221,115,100),(238,102,93),(224,1,207),(240,0,160),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,10,3),(200,12,20),(230,35,2),(134,7,1),(186,8,6),(155,48,26),(214,15,42),(16,0,2),(98,5,0),(74,178,120),(217,167,35),(183,68,54),(163,149,137),(160,88,165),(239,83,213),(223,4,142),(236,93,88),(224,39,238),(240,0,161),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(109,6,9),(208,19,11),(225,5,11),(145,0,5),(169,0,1),(159,39,31),(209,25,16),(21,2,5),(88,6,2),(75,90,119),(217,283,221),(192,64,85),(167,118,132),(160,239,37),(239,247,153),(221,104,56),(238,51,4),(224,152,132),(240,0,178),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(114,5,8),(203,24,13),(226,4,12),(128,6,13),(180,13,15),(156,3,44),(219,33,25),(34,8,4),(94,12,1),(75,16,54),(217,52,321),(192,105,124),(167,53,64),(160,283,99),(239,154,65),(221,18,117),(238,76,30),(224,30,8),(240,0,179),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(110,0,3),(201,13,9),(231,12,18),(123,3,8),(189,10,0),(150,37,29),(215,26,20),(73,3,2),(90,4,8),(74,86,14),(217,83,34),(183,30,61),(163,66,87),(160,91,266),(239,293,206),(223,112,63),(236,97,46),(224,7,245),(240,0,180),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(109,1,9),(208,6,2),(225,14,26),(147,4,15),(197,13,19),(159,27,20),(209,7,0),(52,0,6),(102,0,10),(74,133,55),(217,108,57),(183,40,78),(163,147,12),(160,227,80),(239,147,67),(223,49,15),(236,91,43),(224,158,139),(240,0,181),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(116,7,9),(207,13,10),(228,27,4),(144,2,7),(182,11,0),(158,23,15),(220,37,30),(19,1,8),(89,7,1),(74,166,104),(217,219,171),(183,63,97),(163,28,64),(160,152,4),(239,313,229),(223,69,40),(236,31,101),(224,216,200),(240,0,182),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(109,3,9),(208,15,23),(225,31,12),(145,2,3),(169,5,9),(159,24,17),(209,38,32),(21,6,3),(88,1,3),(75,102,42),(217,175,130),(192,126,40),(167,97,6),(160,200,153),(239,117,56),(221,99,107),(238,29,104),(224,103,86),(240,0,184),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(113,10,6),(206,11,20),(235,18,3),(124,5,8),(179,19,4),(154,10,5),(218,11,5),(44,0,3),(96,11,1),(74,135,60),(217,319,275),(183,144,38),(163,142,41),(160,198,161),(239,314,251),(223,23,35),(236,103,68),(224,208,195),(240,0,185),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(115,5,10),(204,22,8),(232,28,9),(133,0,1),(188,3,7),(157,13,8),(211,0,45),(67,1,3),(93,1,3),(74,185,0),(217,96,60),(184,25,9),(164,23,4),(160,128,129),(239,162,103),(222,27,3),(237,21,13),(224,230,214),(240,0,186),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(113,9,6),(206,8,0),(235,26,12),(124,7,15),(179,5,16),(154,6,0),(218,16,10),(68,8,3),(96,16,4),(74,12,30),(217,173,134),(183,56,132),(163,23,97),(160,77,90),(239,275,219),(223,75,114),(236,95,63),(224,192,177),(240,0,187),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(111,4,1),(198,6,0),(229,6,21),(119,6,3),(173,7,1),(151,23,18),(210,33,29),(25,1,4),(106,0,5),(75,70,6),(217,243,216),(192,72,9),(167,94,34),(160,34,102),(239,211,166),(221,102,143),(238,66,45),(224,160,149),(240,0,188),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(115,4,7),(204,17,11),(232,19,3),(140,0,7),(191,8,1),(157,32,28),(211,38,33),(17,4,2),(100,7,1),(74,81,8),(217,47,18),(183,111,35),(163,22,113),(160,160,224),(239,143,100),(223,76,130),(236,114,89),(224,94,85),(240,0,189),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(109,3,9),(208,3,23),(225,0,22),(147,13,5),(197,2,18),(159,15,10),(209,15,10),(23,2,0),(102,13,8),(74,89,16),(217,62,37),(183,89,17),(163,140,68),(160,33,111),(239,60,19),(223,28,83),(236,28,0),(224,16,6),(240,0,190),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(107,8,3),(205,13,12),(227,7,29),(139,3,2),(190,6,3),(153,12,8),(213,3,0),(43,2,0),(103,1,0),(74,150,144),(217,176,155),(184,17,2),(164,22,9),(160,285,66),(239,248,210),(222,28,13),(237,1,25),(224,44,31),(240,0,191),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(109,1,9),(208,0,2),(225,10,30),(147,14,12),(197,15,4),(159,9,5),(209,21,17),(52,8,3),(102,17,14),(74,165,173),(217,242,220),(183,7,105),(163,19,126),(160,243,22),(239,23,324),(223,80,156),(236,18,115),(224,254,246),(240,0,192),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(107,9,1),(205,9,10),(227,20,10),(121,7,6),(165,7,16),(153,36,32),(213,35,32),(69,2,0),(85,4,3),(74,169,180),(217,262,235),(183,137,80),(163,139,77),(160,127,238),(239,276,236),(223,29,109),(236,48,29),(224,179,169),(240,0,193),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(116,8,9),(207,1,8),(228,21,11),(144,4,5),(182,6,2),(158,40,37),(220,17,14),(19,5,2),(89,0,2),(74,13,96),(217,4,315),(183,33,152),(163,143,92),(160,76,236),(239,71,39),(223,60,154),(236,100,85),(224,109,100),(240,0,194),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_3 : List ℕ := [1061685, 1061783, 1192515, 1193033, 1200675, 1201853, 1212675, 1212885, 1220753, 1220865, 1222125, 1222335, 1222433, 1229993, 1231883, 1239189, 1247925, 1250783, 1257375, 1258665, 1392533, 1399839, 1400415, 1418025, 1419833, 1420575, 1420883, 1427475, 1428189, 1428653]
private def rows_ok_3 : PLift (checkRows orbitTable list_3 [
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(111,4,1),(198,12,0),(229,7,3),(137,0,2),(166,4,1),(151,15,12),(210,13,10),(35,1,0),(95,7,0),(74,49,157),(217,141,118),(183,28,147),(163,138,89),(160,204,40),(239,146,115),(223,31,126),(236,71,53),(224,87,79),(240,0,195),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(107,2,1),(205,22,3),(227,27,18),(138,1,3),(195,5,1),(153,38,35),(213,15,12),(53,1,0),(99,2,3),(75,131,60),(217,153,129),(192,141,100),(167,51,12),(160,215,50),(239,295,266),(221,30,114),(238,107,92),(224,131,127),(240,0,196),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(113,0,6),(206,3,16),(235,8,4),(124,6,1),(179,8,7),(154,22,30),(218,34,42),(68,7,6),(96,15,7),(74,124,123),(217,204,261),(183,114,103),(163,133,120),(160,269,156),(239,2,90),(223,77,143),(236,47,102),(224,51,77),(240,0,17),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(115,3,7),(204,2,15),(232,17,8),(129,13,8),(181,2,1),(157,14,23),(211,24,32),(58,0,6),(97,2,0),(75,0,3),(217,244,312),(192,34,25),(167,105,93),(160,21,253),(239,308,61),(221,124,41),(238,31,83),(224,204,225),(240,0,18),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(117,9,6),(199,1,18),(233,30,28),(118,10,11),(176,0,1),(149,9,22),(212,35,46),(45,1,2),(81,8,9),(74,164,45),(217,56,117),(183,153,154),(163,53,54),(160,205,147),(239,15,110),(223,133,54),(236,75,13),(224,60,84),(240,0,19),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(110,4,1),(201,6,1),(231,2,23),(146,6,7),(170,2,3),(150,40,3),(215,35,0),(40,1,0),(92,8,9),(75,38,107),(217,69,132),(192,139,143),(167,84,85),(160,151,97),(239,99,201),(221,116,50),(238,78,24),(224,83,112),(240,0,20),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(116,1,9),(207,4,3),(228,30,29),(144,6,9),(182,1,3),(158,23,34),(220,20,30),(19,0,7),(89,6,8),(74,119,118),(217,65,140),(183,69,92),(163,8,30),(160,19,17),(239,249,25),(223,108,48),(236,31,98),(224,170,200),(240,0,21),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(117,11,3),(199,13,14),(233,7,8),(118,2,6),(176,13,15),(149,4,17),(212,39,0),(55,0,1),(81,10,2),(74,127,129),(217,84,161),(183,44,64),(163,125,146),(160,234,235),(239,165,277),(223,52,2),(236,61,6),(224,95,123),(240,0,22),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(115,11,7),(204,21,1),(232,12,15),(129,15,7),(181,7,12),(157,44,9),(211,37,2),(58,7,5),(97,7,1),(75,12,66),(217,148,218),(192,86,113),(167,81,112),(160,320,28),(239,189,307),(221,119,92),(238,13,73),(224,141,178),(240,0,23),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(107,0,1),(205,2,4),(227,9,12),(121,8,16),(165,17,1),(153,0,10),(213,11,22),(41,3,4),(85,8,0),(74,161,42),(217,157,226),(183,107,134),(163,131,1),(160,186,233),(239,304,76),(223,85,45),(236,112,66),(224,20,52),(240,0,24),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(117,10,3),(199,10,16),(233,20,26),(118,3,12),(176,5,7),(149,0,10),(212,45,6),(22,2,1),(81,12,5),(74,3,88),(217,268,20),(183,124,158),(163,6,46),(160,117,163),(239,116,244),(223,110,67),(236,49,1),(224,78,111),(240,0,25),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(110,4,1),(201,15,1),(231,3,4),(123,9,7),(189,11,1),(150,31,44),(215,14,24),(28,0,1),(90,3,9),(74,10,99),(217,290,39),(183,102,131),(163,124,159),(160,319,36),(239,36,156),(223,55,20),(236,82,35),(224,255,29),(240,0,26),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(117,4,3),(199,24,5),(233,16,18),(132,3,13),(187,2,6),(149,6,21),(212,14,28),(18,4,7),(76,10,3),(75,94,20),(217,301,49),(192,57,92),(167,41,61),(160,327,45),(239,181,306),(221,51,21),(238,10,71),(224,50,82),(240,0,27),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(115,8,7),(204,19,5),(232,22,27),(129,0,12),(181,16,3),(157,38,3),(211,44,8),(49,5,4),(97,9,4),(75,113,92),(217,331,82),(192,16,51),(167,126,24),(160,196,286),(239,141,274),(221,25,7),(238,3,69),(224,128,155),(240,0,28),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(110,8,1),(201,4,14),(231,6,9),(146,11,9),(170,5,9),(150,34,0),(215,39,5),(29,2,3),(92,4,0),(75,10,4),(217,169,248),(192,106,7),(167,39,74),(160,81,184),(239,49,185),(221,53,44),(238,27,97),(224,210,243),(240,0,29),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(115,9,10),(204,10,3),(232,1,4),(133,2,3),(188,5,0),(157,13,26),(211,29,45),(67,0,2),(93,0,2),(74,145,11),(217,271,33),(184,27,7),(164,18,29),(160,326,144),(239,97,231),(222,4,5),(237,21,11),(224,183,214),(240,0,30),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(107,10,3),(205,11,7),(227,13,22),(121,9,13),(165,13,2),(153,41,7),(213,14,27),(57,4,0),(85,2,11),(74,162,105),(217,79,174),(183,88,157),(163,52,116),(160,295,162),(239,53,204),(223,144,7),(236,65,30),(224,91,129),(240,0,31),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(115,1,7),(204,20,18),(232,20,29),(129,3,10),(181,11,0),(157,38,5),(211,41,8),(49,0,1),(97,3,10),(75,125,105),(217,239,15),(192,54,120),(167,38,102),(160,249,132),(239,134,291),(221,57,84),(238,63,37),(224,18,61),(240,0,32),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(111,5,3),(198,14,15),(229,1,10),(137,1,8),(166,10,3),(151,20,35),(210,37,6),(20,0,1),(95,5,2),(74,43,80),(217,280,55),(183,136,58),(163,49,129),(160,51,292),(239,269,82),(223,147,26),(236,86,56),(224,251,35),(240,0,33),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(114,5,8),(203,9,13),(226,5,20),(135,4,13),(162,8,1),(156,13,28),(219,21,36),(15,2,3),(79,4,1),(74,75,137),(217,307,75),(183,155,73),(163,127,57),(160,194,121),(239,130,292),(223,91,135),(236,80,51),(224,147,193),(240,0,34),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,10,3),(200,8,20),(230,37,15),(142,11,2),(161,16,11),(155,0,29),(214,41,20),(26,6,0),(77,15,0),(75,120,104),(217,320,170),(192,31,137),(167,31,136),(160,193,179),(239,281,221),(221,72,97),(238,36,79),(224,125,197),(240,0,59),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(114,9,11),(203,17,5),(226,27,13),(136,1,3),(177,2,0),(156,25,4),(219,34,14),(27,1,0),(101,2,0),(74,95,149),(217,87,274),(184,11,5),(164,15,11),(160,116,138),(239,326,271),(222,9,15),(237,23,4),(224,104,172),(240,0,60),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(113,3,6),(206,19,6),(235,11,27),(124,14,4),(179,15,12),(154,22,1),(218,15,42),(68,1,5),(96,13,5),(74,71,134),(217,51,228),(183,121,94),(163,117,83),(160,143,172),(239,272,222),(223,115,151),(236,47,99),(224,0,77),(240,0,61),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(110,5,3),(201,17,19),(231,19,10),(123,2,0),(189,4,3),(150,37,18),(215,38,20),(73,0,1),(90,1,0),(74,1,28),(217,99,302),(183,43,39),(163,34,32),(160,169,291),(239,158,118),(223,8,88),(236,97,36),(224,166,245),(240,0,63),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(107,9,1),(205,5,10),(227,0,23),(138,5,6),(195,6,7),(153,14,40),(213,8,37),(63,3,2),(99,0,1),(75,75,114),(217,172,41),(192,129,132),(167,90,92),(160,73,206),(239,330,302),(221,12,87),(238,68,19),(224,218,42),(240,0,64),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(116,4,9),(207,15,18),(228,5,26),(144,0,1),(182,4,5),(158,23,4),(220,0,30),(19,3,6),(89,4,5),(74,65,131),(217,232,106),(183,81,83),(163,158,2),(160,232,39),(239,188,150),(223,131,58),(236,31,90),(224,122,200),(240,0,65),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(116,7,9),(207,7,10),(228,1,24),(130,0,1),(185,1,2),(158,31,12),(220,22,2),(64,2,7),(104,5,6),(75,5,46),(217,264,133),(192,26,29),(167,30,32),(160,125,262),(239,237,207),(221,79,6),(238,96,44),(224,97,174),(240,0,66),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(113,2,8),(206,2,10),(235,14,7),(124,16,18),(179,9,13),(154,16,44),(218,18,1),(30,0,2),(96,8,17),(74,72,6),(217,306,178),(183,101,113),(163,33,50),(160,251,108),(239,33,12),(223,9,113),(236,117,62),(224,75,148),(240,0,67),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(110,7,3),(201,8,16),(231,20,15),(131,0,1),(174,0,1),(150,8,36),(215,11,40),(51,1,0),(91,0,1),(74,139,64),(217,40,234),(184,10,14),(164,14,17),(160,24,214),(239,286,262),(222,10,25),(237,9,26),(224,73,145),(240,0,68),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(115,1,7),(204,9,18),(232,18,6),(129,4,9),(181,13,14),(157,44,27),(211,19,2),(58,3,4),(97,6,12),(75,122,73),(217,317,187),(192,95,107),(167,63,78),(160,192,43),(239,114,96),(221,5,101),(238,13,65),(224,101,178),(240,0,69),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_4 : List ℕ := [1428765, 1430025, 1430333, 1437639, 1439475, 1439685, 1447343, 1447665, 1448925, 1456793, 1457633, 1588125, 1590983, 1598865, 1600125, 1618283, 1626893, 1627103, 1628783, 1636343, 1644825, 1646633, 1817685, 1825089, 1825553, 1825665, 1827233, 1835115, 1836375, 1836683]
private def rows_ok_4 : PLift (checkRows orbitTable list_4 [
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(107,4,1),(205,16,1),(227,15,3),(121,14,1),(165,3,6),(153,0,28),(213,40,22),(41,1,2),(85,6,14),(74,110,50),(217,330,198),(183,115,126),(163,115,130),(160,60,246),(239,230,208),(223,118,56),(236,112,58),(224,224,52),(240,0,70),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(117,1,3),(199,0,9),(233,27,17),(118,9,1),(176,8,9),(149,0,31),(212,25,6),(22,5,0),(81,11,3),(74,151,101),(217,112,316),(183,130,150),(163,155,9),(160,316,174),(239,55,34),(223,134,79),(236,49,116),(224,26,111),(240,0,71),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(117,8,3),(199,15,23),(233,24,13),(132,11,0),(187,7,8),(149,6,39),(212,48,28),(18,2,6),(76,7,0),(75,61,26),(217,144,17),(192,63,82),(167,29,43),(160,202,67),(239,111,87),(221,80,28),(238,10,64),(224,256,82),(240,0,72),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(113,4,8),(206,18,5),(235,16,10),(120,0,2),(194,6,0),(154,33,17),(218,38,20),(60,1,0),(82,2,0),(74,20,41),(217,233,116),(184,19,22),(164,13,21),(160,122,13),(239,155,138),(222,11,2),(237,18,2),(224,228,59),(240,0,73),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(110,6,1),(201,5,18),(231,13,7),(123,6,1),(189,6,8),(150,25,11),(215,2,30),(54,3,0),(90,6,10),(74,32,70),(217,313,192),(183,24,51),(163,154,24),(160,69,313),(239,270,260),(223,137,105),(236,72,22),(224,187,12),(240,0,74),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(113,5,6),(206,15,4),(235,24,21),(124,2,13),(179,6,10),(154,10,40),(218,22,5),(44,1,2),(96,9,3),(74,36,79),(217,3,211),(183,5,29),(163,108,141),(160,279,191),(239,190,175),(223,89,51),(236,103,54),(224,115,195),(240,0,75),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(109,6,9),(208,17,11),(225,20,16),(145,1,9),(169,2,7),(159,18,0),(209,5,37),(72,0,1),(88,0,8),(75,137,77),(217,45,252),(192,62,101),(167,113,1),(160,157,119),(239,300,288),(221,52,36),(238,23,89),(224,237,69),(240,0,76),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,6,3),(200,6,3),(230,32,30),(134,5,17),(186,10,15),(155,9,41),(214,50,30),(47,5,0),(98,4,2),(74,68,2),(217,72,289),(183,53,99),(163,112,152),(160,231,187),(239,318,311),(223,120,103),(236,37,109),(224,38,121),(240,0,77),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(113,3,6),(206,12,6),(235,6,5),(124,3,19),(179,17,1),(154,6,36),(218,27,10),(68,0,2),(96,10,6),(74,106,47),(217,185,74),(183,71,118),(163,153,38),(160,154,126),(239,142,136),(223,139,124),(236,95,50),(224,92,177),(240,0,78),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(107,4,1),(205,0,1),(227,5,6),(138,7,8),(195,2,9),(153,38,23),(213,26,12),(53,3,5),(99,5,6),(75,49,58),(217,240,135),(192,110,20),(167,111,17),(160,240,245),(239,170,172),(221,55,58),(238,42,9),(224,138,227),(240,0,79),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(114,3,8),(203,15,16),(226,30,31),(128,7,9),(180,4,12),(156,26,10),(219,19,3),(46,2,0),(94,0,2),(75,19,33),(217,324,210),(192,30,74),(167,87,137),(160,78,95),(239,164,168),(221,16,23),(238,41,8),(224,96,180),(240,0,80),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(112,2,8),(202,5,10),(234,5,6),(143,6,4),(193,1,10),(152,28,23),(216,10,6),(24,0,4),(83,5,7),(74,31,146),(217,119,90),(183,15,100),(163,16,107),(160,29,104),(239,264,43),(223,30,5),(236,9,42),(224,244,110),(240,0,98),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(111,4,1),(198,11,0),(229,8,12),(119,5,4),(173,10,5),(151,17,13),(210,39,34),(14,1,0),(106,2,7),(75,28,134),(217,292,256),(192,133,68),(167,15,98),(160,315,61),(239,7,124),(221,103,81),(238,20,49),(224,171,32),(240,0,99),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(110,9,1),(201,2,12),(231,21,0),(123,5,4),(189,9,5),(150,43,39),(215,18,15),(54,2,1),(90,5,2),(74,148,167),(217,21,327),(183,74,21),(163,99,51),(160,261,47),(239,333,125),(223,140,132),(236,25,67),(224,49,163),(240,0,100),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,8,3),(200,9,26),(230,10,14),(134,10,9),(186,4,16),(155,42,39),(214,0,49),(47,6,4),(98,15,14),(74,183,22),(217,131,110),(183,95,36),(163,145,84),(160,178,311),(239,160,301),(223,1,159),(236,84,3),(224,106,220),(240,0,101),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(109,5,9),(208,14,16),(225,17,29),(145,4,7),(169,10,8),(159,39,37),(209,18,16),(21,2,1),(88,5,2),(75,132,141),(217,146,128),(192,90,61),(167,72,52),(160,190,92),(239,48,203),(221,39,73),(238,51,94),(224,9,132),(240,0,103),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(110,9,1),(201,7,12),(231,17,1),(146,5,2),(170,0,13),(150,34,33),(215,6,5),(29,0,1),(92,7,3),(75,69,2),(217,265,257),(192,77,59),(167,100,83),(160,114,46),(239,267,84),(221,76,125),(238,70,15),(224,217,90),(240,0,104),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(113,9,6),(206,17,0),(235,1,13),(125,0,5),(178,6,5),(154,19,18),(218,26,25),(71,2,0),(84,3,2),(75,29,100),(217,288,278),(192,55,43),(167,55,45),(160,314,260),(239,184,8),(221,32,85),(238,99,39),(224,140,13),(240,0,105),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(116,1,9),(207,17,3),(228,6,20),(130,7,4),(185,6,4),(158,31,29),(220,4,2),(64,9,6),(104,4,12),(75,115,55),(217,109,103),(192,32,23),(167,13,0),(160,323,277),(239,178,1),(221,108,14),(238,96,38),(224,48,174),(240,0,106),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(113,7,6),(206,14,1),(235,9,23),(125,2,1),(178,1,0),(154,13,12),(218,32,31),(59,0,1),(84,5,4),(75,133,127),(217,145,143),(192,123,121),(167,99,96),(160,189,185),(239,139,310),(221,78,2),(238,90,35),(224,124,250),(240,0,107),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(115,2,10),(204,0,16),(232,5,26),(140,9,1),(191,12,0),(157,41,42),(211,21,22),(39,0,2),(100,4,6),(74,103,181),(217,22,26),(183,3,11),(163,13,27),(160,209,252),(239,183,22),(223,36,136),(236,20,83),(224,184,63),(240,0,108),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,4,3),(200,13,5),(230,23,8),(142,5,8),(161,3,5),(155,22,23),(214,46,48),(37,9,8),(77,4,5),(75,15,82),(217,86,94),(192,83,98),(167,69,86),(160,120,167),(239,16,196),(221,47,135),(238,1,59),(224,235,114),(240,0,109),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(114,3,8),(203,18,16),(226,18,17),(135,3,2),(162,5,14),(156,1,18),(219,30,45),(48,3,2),(79,11,9),(74,27,15),(217,195,308),(183,127,70),(163,79,25),(160,12,3),(239,223,220),(223,145,141),(236,16,55),(224,135,56),(240,0,129),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(116,0,2),(207,0,6),(228,23,25),(126,0,1),(196,4,2),(158,3,21),(220,23,39),(50,1,0),(86,0,1),(74,78,143),(217,309,89),(184,20,15),(164,10,0),(160,275,301),(239,69,75),(222,18,19),(237,28,8),(224,157,80),(240,0,130),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(110,2,1),(201,0,3),(231,11,14),(146,10,0),(170,12,8),(150,40,10),(215,28,0),(40,1,6),(92,6,9),(75,84,130),(217,250,42),(192,19,118),(167,46,2),(160,112,142),(239,241,250),(221,59,68),(238,78,12),(224,194,112),(240,0,131),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(115,6,7),(204,4,6),(232,7,11),(140,3,5),(191,7,3),(157,0,18),(211,1,17),(17,3,1),(100,5,8),(74,56,126),(217,263,53),(183,26,143),(163,82,42),(160,299,2),(239,21,26),(223,11,24),(236,70,111),(224,66,234),(240,0,132),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(114,7,8),(203,1,7),(226,23,24),(128,3,5),(180,11,7),(156,3,21),(219,9,25),(34,2,3),(94,8,14),(75,22,81),(217,80,191),(192,135,97),(167,143,106),(160,118,158),(239,233,243),(221,130,1),(238,76,11),(224,93,8),(240,0,133),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(109,3,9),(208,12,23),(225,4,7),(147,20,8),(197,12,6),(159,27,44),(209,31,0),(52,5,2),(102,11,6),(74,140,94),(217,142,255),(183,77,42),(163,81,59),(160,54,148),(239,227,246),(223,12,46),(236,91,19),(224,222,139),(240,0,134),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(116,8,9),(207,19,8),(228,12,18),(144,8,3),(182,10,8),(158,23,42),(220,12,30),(19,0,4),(89,3,8),(74,175,147),(217,247,48),(183,96,65),(163,128,95),(160,309,75),(239,52,73),(223,33,68),(236,31,78),(224,24,200),(240,0,135),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(116,4,9),(207,9,18),(228,9,15),(130,13,6),(185,13,9),(158,31,0),(220,33,2),(64,4,5),(104,2,9),(75,79,59),(217,284,73),(192,39,12),(167,142,117),(160,195,287),(239,109,122),(221,132,24),(238,96,34),(224,252,174),(240,0,136),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_5 : List ℕ := [1846133, 1852725, 1853693, 1853903, 1854015, 1854533, 1986315, 1995189, 1995443, 2013375, 2015925, 2016135, 2023539, 2023793, 2033453, 2042439, 2044583]
private def rows_ok_5 : PLift (checkRows orbitTable list_5 [
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(117,1,3),(199,17,9),(233,0,4),(132,8,4),(187,14,12),(149,6,27),(212,8,28),(18,4,5),(76,6,3),(75,138,39),(217,158,282),(192,81,66),(167,140,130),(160,281,105),(239,322,13),(221,134,46),(238,10,56),(224,154,82),(240,0,137),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(115,5,10),(204,14,8),(232,13,21),(140,4,2),(191,5,4),(157,41,15),(211,5,22),(39,3,1),(100,2,0),(74,57,188),(217,188,323),(183,10,8),(163,3,157),(160,84,270),(239,113,144),(223,65,148),(236,20,77),(224,134,63),(240,0,138),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(115,6,7),(204,12,6),(232,2,14),(129,2,1),(181,10,9),(157,38,11),(211,35,8),(49,5,3),(97,5,4),(75,11,112),(217,183,318),(192,38,35),(167,79,76),(160,150,1),(239,296,321),(221,109,31),(238,3,55),(224,233,155),(240,0,139),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(109,4,9),(208,22,18),(225,18,27),(145,10,8),(169,4,3),(159,24,43),(209,12,32),(21,4,0),(88,9,7),(75,110,67),(217,202,7),(192,13,8),(167,44,42),(160,18,218),(239,205,234),(221,62,129),(238,29,84),(224,156,86),(240,0,140),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(111,4,1),(198,4,0),(229,9,17),(137,6,4),(166,9,8),(151,26,0),(210,27,2),(61,0,1),(95,6,4),(74,97,44),(217,212,19),(183,22,19),(163,80,78),(160,225,86),(239,316,14),(223,14,92),(236,14,73),(224,34,212),(240,0,141),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,8,3),(200,2,26),(230,28,1),(142,14,12),(161,8,7),(155,22,43),(214,27,48),(37,5,7),(77,3,1),(75,126,89),(217,258,63),(192,94,89),(167,59,58),(160,318,177),(239,289,317),(221,69,140),(238,1,54),(224,189,114),(240,0,142),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(114,5,8),(203,9,13),(226,5,20),(135,4,13),(162,13,1),(156,13,43),(219,5,36),(15,6,7),(79,13,3),(74,18,63),(217,85,300),(183,98,128),(163,72,103),(160,87,331),(239,245,59),(223,34,84),(236,80,92),(224,232,193),(240,0,164),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(111,6,3),(198,8,13),(229,2,13),(141,1,0),(168,0,2),(151,39,22),(210,40,23),(56,1,0),(105,0,2),(74,114,54),(217,0,213),(184,18,23),(164,8,16),(160,141,115),(239,174,332),(222,21,7),(237,6,12),(224,239,196),(240,0,165),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,2,3),(200,1,10),(230,19,36),(142,10,7),(161,15,1),(155,0,35),(214,36,20),(26,5,4),(77,18,17),(75,7,109),(217,253,149),(192,5,46),(167,68,116),(160,100,63),(239,89,259),(221,123,43),(238,82,95),(224,88,45),(240,0,166),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(114,4,11),(203,20,14),(226,7,28),(135,5,11),(162,9,2),(156,7,40),(219,8,40),(36,0,1),(79,8,14),(74,19,138),(217,14,231),(183,76,151),(163,148,65),(160,197,267),(239,9,191),(223,95,38),(236,32,57),(224,53,11),(240,0,168),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(108,2,3),(200,14,10),(230,20,6),(134,6,15),(186,12,3),(155,42,27),(214,14,49),(47,1,2),(98,12,1),(74,84,35),(217,154,50),(183,110,25),(163,114,29),(160,264,7),(239,31,214),(223,61,13),(236,84,110),(224,3,220),(240,0,169),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(112,0,5),(202,16,15),(234,19,11),(143,10,3),(193,8,13),(152,22,9),(216,24,11),(38,1,0),(83,2,6),(74,93,46),(217,166,67),(183,87,6),(163,69,144),(160,140,220),(239,285,123),(223,10,125),(236,113,21),(224,185,143),(240,0,170),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(114,6,11),(203,8,12),(226,9,32),(136,2,0),(177,8,4),(156,25,12),(219,27,14),(27,1,2),(101,1,0),(74,155,176),(217,276,181),(184,16,0),(164,7,26),(160,59,182),(239,128,319),(222,23,17),(237,23,0),(224,209,172),(240,0,171),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(116,3,9),(207,20,22),(228,17,8),(130,15,9),(185,0,14),(158,31,17),(220,18,2),(64,1,0),(104,8,0),(75,31,53),(217,205,111),(192,2,76),(167,66,7),(160,10,145),(239,50,240),(221,127,105),(238,33,61),(224,62,19),(240,0,172),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(110,6,1),(201,11,18),(231,16,8),(146,3,1),(170,1,11),(150,40,26),(215,12,0),(40,4,5),(92,5,2),(75,47,136),(217,98,12),(192,28,112),(167,35,121),(160,308,155),(239,182,38),(221,86,77),(238,78,6),(224,136,112),(240,0,173),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(117,0,6),(199,22,11),(233,15,11),(148,0,1),(171,2,8),(149,29,18),(212,29,15),(33,3,2),(80,2,3),(74,112,125),(217,27,269),(184,4,24),(164,5,28),(160,228,130),(239,218,81),(222,24,26),(237,3,16),(224,17,241),(240,0,174),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(116,6,9),(207,21,12),(228,14,10),(130,5,8),(185,16,11),(158,31,19),(220,15,2),(64,2,3),(104,1,6),(75,43,65),(217,124,43),(192,44,4),(167,129,91),(160,70,305),(239,44,258),(221,13,29),(238,96,28),(224,206,174),(240,0,175),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 :=
  forall_append (checkRows_sound orbitTable_ok rows_ok_0.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_1.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_2.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_3.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_4.down) (checkRows_sound orbitTable_ok rows_ok_5.down)))))

end A249609CertH3

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 :=
  A249609CertH3.all_rows
