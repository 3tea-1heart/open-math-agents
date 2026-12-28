import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-!
# Shared-orbit binary long-division parity certificate for `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3`

Verifies all 154 column-23 residue rows in `H3` via folded `2^22`-bit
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
private def orb13 : Orbit := (550905634125, 147469933222, [
  (415800,42535526722,1), (908161,375959397344,0), (2363461,192324185969,1), (4365900,147469933222,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (550905634125, 387590916247, [
  (1966561,314005699769,0), (4365900,387590916247,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (550905634125, 175951592039, [
  (1455300,543222014789,0), (2195219,476532311482,1), (3026819,266663498482,0), (4365900,175951592039,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (550905634125, 212307654089, [
  (1458119,521047634257,0), (4365900,212307654089,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (550905634125, 180042874777, [
  (623700,22641265027,1), (831600,521079695902,1), (1455300,363678086152,1), (2732821,54312475979,1), (4188121,421582898729,0), (4365900,180042874777,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (550905634125, 309504473039, [
  (2478719,375952890232,0), (2894519,271018483732,1), (2910600,493139684414,0), (4365900,309504473039,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (550905634125, 263923369394, [
  (811739,56612037247,0), (4365900,263923369394,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (550905634125, 406230406732, [
  (2737681,276116252789,1), (3742200,12726382357,1), (3950100,511164813232,1), (4192981,92481041414,1), (4365900,406230406732,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (550905634125, 20924255729, [
  (990479,349472539027,1), (1406279,244538132527,0), (1455300,388194678479,0), (4365900,20924255729,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (550905634125, 521970147614, [
  (510419,421741791082,0), (870779,147163427407,0), (1164240,485243105339,1), (2231460,130215030014,1), (2298359,521429477257,0), (2506259,468962274007,1),
  (2619540,301607893964,1), (4365900,521970147614,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (550905634125, 516814158472, [
  (208861,509512278344,1), (4365900,516814158472,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (550905634125, 526407261607, [
  (1433581,192645702164,1), (4365900,526407261607,1)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (550905634125, 462719305964, [
  (40619,369245291257,1), (4365900,462719305964,1)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (550905634125, 318302004089, [
  (1247519,193768682257,1), (4365900,318302004089,1)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (550905634125, 158935965719, [
  (736139,546158463847,1), (1455300,526206388469,0), (1775639,283822447597,1), (4365900,158935965719,1)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (550905634125, 414170360519, [
  (2456039,64077726247,0), (4365900,414170360519,0)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (550905634125, 248706113879, [
  (971579,428212515727,0), (1179479,375745312477,1), (2910600,432341325254,0), (4297979,139642897852,0), (4365900,248706113879,1)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (550905634125, 179803432882, [
  (207900,127336229632,0), (623700,22401823132,0), (753181,162225323714,0), (2208481,529495746464,1), (4365900,179803432882,0)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (550905634125, 304724127854, [
  (839279,301982461777,0), (1455300,121088916479,1), (1670879,92113648777,1), (1878779,39646445527,1), (2910600,488359339229,1), (4365900,304724127854,0)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (550905634125, 404888788604, [
  (272279,255632975902,0), (4365900,404888788604,0)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (550905634125, 280462021139, [
  (463799,244887913882,0), (679140,304946715989,1), (2910600,464097232514,0), (3194219,473994701407,0), (3298680,84584462339,0), (3457559,40265821207,0),
  (4025819,264125888407,0), (4365900,280462021139,0)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (550905634125, 267646788097, [
  (207900,215179584847,0), (831600,57777975097,0), (1059361,108853635344,0), (2514661,476124058094,1), (4365900,267646788097,0)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (550905634125, 330699809894, [
  (2910600,514335021269,1), (3136439,269798934247,1), (3760139,112397324497,0), (4175939,7462917997,0), (4365900,330699809894,1)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (550905634125, 478087465852, [
  (1201921,449035435379,1), (4365900,478087465852,0)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (550905634125, 247229259269, [
  (698339,400241111497,0), (4365900,247229259269,0)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (550905634125, 136253580382, [
  (1247400,372355995007,1), (2340781,112142993339,0), (4365900,136253580382,1)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (550905634125, 317215232407, [
  (207900,264748029157,0), (471240,381924783082,0), (774781,430709012264,1), (831600,107346419407,0), (1427580,140575648132,1), (1635480,88108444882,1),
  (2051280,534079672507,1), (2618161,418466664839,0), (2909221,271558495739,1), (3685381,63438589514,1), (4073461,234831453464,0), (4365900,317215232407,1)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (550905634125, 496107526214, [
  (1514819,516900029257,0), (4365900,496107526214,1)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (550905634125, 13356259139, [
  (520499,144930633382,1), (2835119,478971827407,0), (3298680,368384334464,0), (3306359,543681378082,0), (3458819,321570217657,1), (3589740,221476165364,0),
  (4365900,13356259139,1)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (550905634125, 91269885472, [
  (2250061,209018296094,1), (4365900,91269885472,0)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (550905634125, 245303135227, [
  (207900,192835931977,1), (748321,332176664504,1), (2203621,148541453129,1), (4365900,245303135227,1)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (550905634125, 347238461639, [
  (388080,518631325589,0), (529319,509249343907,0), (584759,127987666957,0), (679140,371723156489,1), (737219,456782140657,1), (1416359,469024488082,1),
  (1776719,194446124407,0), (2372699,227675353132,0), (2910600,530873673014,1), (2996399,70273743382,1), (3589740,4452733739,0), (4365900,347238461639,1)
])

set_option maxRecDepth 4096 in
private def orb45 : Orbit := (550905634125, 359265287219, [
  (1455300,175630075844,1), (2720639,480833685097,0), (2910600,542900498594,1), (2928539,428366481847,0), (3136439,375899278597,0), (4365900,359265287219,1)
])

set_option maxRecDepth 4096 in
private def orb46 : Orbit := (550905634125, 398953105004, [
  (328979,150530360977,0), (536879,98063157727,0), (744779,45595954477,0), (1455300,215317893629,1), (2910600,31682682254,1), (4365900,398953105004,0)
])

set_option maxRecDepth 4096 in
private def orb47 : Orbit := (550905634125, 463084854382, [
  (207900,410617651132,1), (623700,305683244632,1), (696481,446025195839,1), (831600,253216041382,0), (2151781,262389984464,0), (4365900,463084854382,1)
])

set_option maxRecDepth 4096 in
private def orb48 : Orbit := (550905634125, 479020216132, [
  (481201,80132699639,0), (1483020,472024589032,0), (1690920,419557385782,1), (1936501,447403122389,1), (2324581,67890352214,1), (2522520,209688572782,1),
  (3391801,263767911014,1), (4365900,479020216132,0)
])

set_option maxRecDepth 4096 in
private def orb49 : Orbit := (550905634125, 7903024972, [
  (2420161,459429947969,0), (4365900,7903024972,0)
])

set_option maxRecDepth 4096 in
private def orb50 : Orbit := (550905634125, 140368926232, [
  (412981,342892693289,1), (4365900,140368926232,1)
])

set_option maxRecDepth 4096 in
private def orb51 : Orbit := (550905634125, 354806458229, [
  (1455300,171171246854,1), (2634779,245160273277,1), (2842679,192693070027,0), (2910600,538441669604,1), (3050579,140225866777,0), (4365900,354806458229,1)
])

set_option maxRecDepth 4096 in
private def orb52 : Orbit := (550905634125, 45366552839, [
  (324119,148903775632,0), (4365900,45366552839,1)
])

set_option maxRecDepth 4096 in
private def orb53 : Orbit := (550905634125, 197146928894, [
  (3476639,404596096747,1), (4365900,197146928894,1)
])

set_option maxRecDepth 4096 in
private def orb54 : Orbit := (550905634125, 69340993102, [
  (634921,348870774629,1), (4365900,69340993102,0)
])

set_option maxRecDepth 4096 in
private def orb55 : Orbit := (550905634125, 371500568354, [
  (45479,32699207152,1), (4365900,371500568354,1)
])

set_option maxRecDepth 4096 in
private def orb56 : Orbit := (550905634125, 181929673379, [
  (1455300,549200096129,1), (1973279,118075351852,0), (3428579,301710563227,1), (4365900,181929673379,1)
])

set_option maxRecDepth 4096 in
private def orb57 : Orbit := (550905634125, 41033786482, [
  (583081,226033922414,1), (4365900,41033786482,0)
])

set_option maxRecDepth 4096 in
private def orb58 : Orbit := (550905634125, 183536277382, [
  (2113981,512801636339,0), (4365900,183536277382,1)
])

set_option maxRecDepth 4096 in
private def orb59 : Orbit := (550905634125, 358661371372, [
  (152161,213841039019,0), (207900,306194168122,0), (623700,201259761622,1), (1607461,30205827644,1), (4365900,358661371372,0)
])

set_option maxRecDepth 4096 in
private def orb60 : Orbit := (550905634125, 303713132257, [
  (809881,429331085714,0), (4365900,303713132257,1)
])

set_option maxRecDepth 4096 in
private def orb61 : Orbit := (550905634125, 550213855957, [
  (530341,30050369264,0), (623700,392812246207,1), (984060,118233882532,1), (2373721,17808021839,1), (2664781,421805486864,0), (2827440,387565525882,0),
  (4365900,550213855957,1)
])

set_option maxRecDepth 4096 in
private def orb62 : Orbit := (550905634125, 169659619972, [
  (265561,409347617594,0), (4365900,169659619972,1)
])

set_option maxRecDepth 4096 in
private def orb63 : Orbit := (550905634125, 492150151027, [
  (1542121,321418237979,1), (4365900,492150151027,1)
])

set_option maxRecDepth 4096 in
private def orb64 : Orbit := (550905634125, 347151767497, [
  (322261,464252690894,1), (4365900,347151767497,1)
])

set_option maxRecDepth 4096 in
private def orb65 : Orbit := (550905634125, 465729545504, [
  (1455300,282094334129,1), (2653679,243955163602,1), (2861579,191487960352,1), (4365900,465729545504,1)
])

set_option maxRecDepth 4096 in
private def orb66 : Orbit := (550905634125, 358947709732, [
  (2964481,426363243914,0), (4365900,358947709732,1)
])

set_option maxRecDepth 4096 in
private def orb67 : Orbit := (550905634125, 512719506757, [
  (56581,34502131964,0), (207900,460252303507,1), (415800,407785100257,0), (623700,355317897007,1), (831600,302850693757,1), (1123801,230379690764,1),
  (1511881,401772554714,0), (1802941,254864385614,0), (2370060,465499023832,0), (2522520,243387863407,1), (2579101,46744479389,0), (2730420,190920660157,1),
  (2967181,218137343339,1), (3146220,85986253657,1), (3562020,531957481282,0), (4034401,414014902139,1), (4365900,512719506757,1)
])

set_option maxRecDepth 4096 in
private def orb68 : Orbit := (550905634125, 426041727719, [
  (1095239,517228918972,0), (4365900,426041727719,0)
])

set_option maxRecDepth 4096 in
private def orb69 : Orbit := (550905634125, 41369588872, [
  (831600,382406409997,1), (908161,347393920019,1), (1039500,329939206747,0), (2363461,163758708644,0), (3818761,531029131394,0), (4365900,41369588872,0)
])

set_option maxRecDepth 4096 in
private def orb70 : Orbit := (550905634125, 415647215129, [
  (1066079,511786756477,0), (4365900,415647215129,0)
])

set_option maxRecDepth 4096 in
private def orb71 : Orbit := (550905634125, 443057354039, [
  (2138519,241155727732,1), (4365900,443057354039,0)
])

set_option maxRecDepth 4096 in
private def orb72 : Orbit := (550905634125, 14988572129, [
  (1047179,196465086352,1), (1455300,382258994879,1), (1462979,91530679852,1), (1670879,39063476602,1), (4365900,14988572129,0)
])

set_option maxRecDepth 4096 in
private def orb73 : Orbit := (550905634125, 87700696229, [
  (1455300,454971118979,0), (2691479,384727181527,1), (3730979,122391165277,0), (4365900,87700696229,1)
])

set_option maxRecDepth 4096 in
private def orb74 : Orbit := (550905634125, 25704600914, [
  (2422019,475910170732,0), (4365900,25704600914,1)
])

set_option maxRecDepth 4096 in
private def orb75 : Orbit := (550905634125, 11978332589, [
  (3215819,264725645257,0), (4365900,11978332589,1)
])

set_option maxRecDepth 4096 in
private def orb76 : Orbit := (550905634125, 288030017729, [
  (310079,223592727277,1), (1349579,512162345152,0), (1455300,104394806354,1), (4365900,288030017729,0)
])

set_option maxRecDepth 4096 in
private def orb77 : Orbit := (550905634125, 485089544782, [
  (207900,432622341532,1), (415800,380155138282,1), (850381,297156131264,0), (2305681,113520919889,1), (3760981,480791342639,0), (3950100,39118317157,0),
  (4365900,485089544782,0)
])

set_option maxRecDepth 4096 in
private def orb78 : Orbit := (550905634125, 309182956844, [
  (925139,322084103722,1), (1548839,164682493972,1), (2172539,7280884222,0), (4365900,309182956844,0)
])

set_option maxRecDepth 4096 in
private def orb79 : Orbit := (550905634125, 113676378269, [
  (414839,69676992997,1), (4365900,113676378269,1)
])

set_option maxRecDepth 4096 in
private def orb80 : Orbit := (550905634125, 168055012964, [
  (226919,460044923257,1), (642719,355110516757,1), (1067220,363932571764,1), (2181179,517758846832,1), (2522520,180297360389,0), (2541539,243180483157,1),
  (2749439,190713279907,0), (2910600,351690224339,0), (3201660,204782055239,0), (4365900,168055012964,0)
])

set_option maxRecDepth 4096 in
private def orb81 : Orbit := (8263584511875, 3566993508461, [
  (23461,6353724993997,1), (438480,2218233838511,0), (1232161,727829632372,0), (1505700,3736284919211,0), (1534561,1010799983497,0), (1789200,6215515807961,1),
  (1825261,389952891247,0), (1931461,7377788418997,0), (2268000,3640095046586,0), (2385061,7981887087247,0), (2551500,6119325935336,1), (2706480,4087766792261,1),
  (2989980,2614848566636,0), (4199461,4290414947122,1), (4199580,1384357853261,1), (4256280,4251493499636,0), (4350661,8204406095497,0), (4559461,3771840881497,1),
  (4624200,3342780894836,1), (4823280,1305657048386,0), (5386500,3246591022211,0), (5656021,6054591821197,1), (5670000,5725821910961,0), (5737921,5554874545447,1),
  (6506521,1528517864947,0), (6751080,3936690280136,0), (7155421,6993575029822,1), (7185661,2458936269247,1), (7778761,3558204660622,0), (7924021,6560081180572,1),
  (8036161,1525725144247,1), (8244961,1404595327747,0), (8285580,4923573388886,1), (8491021,3542698543072,0), (8569080,4169227729511,1), (8788500,5332317886586,1),
  (8943480,3300758743511,0), (9302580,5770450140761,1), (9423421,313338726697,0), (9453661,6198002176747,1), (10719961,1566993813997,0), (10861200,2555772846086,1),
  (10871161,5121698679247,0), (11778480,6176604360386,1), (12061980,2907254719136,0), (12288661,3686108898622,1), (12845700,7694655441086,0), (12988080,3149682231386,1),
  (13139161,2034325207372,1), (13412700,2952387574211,0), (13441561,161577859747,1), (13877521,2542607287447,1), (13999680,8154695937386,1), (14329980,7291791654761,0),
  (14444521,4195946330572,0), (14896980,5783100336011,1), (15407161,2899100849872,0), (15615961,2418684750247,0), (16106461,4519051672747,1), (16106580,2756178207011,1),
  (16227421,1111234238572,1), (16531200,2558883549836,1), (16560061,7638154322872,1), (16834680,8156251289261,1), (17293500,2462693677211,0), (17523961,3442748175247,1),
  (17731980,6503228254136,0), (17860500,1672574924711,1), (18268261,4144572317497,1), (18734461,1631676701497,0), (19092661,891141579247,0), (19565280,8068327000886,0),
  (19791961,355374703372,1), (20192580,5576821176386,0), (20245561,4552336202872,0), (20283480,1151262452261,0), (21330421,1619834301697,0), (21569461,5586936519622,0),
  (22060080,7753523781386,1), (22484700,3244793726711,1), (22504680,255063764261,0), (22513561,2183535297247,0), (23027580,1266941130761,1), (23516521,2625040936822,0),
  (23530500,1675685628461,1), (23628661,5854269412372,0), (24165421,1263658722322,1), (24195661,3555459341122,0), (24221761,4797820104997,1), (24328080,1359472223261,1),
  (24367021,1332543528697,1), (24752700,7629330662336,1), (25235280,8071437704636,1), (25745461,7475775587122,0), (25784521,256240031197,0), (25798500,7138081413461,1),
  (26082000,6024449470961,0), (26146080,873437106386,1), (26236980,6867180592886,0), (26489761,7099740879997,1), (26803980,5717775557261,1), (27162961,4962326957122,0),
  (27283921,476650673572,1), (27446580,965968198886,0), (27522961,132317493997,0), (27907261,3508433400622,0), (28052521,5432451071197,0), (28164661,1475953884247,1),
  (28373461,1714110350872,1), (28701421,6226786555447,1), (28741680,7731640227386,1), (28981080,1952851307636,0), (29324761,2432129903122,0), (29470021,6871151555572,0),
  (29582161,399650386747,0), (29790961,5308528533997,0), (29922480,5324271532886,0), (30149161,7801569959872,1), (30281580,3841813815761,0), (30565080,572464174511,0),
  (30848580,7363130460761,1), (31293180,2020388142386,0), (31532580,5942328867011,0), (31752000,6746132740961,0), (31860180,7338136203011,0), (32058961,6173304176497,0),
  (32383080,86429057636,0), (32625961,4952352954622,1), (33116461,7771292443372,1), (33267661,7014561911122,1), (33683580,178960150136,0), (34087921,5585981582947,0),
  (34326961,5960220969622,0), (34420561,3849317155372,0), (34675200,4940127270461,1), (34934580,4435192900136,0), (35154000,5957569340336,0), (35501580,7956509545136,1),
  (35535661,334325607997,0), (36072421,7600162261072,0), (36102661,2706237217372,0), (36518580,3054805767011,0), (36802080,8049040637636,1), (37246680,7017733716761,1),
  (37255561,4211714142247,0), (37705500,605603538461,1), (37813680,479034434261,1), (38143980,8239000946636,1), (38272500,5564065315961,0), (38396761,1579797075622,0),
  (39070080,4169993061386,0), (39429961,1798099352122,0), (40526521,2284418876197,1), (40544280,7576835808386,0), (41171580,3648184851386,1), (41337961,3540735343372,0),
  (41458921,6600071005447,0), (41545980,7091151262886,0), (41674500,4056929349086,0), (41829480,4899660471011,0), (42056161,5515202703622,0), (42082261,3164700636247,1),
  (42876421,4805194941697,0), (43180200,8178369874211,0), (43483680,6230725668011,0), (43767180,446372044886,0), (44290080,3254680827011,1), (44664480,6697647238511,1),
  (44947980,4506156446636,0), (45023461,1173489789622,1), (45023580,6293048370761,1), (45174661,4728194654872,1), (45590580,2987925636386,0), (45873961,240278664622,1),
  (45994921,4018186892947,0), (46015200,6024207527336,0), (46298700,7784865849836,0), (46497780,1795592889011,1), (46561921,2437949387947,1), (47185261,3673300699372,1),
  (47499480,7058488873511,1), (47628000,4383553242836,1), (47782980,6304143214136,1), (47979421,7469512703572,0), (48566700,312955442336,0), (48708961,3836252199622,1),
  (48709080,2594421612011,1), (48829921,6177015295447,1), (49332780,2515720807136,1), (49417200,7391361825461,1), (49896000,5534513630336,0), (50126461,2400662418997,1),
  (50165521,7037574206197,1), (50243580,3581304720761,0), (50303761,2886292650622,0), (50617980,6664984849136,0), (50976961,748878727747,0), (51016021,6104363081197,1),
  (51128161,4662869876122,1), (51685200,8183035929836,0), (51884280,5427339517136,0), (51948421,5390007246697,0), (52187461,3608528934622,0), (52272180,5840332347386,1),
  (52555680,1493123856761,0), (53078580,3582860072636,1), (53604961,2891511720247,1), (54019980,5517135165386,0), (55107180,6919746548636,1), (55512961,1400571163372,1),
  (55552021,1726047553072,1), (55633921,1226330277322,0), (56004480,4188864664136,1), (56079961,3053910206497,0), (56119021,6612963144322,0), (56257261,1743109022497,0),
  (56571480,3398745911636,0), (57081661,6393976512997,1), (57384061,928366334122,1), (57820021,2231536912447,1), (57837780,2879673145886,0), (58140961,5339635571497,0),
  (58748580,3945257059511,0), (59092261,3901937424997,1), (59916661,6756373499872,1), (60332580,2564869926386,1), (60473700,966203229836,0), (61239780,4246827444011,1),
  (61920061,6610066733497,1), (61957980,4874774841011,0), (62033461,2270012861497,1), (62086500,6151988324711,0), (62150580,5312411357636,0), (63035161,5969365451122,0),
  (63592200,572699205461,0), (64301461,8164796467747,0), (64340521,8130986574322,1), (64422421,2241975051697,1), (65303161,6834141093622,1), (65488500,3566993508461,1)
])

set_option maxRecDepth 4096 in
private def orb82 : Orbit := (8263584511875, 5079071504272, [
  (567000,3858120282397,1), (1435439,1191521542286,0), (2002439,7946414735411,0), (2268000,4865988297397,1), (4655700,2826265285147,1), (4837439,402958141661,1),
  (5103000,557663603647,0), (5953500,5732319291772,1), (7388939,3314576851661,0), (8908200,3908790190147,0), (8982839,5867980743161,0), (9758700,5490583047022,1),
  (10790939,11009469161,1), (13058939,2958401272286,0), (13324500,279255618022,0), (13342439,766910480411,0), (13909439,7881089956661,1), (15219839,5080972694411,1),
  (15786839,1775849960036,0), (16562700,899184312022,1), (18054839,2926810347536,0), (18338339,4687468670036,1), (19397700,2339440148272,1), (19579439,8243486943536,0),
  (21173339,2533306323161,0), (21546000,1797279048022,0), (21740339,1383901287536,1), (25351200,1555542803272,1), (26082000,4245402899272,1), (28367939,1745226809786,1),
  (29887200,4362952937647,0), (30334500,6046500370522,1), (33647339,959290225661,0), (36872939,7139187112286,0), (37138500,6125823316147,0), (37258200,706320679522,0),
  (38108700,5880976367647,1), (38750339,5345382513161,1), (39317339,3118118628161,1), (39406500,164159579272,1), (39600839,2363772968786,1), (40274939,2398474597286,1),
  (40376700,8182897142647,0), (41794200,4591589663272,1), (43393439,2004970572911,1), (43676939,5562060311036,0), (43942500,4049428563022,0), (44703839,641998443161,0),
  (44987339,4558374464411,0), (45270839,8115464202536,0), (46228439,5958675039161,1), (46511939,1611466548536,0), (46777500,1537535284897,1), (48195000,3694808335522,0),
  (49045500,1324452078022,1), (49896000,750527236147,0), (50582700,2732944172647,1), (50657339,1327908620036,1), (52283700,2662953338272,1), (52850700,5034864947647,0),
  (53581500,7006152477397,0), (54342839,3377862391286,0), (54733439,2370478263536,0), (55583939,4778162966036,0), (56536200,1949046827647,1), (58684500,1406885727397,1),
  (62489700,6195157446397,1), (65488500,5079071504272,1)
])

set_option maxRecDepth 4096 in
private def orb83 : Orbit := (14874452121375, 5782276862069, [
  (934621,12619016425738,1), (9791161,12414394333063,0), (15404461,13122701576938,1), (32244361,373171187188,1), (39293100,824126154944,1), (71600760,1044488408594,0),
  (117879300,5782276862069,1)
])

set_option maxRecDepth 4096 in
private def orb84 : Orbit := (14874452121375, 2170784670238, [
  (15553739,5101157168969,1), (65885387,11676304196789,1), (116217035,11010049521584,1), (117879300,2170784670238,1)
])

set_option maxRecDepth 4096 in
private def orb85 : Orbit := (14874452121375, 8108807058613, [
  (1265339,2847452302094,0), (8250779,12543391462694,0), (47543879,7585240755569,0), (79851539,7805603009219,0), (86836979,2627090048444,1), (89812800,4567270839238,0),
  (98669340,4362648746563,0), (104282640,5070955990438,1), (106652700,6692192570863,0), (109895940,5779263234313,0), (117879300,8108807058613,1)
])

set_option maxRecDepth 4096 in
private def orb86 : Orbit := (14874452121375, 11250510008383, [
  (7502220,3744701817733,0), (13115520,4453009061608,0), (19658819,10965464173679,1), (21405179,13389448963829,0), (22453200,14083738983883,0), (29955420,6577930793233,1),
  (35942940,8325088661458,1), (38188260,14558192407558,0), (42910560,1460129881933,0), (43801560,392047530058,1), (47475839,4952722681229,0), (50095379,8588699866454,0),
  (55028160,1808662017808,1), (58951919,6007313466554,0), (81529859,7597069725029,0), (86768939,14869024095479,0), (89388479,3630549159329,0), (117879300,11250510008383,1)
])

set_option maxRecDepth 4096 in
private def orb87 : Orbit := (14874452121375, 9105549515924, [
  (19538701,14482801391473,1), (35800380,14173881349874,0), (82906621,6943264284448,0), (117879300,9105549515924,0)
])

set_option maxRecDepth 4096 in
private def orb88 : Orbit := (14874452121375, 5403463654604, [
  (13222440,8882039230079,1), (22282981,9738716873608,0), (26007361,3786687430633,1), (27896281,10447024117483,0), (39293100,445312947479,1), (50349481,13280253092983,0),
  (57691321,7454144937808,1), (78586200,10361614361729,0), (81205740,13997591546954,1), (90062280,11416205147054,0), (92262121,10635906049183,0), (117879300,5403463654604,1)
])

set_option maxRecDepth 4096 in
private def orb89 : Orbit := (14874452121375, 14624622323249, [
  (23541721,2122420040848,1), (29155021,2830727284723,0), (39293100,9666471616124,0), (42785820,14514441196424,0), (82078920,9556290489299,0), (86909641,9457335055198,1),
  (98136241,10873949542948,0), (117879300,14624622323249,0)
])

set_option maxRecDepth 4096 in
private def orb90 : Orbit := (14874452121375, 1875853218808, [
  (3118619,10685003123579,1), (31808819,5884254026204,0), (40665359,3302867626304,1), (51624540,9901086721633,0), (88921800,14276851472683,1), (117879300,1875853218808,0)
])

set_option maxRecDepth 4096 in
private def orb91 : Orbit := (14874452121375, 6453380089094, [
  (45353401,3595549201813,1), (46278540,11191168542569,1), (62193301,5720470933438,0), (70176661,8050014757738,1), (79033201,7845392665063,0), (117879300,6453380089094,0)
])

set_option maxRecDepth 4096 in
private def orb92 : Orbit := (14874452121375, 2496251974708, [
  (9559739,12645368626829,1), (10852380,2874015838108,0), (12580920,11214052560433,0), (16839900,4621173706333,0), (20162639,12487967017079,1), (40994219,11653738485404,1),
  (46233299,4051240734479,0), (52765020,229668794308,0), (103096668,8986864384423,0), (117879300,2496251974708,1)
])

set_option maxRecDepth 4096 in
private def orb93 : Orbit := (14874452121375, 7041251452573, [
  (28066500,10582787671948,0), (45768359,11469435509624,0), (49261079,1442952968549,0), (76964580,2539565413723,0), (88554179,11359254382799,0), (117879300,7041251452573,0)
])

set_option maxRecDepth 4096 in
private def orb94 : Orbit := (14874452121375, 13272399403124, [
  (50331648,14558852343344,0), (55690621,11117642074723,0), (106022269,8143813896913,1), (117879300,13272399403124,1)
])

set_option maxRecDepth 4096 in
private def orb95 : Orbit := (14874452121375, 11862271769594, [
  (25780561,2095194569113,1), (46278540,1725608101694,0), (68316901,6140415939688,1), (117879300,11862271769594,0)
])

set_option maxRecDepth 4096 in
private def orb96 : Orbit := (14874452121375, 13926897300808, [
  (6504300,13567122192808,0), (23956679,12615319228604,0), (35432759,13669910013929,1), (58010699,385214151029,1), (65631060,14086547504983,0), (65869319,11293145706704,0),
  (69355440,8134518062008,0), (71244360,14794854748858,0), (74725859,8711759306804,0), (74968740,8842825305883,0), (76472219,11135744096954,1), (82845180,2375867739583,1),
  (86195340,10259439793633,1), (97303799,10301515565279,1), (99310860,3461938846858,1), (102542879,2699017814354,0), (105298380,5209096715083,1), (107543700,11442200461183,0),
  (117879300,13926897300808,0)
])

set_option maxRecDepth 4096 in
private def orb97 : Orbit := (14874452121375, 13977290701558, [
  (5613300,14685597945433,1), (12219779,8107909494854,0), (16839900,1227760311808,1), (23344200,867985203808,1), (25442219,11586485070329,1), (34570800,2284599691558,0),
  (54132419,6785735972954,0), (85566899,5794105831529,1), (90805979,13066060201979,0), (93425519,1827585265829,1), (93697560,2804025003733,1), (99310860,3512332247608,0),
  (99685080,4551182871958,1), (104028419,1670183656079,1), (117879300,13977290701558,1)
])

set_option maxRecDepth 4096 in
private def orb98 : Orbit := (14874452121375, 9216566584948, [
  (17191559,6962025775874,0), (28066500,12758102804323,1), (54511380,1881651570598,1), (56484659,2003875068749,1), (59977379,6851844649049,0), (93804480,6839802277723,1),
  (99270479,1893693941924,0), (117879300,9216566584948,0)
])

set_option maxRecDepth 4096 in
private def orb99 : Orbit := (14874452121375, 4771395219313, [
  (50331648,8284690855828,0), (54506639,8486722702319,0), (104838287,2441122475639,0), (117879300,4771395219313,0)
])

set_option maxRecDepth 4096 in
private def orb100 : Orbit := (14874452121375, 2454616042124, [
  (3492720,7302585622424,0), (11385241,5571443930698,1), (33838441,8404672906198,0), (39293100,12370917456374,0), (39451741,9112980150073,1), (42785820,2344434915299,0),
  (65896621,13110981037723,0), (77123221,14527595525473,1), (82078920,12260736329549,0), (82736521,361450647973,1), (117879300,2454616042124,0)
])

set_option maxRecDepth 4096 in
private def orb101 : Orbit := (14874452121375, 373385181569, [
  (22877521,7333308613738,0), (32307660,593747435219,0), (37347361,7836993764938,0), (87679009,11938212410203,0), (117879300,373385181569,0)
])

set_option maxRecDepth 4096 in
private def orb102 : Orbit := (14874452121375, 9761042838808, [
  (38199719,317960735954,0), (52515540,1843741868383,1), (59031299,14358184325654,1), (64270379,6755686574729,1), (65631060,9920693042983,1), (66889919,10391663759954,1),
  (71618580,11667850911208,0), (84199500,5511199375558,0), (96317100,5859731511433,1), (101930400,6568038755308,1), (106183019,5433513052829,1), (115039559,2852126652929,0),
  (117879300,9761042838808,0)
])

set_option maxRecDepth 4096 in
private def orb103 : Orbit := (14874452121375, 6060543829124, [
  (50331648,12755888449844,0), (53139121,5014441317223,1), (58752421,5722748561098,0), (78586200,11018694536249,0), (117879300,6060543829124,0)
])

set_option maxRecDepth 4096 in
private def orb104 : Orbit := (14874452121375, 10812355335104, [
  (2619540,14448332520329,0), (17179981,1628178986233,0), (26517661,11258908908508,0), (35748421,12093137440183,0), (39633181,4461407961733,1), (40007401,5500258586083,1),
  (41361721,12801444684058,1), (50769180,6908795413304,0), (52515540,9332780203454,0), (52588321,14218059171808,1), (53479321,13149976819933,0), (58201621,51914294308,1),
  (73347120,8498551671779,0), (78586200,896053920854,1), (91808640,4374629496329,1), (117879300,10812355335104,1)
])

set_option maxRecDepth 4096 in
private def orb105 : Orbit := (14874452121375, 1126272565063, [
  (2370060,2747509145488,0), (52701708,5222140799878,1), (65222939,13895614382819,1), (97530599,14115976636469,0), (117879300,1126272565063,0)
])

set_option maxRecDepth 4096 in
private def orb106 : Orbit := (14874452121375, 8137958893079, [
  (1802941,9915093776233,0), (7416241,10623401020108,1), (13403761,12370558888333,0), (18642841,12040015507858,0), (22367221,6087986064883,1), (29869441,13456629995608,0),
  (31434480,7146328751654,1), (36673560,14418283122104,1), (39293100,3179808185954,0), (43715581,7270746732433,0), (48149640,598421786054,1), (48437881,9047136328183,1),
  (49328881,7979053976308,1), (49896000,3022406576204,1), (54942181,8687361220183,0), (60555481,9395668464058,1), (66168781,10103975707933,0), (75966660,9460132414979,1),
  (78586200,13096109600204,1), (115259760,4501981707854,1), (117879300,8137958893079,0)
])

set_option maxRecDepth 4096 in
private def orb107 : Orbit := (14874452121375, 10007031462674, [
  (50331648,4983110775644,1), (78313921,8460665573698,0), (117879300,10007031462674,0)
])

set_option maxRecDepth 4096 in
private def orb108 : Orbit := (14874452121375, 14346355356194, [
  (10630321,4337700902488,1), (16243621,5046008146363,1), (25100161,4841386053688,0), (27470221,6462622634113,1), (32307660,14566717609844,1), (71600760,9608566902719,1),
  (117879300,14346355356194,1)
])

set_option maxRecDepth 4096 in
private def orb109 : Orbit := (14874452121375, 9497939515633, [
  (4349819,4655090546429,1), (15735060,9972392939308,1), (26927759,6244846804904,1), (43642919,14571391960679,0), (86088420,11908432739233,0), (102928320,14033354470858,1),
  (106652700,8081325027883,1), (110753039,3600499761104,0), (113372579,7236476946329,0), (114529140,1614367461583,1), (117879300,9497939515633,1)
])

set_option maxRecDepth 4096 in
private def orb110 : Orbit := (14874452121375, 13723140376499, [
  (67921,3530635628473,0), (3492720,3696657835424,0), (28134421,7072171847848,1), (33747721,7780479091723,0), (39293100,8764989669374,0), (42785820,13612959249674,1),
  (63435841,10865550642823,1), (69049141,11573857886698,0), (74662441,12282165130573,0), (82078920,8654808542549,0), (117879300,13723140376499,0)
])

set_option maxRecDepth 4096 in
private def orb111 : Orbit := (14874452121375, 6304945601354, [
  (13222440,9783521176829,0), (28916881,12672732650608,0), (38254561,7429010451508,1), (39293100,1346794894229,1), (40143481,14089347138358,0), (45756781,14797654382233,0),
  (51370081,631509504733,0), (69938521,11096467958683,0), (78586200,11263096308479,0), (90062280,12317687093804,1), (117879300,6304945601354,0)
])

set_option maxRecDepth 4096 in
private def orb112 : Orbit := (14874452121375, 7863507722624, [
  (39293100,2905357015499,1), (39962041,11411479150948,1), (42785820,7753326595799,1), (60793621,14701172794723,0), (66406921,535027917223,0), (72020221,1243335161098,0),
  (78586200,12821658429749,1), (117879300,7863507722624,0)
])

set_option maxRecDepth 4096 in
private def orb113 : Orbit := (14874452121375, 4012694574688, [
  (2370060,5633931155113,1), (7983360,6342238398988,0), (11226600,5429309062438,0), (25578299,8256343982594,0), (64871399,3298193275469,0), (71856839,12994132436069,0),
  (97796160,2800702179613,0), (104164499,13214494689719,1), (111149939,8035981728944,1), (117879300,4012694574688,1)
])

set_option maxRecDepth 4096 in
private def orb114 : Orbit := (14874452121375, 2875396990573, [
  (5613300,3583704234448,0), (22453200,5708625966073,0), (50281679,541471021799,1), (89574779,10457772436049,1), (101039400,750475258948,1), (117879300,2875396990573,0)
])

set_option maxRecDepth 4096 in
private def orb115 : Orbit := (14874452121375, 555147356563, [
  (27971039,2176349075069,0), (60278699,2396711328719,0), (75342960,11384378107363,1), (89812800,11888063258563,0), (106557239,7134499782194,1), (117879300,555147356563,0)
])

set_option maxRecDepth 4096 in
private def orb116 : Orbit := (24350029028325, 252426118976, [
  (45241,7579605748777,1), (152161,4597969541227,0), (249480,21123879571826,0), (294721,622454597827,1), (401641,21990847418602,0), (544201,18015332475202,1),
  (651121,15033696267652,1), (793681,11058181324252,0), (1150081,1119393965752,0), (1399561,18512271843127,1), (1542121,14536756899727,1), (1746360,252426118976,0)
])

set_option maxRecDepth 4096 in
private def orb117 : Orbit := (24350029028325, 19969698764077, [
  (142560,15994183820677,1), (249480,13012547613127,0), (392040,9037032669727,1), (709679,12186827698076,1), (891000,19472759396152,1), (959159,8708252122601,0),
  (997920,16491123188602,0), (1140480,12515608245202,1), (1389960,5558457094252,0), (1639440,22951334971627,1), (1746360,19969698764077,1)
])

set_option maxRecDepth 4096 in
private def orb118 : Orbit := (24350029028325, 3674801545477, [
  (22799,13039284953726,1), (356400,18086043215302,0), (605880,11128892064352,1), (748440,7153377120952,1), (855360,4171740913402,0), (997920,196225970002,0),
  (1104840,21564618790777,1), (1247400,17589103847377,1), (1496880,10631952696427,0), (1519679,16517860529201,1), (1746360,3674801545477,1)
])

set_option maxRecDepth 4096 in
private def orb119 : Orbit := (24350029028325, 14041781719027, [
  (106920,11060145511477,1), (249480,7084630568077,1), (356400,4102994360527,1), (476399,19790196446051,0), (498960,127479417127,1), (605880,21495872237902,1),
  (725879,16311620870576,0), (997920,10563206143552,1), (1247400,3606054992602,1), (1603800,18017296662427,0), (1746360,14041781719027,0)
])

set_option maxRecDepth 4096 in
private def orb120 : Orbit := (24350029028325, 20753409466852, [
  (142560,16777894523452,0), (249480,13796258315902,1), (278759,18923989879826,1), (392040,9820743372502,1), (498960,6839107164952,0), (528239,15445414304351,0),
  (641520,2863592221552,0), (891000,20256470098927,1), (997920,17274833891377,1), (1140480,13299318947977,0), (1496880,3360531589477,0), (1746360,20753409466852,1)
])

set_option maxRecDepth 4096 in
private def orb121 : Orbit := (24350029028325, 10975685460802, [
  (106920,7994049253252,1), (249480,4018534309852,1), (356400,1036898102302,1), (605880,18429775979677,0), (998039,12860543916251,0), (1247519,9381968340776,1),
  (1354320,21908351555152,1), (1496880,17932836611752,1), (1603800,14951200404202,0), (1746360,10975685460802,0)
])

set_option maxRecDepth 4096 in
private def orb122 : Orbit := (24350029028325, 18551555587627, [
  (106920,15569919380077,1), (249480,11594404436677,1), (356400,8612768229127,0), (498960,4637253285727,1), (748440,22030131163102,0), (855360,19048494955552,1),
  (907319,19405215749951,0), (997920,15072980012152,0), (1104840,12091343804602,1), (1156799,15926640174476,0), (1354320,5134192653652,0), (1496880,1158677710252,1),
  (1603800,22527070531027,1), (1746360,18551555587627,0)
])

set_option maxRecDepth 4096 in
private def orb123 : Orbit := (24350029028325, 1916853979102, [
  (142560,22291368064027,1), (249480,19309731856477,1), (392040,15334216913077,0), (641520,8377065762127,1), (891000,1419914611177,1), (997920,22788307431952,0),
  (1140480,18812792488552,1), (1322039,10358169391601,1), (1389960,11855641337602,0), (1496880,8874005130052,0), (1571519,6879593816126,0), (1639440,4898490186652,1),
  (1746360,1916853979102,1)
])

set_option maxRecDepth 4096 in
private def orb124 : Orbit := (24350029028325, 13986784476727, [
  (249480,7029633325777,0), (356400,4047997118227,1), (498960,72482174827,1), (748440,17465360052202,0), (1088759,24313719625226,0), (1104840,7526572693702,0),
  (1338239,20835144049751,1), (1354320,569421542752,1), (1496880,20943935627677,0), (1746360,13986784476727,0)
])

set_option maxRecDepth 4096 in
private def orb125 : Orbit := (24350029028325, 6880355096677, [
  (6599,2259825462926,1), (142560,2904840153277,0), (249480,24273232974052,0), (392040,20297718030652,0), (498960,17316081823102,1), (641520,13340566879702,0),
  (748440,10358930672152,0), (891000,6383415728752,0), (997920,3401779521202,0), (1140480,23776293606127,0), (1247400,20794657398577,1), (1389960,16819142455177,1),
  (1503479,5738401038401,1), (1746360,6880355096677,1)
])

set_option maxRecDepth 4096 in
private def orb126 : Orbit := (24350029028325, 8019583687177, [
  (249480,1062432536227,0), (294959,15940389485051,0), (356400,22430825357002,1), (498960,18455310413602,1), (544439,12461813909576,1), (855360,8516523055102,0),
  (997920,4541008111702,0), (1104840,1559371904152,0), (1354320,18952249781527,1), (1746360,8019583687177,1)
])

set_option maxRecDepth 4096 in
private def orb127 : Orbit := (193367877577875, 140427576411466, [
  (3732361,127655348140007,1), (16669681,178255468485782,1), (41217660,159106650299941,1), (50349481,123007503463532,1), (67189381,95383520952407,0), (67359600,85179611389216,1),
  (70727580,101754000895891,0), (77142780,13620342408016,1), (81783961,110116311625007,1), (84199500,168051558922591,0), (95042041,16545551817482,1), (117879300,140427576411466,0)
])

set_option maxRecDepth 4096 in
private def orb128 : Orbit := (193367877577875, 152825803472686, [
  (6082981,27523486650347,0), (33679800,125201820961561,1), (45001861,2354969251322,0), (61841761,168098864318072,0), (108898020,44171472262261,1), (117879300,152825803472686,1)
])

set_option maxRecDepth 4096 in
private def orb129 : Orbit := (193367877577875, 102856048577626, [
  (23541721,42007241490902,0), (38170440,32875292882776,0), (71850240,5251310371651,1), (76680961,70858956558077,1), (90901321,124879189024277,1), (93520861,43234974046952,0),
  (101039400,19984101044251,0), (117879300,102856048577626,1)
])

set_option maxRecDepth 4096 in
private def orb130 : Orbit := (193367877577875, 156193991726116, [
  (2789521,55851017917382,1), (6735960,189342770739466,0), (43205281,66900610921832,0), (67359600,100946026703866,0), (76885081,11652645899582,1), (77463540,150669195223891,1),
  (89234341,68742209755907,1), (93136921,183885984476882,0), (100718640,145407484269391,1), (117879300,156193991726116,0)
])

set_option maxRecDepth 4096 in
private def orb131 : Orbit := (193367877577875, 105533836575511, [
  (4347961,18788630520347,1), (9587041,48868078143572,0), (21187861,184532525587097,1), (26426941,21244095632447,1), (42661080,186564185274811,0), (50519700,160781801597761,1),
  (59500980,76068255230311,1), (76340880,158940202763686,0), (76946641,131740025676947,0), (84199500,133157819086636,0), (105387361,46412613031472,1), (117879300,105533836575511,0)
])

set_option maxRecDepth 4096 in
private def orb132 : Orbit := (193367877577875, 41773341454532, [
  (4490640,150427672664957,0), (23731499,61116122614891,0), (30788219,22179461551591,1), (31434480,28882149616007,1), (37582380,101669151153257,1), (47628119,105051409084966,1),
  (48274380,1258167104882,1), (50519700,152269271499032,0), (54422280,74045168642132,0), (57411299,33492140103766,0), (67835999,11129868547141,0), (74251199,116364087637141,0),
  (88102080,18797203619882,0), (101515799,176873763613891,1), (108251759,16654665049366,0), (117879300,41773341454532,1)
])

set_option maxRecDepth 4096 in
private def orb133 : Orbit := (193367877577875, 173468209587016, [
  (72781,160956987135632,1), (660841,154467543625082,0), (16839900,62972279542516,0), (16912681,133333004624507,0), (23896620,24035618479216,0), (34000560,73758786999241,1),
  (44444581,5298038065007,1), (50519700,35348297031391,0), (50592481,78085039602257,1), (57702661,105095155835357,1), (67359600,118220244564766,0), (74416320,79283583501466,0),
  (80369701,101061177436907,0), (81954180,125586639901066,1), (84272281,22837074580007,0), (111464100,68233990497016,1), (114049501,45813212414657,0), (117879300,173468209587016,1)
])

set_option maxRecDepth 4096 in
private def orb134 : Orbit := (193367877577875, 20492733103186, [
  (32754661,97892458173197,1), (44355481,40189028038847,0), (50519700,75740698125436,1), (66434461,42644493150947,0), (92058120,22334331937261,0), (100114261,180764405706572,0),
  (101039400,130988663147686,1), (117879300,20492733103186,1)
])

set_option maxRecDepth 4096 in
private def orb135 : Orbit := (193367877577875, 138123030202501, [
  (21330540,178638204552151,0), (31196221,159600242141027,0), (33815761,77956027163702,0), (50655661,50332044652577,0), (55010340,151014222041026,0), (105341988,36914118897181,0),
  (117879300,138123030202501,0)
])

set_option maxRecDepth 4096 in
private def orb136 : Orbit := (193367877577875, 50883654604126, [
  (50331648,44549838964156,1), (55690621,105444134135027,1), (106022269,140170191947837,1), (117879300,50883654604126,0)
])

set_option maxRecDepth 4096 in
private def orb137 : Orbit := (193367877577875, 174159883932722, [
  (9430139,38930558584261,1), (18411419,147584889794686,0), (55758780,121367384022572,0), (106090428,92904036781607,0), (117879300,174159883932722,1)
])

set_option maxRecDepth 4096 in
private def orb138 : Orbit := (193367877577875, 28668723342947, [
  (5721959,163511444138386,0), (28440720,136709188275347,0), (65222939,134045862793186,1), (115554587,151055950160641,1), (117879300,28668723342947,1)
])

set_option maxRecDepth 4096 in
private def orb139 : Orbit := (193367877577875, 102534063666722, [
  (15349619,166255644772561,1), (16839900,74910081155597,1), (22078980,104989528778822,0), (23208239,140473261095511,0), (38918880,77365546267697,1), (50519700,19662116133347,1),
  (56888039,112849278584386,1), (73727939,2353348539886,1), (99549119,511749705811,1), (117879300,102534063666722,0)
])

set_option maxRecDepth 4096 in
private def orb140 : Orbit := (193367877577875, 58643118466276, [
  (1768921,177315015642452,0), (18608821,149691033131327,0), (33679800,31019135955151,1), (46029060,156247856672251,1), (83348881,120839318064152,1), (117879300,58643118466276,1)
])

set_option maxRecDepth 4096 in
private def orb141 : Orbit := (193367877577875, 606377313886, [
  (8981280,109260708524311,1), (25821180,192132656057686,1), (35612341,64590819177572,1), (47213161,6887389043222,0), (69292141,9342854155322,0), (76340880,54012743502061,0),
  (102971941,147462766710947,1), (117879300,606377313886,0)
])

set_option maxRecDepth 4096 in
private def orb142 : Orbit := (193367877577875, 146428422572776, [
  (5272981,166151384238527,1), (7892521,84507169261202,0), (12349260,78289265712001,1), (16839900,35932492528276,1), (38952781,110903419216277,1), (55792681,83279436705152,0),
  (75252121,167379116794577,0), (79708860,23041300689751,1), (84199500,174052405083901,1), (92092021,139755134283452,0), (96548760,105913248223126,0), (117879300,146428422572776,0)
])

set_option maxRecDepth 4096 in
private def orb143 : Orbit := (193367877577875, 193055084594716, [
  (2177161,13486965686882,1), (3367980,16261596523516,0), (4422481,164498070081032,1), (8325061,86273967224132,1), (9783180,121495815613516,1), (21262381,136874087569907,1),
  (33679800,165431102083591,0), (35856961,151606878242507,1), (38102281,109250105058782,1), (49115041,58036118434982,1), (50519700,54935172039091,0), (52696861,123982895731382,0),
  (53887680,71509561545766,1), (54942181,81626122547657,0), (70727580,154381509079141,1), (74897460,184110175972066,0), (76272721,162656471246957,1), (84199500,27311189527966,1),
  (86376661,68734930709132,0), (87567480,43885579034641,0), (94303440,77034358047991,0), (103216561,41110948198007,1), (104407380,126757526568016,0), (117879300,193055084594716,1)
])

set_option maxRecDepth 4096 in
private def orb144 : Orbit := (193367877577875, 158726756528027, [
  (8607179,186055553215876,1), (25447079,75559623171376,1), (67359600,48230826483527,0), (117691248,5762593247462,0), (117879300,158726756528027,0)
])

set_option maxRecDepth 4096 in
private def orb145 : Orbit := (193367877577875, 18688017918257, [
  (12937320,69288138264032,0), (26768999,114558884036941,0), (27531900,84020928936632,0), (36071039,151127775170716,1), (39439019,167702164677391,0), (44371800,56396946425507,1),
  (51107760,122694504452207,0), (63457020,179784068308532,1), (73118819,140078182166266,0), (74469780,128570081684732,1), (78051600,1148981403257,1), (86590739,13007862615091,0),
  (89958719,29582252121766,1), (94128599,59310919014691,1), (96373919,134816471211766,0), (96694679,62731031135116,1), (97136820,124536103286282,0), (103430639,95879810148466,0),
  (108149580,73322116662482,0), (117879300,18688017918257,1)
])

set_option maxRecDepth 4096 in
private def orb146 : Orbit := (193367877577875, 180712732883026, [
  (50331648,29926233993181,0), (78313921,26092818891827,1), (117879300,180712732883026,0)
])

set_option maxRecDepth 4096 in
private def orb147 : Orbit := (193367877577875, 148354114873652, [
  (2619540,66709899896327,1), (5545379,147076257735751,1), (19459440,39085917385202,0), (22385279,36580327691251,1), (26875919,187591432085401,1), (43715819,77095502040901,1),
  (50519700,65482167340277,0), (60555719,159967449574276,1), (67359600,37858184829152,0), (69979140,149581847429702,1), (106584779,64204310202376,1), (117879300,148354114873652,0)
])

set_option maxRecDepth 4096 in
private def orb148 : Orbit := (193367877577875, 186000374254382, [
  (4252619,90071130822016,1), (6147900,65419498213757,1), (21092519,172943078355391,0), (34564439,45872758804216,1), (35925120,88395636048407,0), (42102299,92175815203816,1),
  (50519700,103128426721007,1), (56667600,175915428258257,1), (78027419,140057384889766,1), (94867319,29561454845266,1), (95188079,150843892346491,1), (97457580,147677579469107,0),
  (107775360,86554037214332,1), (117879300,186000374254382,0)
])

set_option maxRecDepth 4096 in
private def orb149 : Orbit := (193367877577875, 148445438025572, [
  (11600820,90742007891222,1), (28440720,63118025380097,1), (33278159,132393519175261,1), (62120520,7870060357847,1), (66957959,104769536664136,0), (83797859,187641484197511,0),
  (92779139,102927937830061,1), (117879300,148445438025572,0)
])

set_option maxRecDepth 4096 in
private def orb150 : Orbit := (193367877577875, 64936238832152, [
  (34632479,130043288282251,1), (36299340,121411936410452,1), (39123119,87686515098526,0), (50519700,175432168876652,0), (51472379,19547358237751,1), (67359600,147808186365527,1),
  (68312279,102419305771126,0), (117879300,64936238832152,1)
])

set_option maxRecDepth 4096 in
private def orb151 : Orbit := (193367877577875, 27092818124716, [
  (6769861,157066163323757,1), (13505821,29995843772582,1), (20027941,63495403516232,1), (25855081,87085407628907,0), (36867841,35871421005107,1), (41217660,45771892013191,0),
  (43783740,49192004133616,1), (50519700,82340783146966,1), (74897460,18147909502066,0), (104407380,154163137675891,0), (110054581,142333372651157,1), (117879300,27092818124716,0)
])

set_option maxRecDepth 4096 in
private def orb152 : Orbit := (193367877577875, 82336415718901, [
  (17077921,58193415169577,1), (50519700,137584380741151,0), (50757721,2945450147327,0), (67359600,27088450696651,0), (84437521,141065362702952,1), (117879300,82336415718901,0)
])

set_option maxRecDepth 4096 in
private def orb153 : Orbit := (193367877577875, 103625920682972, [
  (15553739,163729815541636,0), (65885387,146346406897216,1), (116217035,80459913033571,1), (117879300,103625920682972,1)
])

set_option maxRecDepth 4096 in
private def orb154 : Orbit := (193367877577875, 111318740827982, [
  (8126039,173795766691891,1), (18550739,151433495135266,1), (68882387,164665757226496,0), (93929220,111932607106007,0), (104621220,11521623057632,0), (106920119,15418266961441,1),
  (117879300,111318740827982,0)
])

set_option maxRecDepth 4096 in
private def orb155 : Orbit := (193367877577875, 67643073692882, [
  (5477339,4054635081841,0), (19085220,191030195575907,0), (22317239,86926582615216,1), (25685219,103500972121891,0), (29855099,133229639014816,0), (32421179,136649751135241,1),
  (35925120,163406213064782,0), (57255660,51068684186207,0), (63534899,105605656503691,1), (63777780,84568243929857,1), (65780219,181111208700766,0), (76204919,158748937144141,1),
  (80374799,188477604037066,1), (80617680,56944261418732,0), (82940879,191897716157491,0), (84199500,122891038715132,1), (86444820,80534265531407,0), (90935460,189188596741832,1),
  (106516739,114550565126341,1), (107187300,168054057741257,0), (114297480,1696296396482,1), (117879300,67643073692882,1)
])

set_option maxRecDepth 4096 in
private def orb156 : Orbit := (193367877577875, 4427876870761, [
  (25780561,188790767950472,0), (42661080,85458225570061,0), (64699441,163622250551447,0), (115031089,151209201449357,0), (117879300,4427876870761,1)
])

set_option maxRecDepth 4096 in
private def orb157 : Orbit := (193367877577875, 18636576175561, [
  (50331648,132712752287641,0), (63372661,38604622190822,1), (113704309,89628465732857,1), (117879300,18636576175561,0)
])

set_option maxRecDepth 4096 in
private def orb158 : Orbit := (193367877577875, 171873058479466, [
  (9783180,100313789498266,0), (28916881,166790969815157,1), (33679800,144249075968341,1), (39929641,115576983191357,0), (62596681,111543004792907,1), (66499261,33318901936007,1),
  (79436581,83919022281782,0), (84199500,6129163412716,0), (91737360,52432219812316,0), (96276481,56295039770657,0), (101039400,89001110946091,1), (117879300,171873058479466,1)
])

set_option maxRecDepth 4096 in
private def orb159 : Orbit := (193367877577875, 175677230118077, [
  (34972679,38771320770526,1), (64740060,146825515050902,0), (81001739,136376058976501,0), (117879300,175677230118077,0)
])

set_option maxRecDepth 4096 in
private def orb160 : Orbit := (223116781820625, 114059628417682, [
  (50331648,109291176879517,0), (100663296,191835876513277,1), (150994944,73683216520462,1), (159479161,105438184731389,1), (170875980,59839271047657,1), (221207628,47279439826867,0),
  (238065361,140145239681264,0), (251163061,34371357929264,1), (301494709,23166566448059,1), (321829200,132003411929182,1), (355944661,80647431195764,1), (406276309,143814900321434,1),
  (447628561,9580604393639,1), (497960209,221492594733059,1), (548291857,21966196714454,0), (552410161,55856677660139,0), (602741809,119024146785809,1), (653073457,216986791194704,1),
  (673596000,167182671708307,0), (723927648,162414220170142,0), (774259296,21842137983277,1), (824590944,126806259811087,1), (844471980,112962314338282,1), (894803628,100402483117492,0),
  (934284780,164668743141157,1), (984616428,152108911920367,1), (1012870980,70463879705782,0), (1023927361,40982225538764,0), (1040189040,217272361119607,1), (1090520688,174963625656067,0),
  (1140852336,219968041364452,0), (1191183984,64275097446262,0), (1205861580,113839266164032,0), (1216072440,123303600098857,1), (1266404088,155367125242192,1), (1293803280,66854885653657,0),
  (1344134928,96793489065367,0), (1394466576,214045243649002,1), (1444798224,130599638606062,0), (1495129872,163302198448672,0), (1515591000,177807280366432,0), (1534737661,155019691802639,1),
  (1585069309,218187160928309,0), (1635400957,93033023516579,1), (1685732605,83687945385449,0), (1736064253,156008852593544,1), (1768189500,114059628417682,0)
])

set_option maxRecDepth 4096 in
private def orb161 : Orbit := (223116781820625, 103146799725532, [
  (50331648,74713047268492,0), (59024581,51564839696264,1), (106920000,69080594186782,1), (157251648,83145276362242,0), (207583296,7264322571502,1), (257914944,139880423244187,0),
  (308246592,161118484416172,0), (319958100,22399773923782,0), (331184700,168311066162032,0), (359518500,5332942238032,1), (409850148,19397624413492,0), (460181796,166633452443377,1),
  (510513444,76132771295437,0), (560845092,97370832467422,1), (569834881,165602305960139,0), (611101260,28255113806482,0), (661432908,193189238927317,1), (711764556,45060946261327,0),
  (762096204,105429708058762,0), (786984660,157403134606357,0), (833904720,52537685002057,0), (884236368,31895312227642,0), (934568016,144424085307652,1), (955383660,114904699973857,0),
  (962765881,116020798888889,0), (1013097529,74244010952684,1), (1041352081,150727853838764,1), (1091683729,108951065902559,0), (1142015377,8489694858329,0), (1159231381,91230045353264,0),
  (1200497760,102627374413357,1), (1250829408,44444717713567,0), (1250915281,20163218551139,1), (1301246929,127130951828684,1), (1347192000,209392886306782,0), (1397523648,180959133849742,1),
  (1425778200,115188022871407,1), (1454112000,175326680768032,1), (1504443648,189391362943492,1), (1554775296,113510409152752,0), (1605106944,23009728004812,1), (1655438592,44247789176797,0),
  (1705770240,99919780845832,1), (1756101888,66446568251542,0), (1768189500,103146799725532,1)
])

set_option maxRecDepth 4096 in
private def orb162 : Orbit := (223116781820625, 144043701863932, [
  (50331648,102236100774517,0), (88037161,111807350659514,1), (92289780,184028207929282,0), (111268080,196946382900907,0), (161599728,41101315547617,1), (168399000,101545267231432,1),
  (199209780,149962002390532,1), (249541428,142861456250992,1), (299873076,32587006448377,1), (321829200,161987485375432,0), (372160848,194552144892892,1), (374077440,142663064886982,0),
  (424409088,137687440479067,1), (474740736,29537912408077,0), (480968161,62225843588264,1), (531299809,126275197227059,0), (559554361,96932898538139,1), (572652061,214275798606764,1),
  (622983709,203952891638684,1), (626675940,78915412938232,0), (677007588,73939788530317,1), (677433661,37435090052639,1), (727765309,101484443691434,1), (765885780,14034469399282,0),
  (769117561,189485045071139,1), (819449209,179162138103059,0), (869780857,176295986511329,1), (873899161,12644336517014,0), (924230809,76693690155809,1), (974562457,148199799170954,0),
  (1024894105,40083655569824,0), (1075225753,175018363209794,1), (1125557401,28219406146364,1), (1175889049,73059105398159,1), (1216072440,153287673545107,0), (1254242880,113905790785657,1),
  (1265469480,36700301203282,1), (1315801128,210218102251867,0), (1366132776,57445217816752,0), (1416464424,63783855110062,0), (1462202280,54340524467407,0), (1468670940,89540021596357,1),
  (1519002588,84564397188442,0), (1569334236,199531650938077,0), (1619665884,27376862774887,0), (1669997532,109826108057872,0), (1720329180,179969404642282,0), (1768189500,144043701863932,0)
])

set_option maxRecDepth 4096 in
private def orb163 : Orbit := (223116781820625, 183847516665014, [
  (50331648,57409815468809,0), (71101919,178778895351157,1), (121433567,175037909261617,0), (171765215,208342657095877,1), (177006179,8265731508982,0), (227337827,197892622997317,1),
  (231410639,75046737337057,0), (281742287,79097130930142,1), (300641339,156738172797307,1), (342678719,127949418374032,0), (393010367,17962345703242,0), (443342015,168137788776877,0),
  (493673663,63820916923312,1), (510810300,74768201108264,0), (553239839,92990520848557,1), (603571487,171413175048517,1), (653903135,63764781351652,0), (704234783,147857636368837,0),
  (721638839,50492086216057,1), (771970487,128914740416017,1), (822302135,21266346719152,1), (850602179,61388774799607,0), (900933827,27898884467317,1), (903741300,25186694037014,1),
  (905006639,128169780627682,0), (955338287,132220174220767,0), (995425200,177236649055514,1), (1045756848,199543469073059,1), (1096088496,110252635195079,0), (1146420144,66220099547699,1),
  (1191890700,152445895519889,0), (1242222348,174752715537434,0), (1292553996,85461881659454,1), (1296672300,198721968786389,1), (1326004139,21923694046432,1), (1376335787,25974087639517,1),
  (1426667435,67070215156402,0), (1476999083,76790809566712,0), (1525213919,27841994573032,0), (1575545567,66599443115992,1), (1625877215,142402625582752,0), (1676208863,186830274942937,1),
  (1726540511,176320493642422,1), (1768189500,183847516665014,0)
])

set_option maxRecDepth 4096 in
private def orb164 : Orbit := (223116781820625, 136664801498557, [
  (50331648,29891707942267,1), (56908861,33391486248014,1), (107240509,176516484563684,0), (128963340,147561490082107,0), (129979080,60891666564907,0), (180310728,137570149172242,0),
  (230642376,191326218810877,0), (280974024,4700125732312,0), (331305672,9182381154922,0), (381637320,121294981663957,1), (431968968,179537758434667,1), (482300616,72481047877927,0),
  (532632264,693831124612,0), (582963912,165370988202472,1), (633207661,64793107393139,1), (683539309,59173584495059,1), (733870957,212694953230829,0), (784202605,98405618037824,0),
  (802559340,200684533372732,1), (852890988,205115677104817,0), (865054080,105582480761782,1), (915385728,139762528736617,1), (932413680,88583106908782,0), (943640280,11377617326407,1),
  (993971928,45557665301242,0), (1044303576,56815300307377,1), (1094593500,83541758207932,1), (1144017961,178830573657014,1), (1146841740,64217337719482,1), (1185012180,24835454960032,0),
  (1235343828,59015502934867,0), (1285675476,70273137941002,1), (1336007124,64265392050562,1), (1386338772,26249212840672,1), (1436670420,95863378717207,1), (1446360300,118721017987057,0),
  (1476155340,30690794842732,0), (1515591000,200412453447307,1), (1536948961,129249066585764,0), (1587280609,123629543687684,0), (1615535161,163956121535639,0), (1628632861,58182239783639,0),
  (1678964509,201307238099309,1), (1729296157,57339564407579,1), (1733414461,104458313050139,0), (1768189500,136664801498557,0)
])

set_option maxRecDepth 4096 in
private def orb165 : Orbit := (223116781820625, 209801632779532, [
  (34802460,82023005984482,1), (39633181,166484190473264,1), (89964829,97368982630184,1), (140296477,147709863330329,1), (190628125,5200223717324,0), (240959773,56355902610419,1),
  (291291421,191759989746989,1), (341623069,25829290361909,0), (391954717,175892871755054,0), (432564181,116902683402014,1), (455799960,198893701223857,0), (506131608,150705735672817,0),
  (511150381,151609738351889,0), (524248081,45835856599889,1), (571950720,175719687079807,0), (613988100,146930932656532,0), (629029681,92111929866389,1), (662369400,117013383831907,1),
  (701929800,99946552146157,0), (720713581,21045103064264,1), (771045229,100674416434934,1), (821376877,76643036528204,1), (825495181,67321176330764,1), (875826829,221322750308309,0),
  (923717520,210898946858932,1), (926194500,199177024121407,0), (953512560,122868723714607,1), (954528300,36198900197407,0), (1004859948,209002794735367,0), (1055191596,56397888302752,0),
  (1105523244,36447968204812,1), (1155854892,172331016083047,0), (1176316020,147151294910182,1), (1226647668,62131352677642,0), (1276979316,97936173115777,1), (1297012381,52446724209389,1),
  (1347344029,206448298186934,0), (1375525800,153069595436782,1), (1425857448,102756708154117,0), (1428914520,83403642961432,0), (1479246168,221500482549517,1), (1521204300,123388149026782,1),
  (1571535948,30576827111617,1), (1621867596,58590267867127,0), (1627108560,175991767005232,0), (1628124300,89321943488032,1), (1678455948,39009056205367,0), (1728787596,109520931593377,1),
  (1768189500,209801632779532,0)
])

set_option maxRecDepth 4096 in
private def orb166 : Orbit := (223116781820625, 132668933664907, [
  (28746781,59946008809889,1), (79078429,148394167311809,0), (129410077,82914215288204,0), (133528381,106222082076389,0), (183860029,45925719364559,0), (234191677,54818027947829,0),
  (284523325,40181642737949,1), (329993881,81431328540764,1), (380325529,21134965828934,1), (397938420,68129776478557,1), (420997500,26422847083657,1), (471329148,145263808318492,0),
  (521660796,70978645551502,1), (527917500,215473423365532,1), (578249148,153696037412242,1), (628580796,121909309277752,0), (673596000,185791976955532,1), (723927648,81516156369742,0),
  (740955600,168792603102532,0), (752182200,91587113520157,1), (801511081,66556876419389,0), (851842729,6260513707559,1), (902174377,15152822290829,1), (952506025,516437080949,0),
  (1002837673,8459774830919,0), (1053169321,101533405337489,1), (1094593500,79545890374282,0), (1144925148,198386851609117,0), (1173179700,208457808759532,0), (1223511348,104181988173742,1),
  (1273842996,29896825406752,1), (1312321381,180594342683264,1), (1347192000,15798238425532,1), (1397523648,134639199660367,1), (1425778200,144710156810782,0), (1453096260,68401856403982,1),
  (1503427908,157493913396067,0), (1534569300,209334760585282,1), (1584900948,221929635238867,1), (1594177200,102211722178282,1), (1644508848,221052683413117,0), (1694840496,146767520646127,1),
  (1705252381,131012835612014,1), (1755584029,70716472900184,1), (1768189500,132668933664907,1)
])

set_option maxRecDepth 4096 in
private def orb167 : Orbit := (223116781820625, 204218897198032, [
  (21505381,16367848905764,0), (71837029,163314346778309,0), (100091581,51074903855639,0), (113189281,168417803924264,1), (122619420,216244380182932,0), (145678500,174537450788032,1),
  (196010148,57915247018492,1), (217970881,214693877190764,0), (268302529,138523593242684,1), (309654781,143627050388639,0), (333055800,144957191127157,0), (381437100,115039642302532,0),
  (392663700,37834152720157,0), (414436381,189903123655139,1), (419981760,184642634133982,0), (427466160,133172307745732,1), (477797808,61173460340317,0), (528129456,178786367629327,0),
  (566676000,68291364206782,0), (617007648,174785942257867,1), (645262200,197203282592032,1), (695593848,80581078822492,1), (745925496,153570629747377,0), (796257144,80539660859437,1),
  (819274500,4543712258032,0), (869606148,111038290309117,1), (885953581,175028671533764,1), (925178760,57147330236482,1), (975510408,133893004044817,0), (1025842056,177133650726952,1),
  (1076173704,74353777596262,0), (1093577760,14648895603982,1), (1101062160,186295351036357,0), (1151393808,114296503630942,0), (1201725456,8792629099327,0), (1252057104,203501798396137,1),
  (1259250300,134332582469032,1), (1309581948,134581073938867,1), (1318858200,27209544062032,0), (1369189848,133704122113117,0), (1396763881,65949355977014,1), (1447095529,212895853849559,1),
  (1497427177,28655454058454,0), (1522059660,80049264455107,0), (1568979720,198300596671432,1), (1619311368,89469772584517,1), (1669643016,170250703192027,0), (1719974664,105011113986712,1),
  (1768189500,204218897198032,1)
])

set_option maxRecDepth 4096 in
private def orb168 : Orbit := (223116781820625, 48801601555139, [
  (29672039,79552280648557,1), (80003687,43329948142267,0), (81920279,60227860160107,1), (132251927,209582025549067,1), (158635379,90448969232107,1), (208967027,165430874014192,0),
  (240108419,8265091592782,0), (290440067,6749814036367,0), (340771715,26406349167502,0), (391103363,44671424638312,0), (441435011,943993343422,0), (471517200,33927149433764,0),
  (521848848,92685195993809,0), (541088219,137716672640032,1), (591419867,19330699844242,0), (641751515,145233321556627,1), (692083163,46627701788062,1), (726327119,90968394544282,1),
  (755516279,113350903450732,1), (805847927,39588287019067,1), (856179575,210114265095577,1), (906511223,156132001691137,1), (956842871,40157231520997,0), (982327500,147964615697639,0),
  (1032659148,206722662257684,0), (1082990796,213851201814704,0), (1133322444,29011105571699,0), (1183654092,11379792441044,1), (1225910819,113634226348282,1), (1253228879,37325925941482,1),
  (1303560527,112307830723567,0), (1353892175,208461548193202,1), (1404223823,80107024181887,1), (1453844700,133090163576264,1), (1466942400,27316281824264,0), (1478509319,49886574399532,0),
  (1505827379,196695055813357,0), (1556159027,48560178774817,1), (1571724000,73592355090764,0), (1587300419,114511178174032,1), (1637632067,112995900617617,1), (1663407900,2525528288639,1),
  (1681710779,102726294792607,1), (1728630839,220977627008932,0), (1768189500,48801601555139,0)
])

set_option maxRecDepth 4096 in
private def orb169 : Orbit := (223116781820625, 120538913258557, [
  (50331648,99308617475392,0), (59120161,137107637469389,0), (109451809,120905500413809,1), (159783457,145671730233329,0), (168399000,78040478626057,0), (218730648,56810182842892,0),
  (269062296,38232124971652,1), (304846740,37466840821357,1), (355178388,201813042933442,0), (405510036,145694701136827,1), (455841684,197538579307387,0), (473245740,218085188009482,0),
  (522642780,101497815667657,1), (569930461,28028321912639,0), (620262109,11826184857059,1), (670593757,36592414676579,1), (679815180,136204870617532,1), (691041780,58999381035157,0),
  (741373428,178722226783117,1), (772764300,49472086456432,0), (823095948,176986311887017,0), (841995000,131163521916682,1), (865054080,89456592521782,0), (884032380,102374767493407,1),
  (934364028,115851526660117,0), (962861461,201563596662014,1), (970958340,142060210500232,0), (1021289988,8917370184817,1), (1041447661,13153869791264,1), (1054545361,130496769859889,1),
  (1104877009,39922372197434,1), (1117652580,25708940573032,1), (1159326961,176772843126389,0), (1193761800,166342781695807,1), (1196238780,154620858958282,0), (1246570428,51226922885617,1),
  (1251010861,105706016324264,1), (1301342509,15131618661809,0), (1305029880,219245462732782,0), (1355361528,9605440078867,0), (1355792461,151982089590764,0), (1392971580,172261082222407,1),
  (1443303228,111365580782242,1), (1493634876,53122317254002,0), (1543966524,102841273692937,1), (1557628380,155497810784032,0), (1606009680,125580261959407,0), (1656341328,22186325886742,0),
  (1706672976,144561409546627,1), (1757004624,151781931353062,0), (1768189500,120538913258557,1)
])

set_option maxRecDepth 4096 in
private def orb170 : Orbit := (223116781820625, 129434797190107, [
  (49397040,12847424848282,0), (99728688,150207960858742,1), (150060336,189685900284877,0), (200391984,6419367256312,1), (250723632,154480820315797,0), (301055280,219685563626707,1),
  (351386928,144595800913042,1), (401718576,42662419432552,1), (452050224,61541329528612,0), (470394540,129718120087657,0), (520726188,43961874277492,0), (571057836,83439813703627,0),
  (589124221,41060615273264,0), (639455869,91881701215184,0), (667710421,75767670223139,1), (680808121,193110570291764,1), (731139769,169559395626809,1), (781471417,117307711300079,1),
  (785589721,16269861737639,0), (835921369,67090947679559,1), (877273621,168319816756139,1), (891392040,23472033506407,1), (941723688,160832569516867,0), (982055221,214595890022639,1),
  (1032386869,42300194143934,1), (1082718517,64420770424079,0), (1133050165,99169917949199,1), (1183381813,187364746393544,0), (1233713461,104061474275114,0), (1284045109,28964879741909,0),
  (1334376757,131406697426304,1), (1384708405,22572969043799,1), (1435040053,31687983376769,0), (1485371701,61433666816339,0), (1505380140,183718115204032,0), (1555711788,214832564633242,0),
  (1562511060,88316999534557,0), (1564988040,76595076797032,0), (1593321840,136733734693657,1), (1643653488,93475923515992,1), (1693985136,175452297574627,1), (1715941260,148759217678557,1),
  (1766272908,145166612157892,1), (1768189500,129434797190107,1)
])

set_option maxRecDepth 4096 in
private def orb171 : Orbit := (322279795963125, 234110899844179, [
  (589680,195242407631629,1), (1440180,255051908632879,1), (1587481,15247885320383,0), (1617300,206165329816804,0), (3582900,151335235998304,1), (3798900,253711755243304,1),
  (3912181,10585251469508,1), (4910101,180830832575108,0), (5883660,311781692443579,0), (5911801,108419144851733,0), (6350281,166664189985008,0), (6734160,231469543026079,0),
  (8152621,213190342107458,1), (8164681,188315310225758,1), (9162601,36281095368233,0), (9854881,166030835888633,0), (10164301,188064048314858,1), (10795680,86238682176004,0),
  (11056500,283001830682929,1), (12938400,304801805504554,0), (13154281,72703827864383,0), (13154400,84898528786429,0), (14654221,54902078098583,1), (14956621,7132659651833,0),
  (15819181,185949620023883,0), (16817101,33915405166358,0), (16968301,304286161822358,1), (19477800,18911851529929,0), (19561500,194500753643554,0), (20412000,114188604226054,1),
  (20592900,170503392505804,1), (20808781,70338137662508,1), (20835781,142639484280008,1), (21443400,160252068297679,0), (21760621,263476423578083,1), (21772681,126504071361383,0),
  (22509900,238365098292679,0), (24237781,270811366243133,0), (25237260,90962372722579,1), (25445160,216122886075454,1), (27023101,138187750218233,0), (28262221,21115169317958,1),
  (28656180,11082524224129,0), (30576301,144389767664858,1), (31865400,69551871835804,0), (32375700,315620048064679,1), (32379480,14468628946129,0), (33742260,2461295683204,0),
  (33950160,127621809036079,0), (34080480,246184951283629,1), (34416781,120624219133133,0), (34592760,244428942228829,0), (34828801,97925185751108,1), (35637300,314562468041179,1),
  (35721000,139847244107929,1), (36293760,27755983226329,1), (36752400,87825552886429,1), (37069621,286769373258083,0), (37845781,96902807043758,0), (38011680,164549093730379,1),
  (38230801,142024077462983,0), (39633181,60264745708883,0), (40030200,237370295233429,0), (40370400,205245435466429,0), (41220900,223018441342054,1), (41481601,266056338565733,0),
  (41734980,167935198452379,1), (42455160,305351867792329,0), (43435980,77371724826754,1), (43885681,139909649172008,1), (47287681,254069366093258,0), (47808900,234801639018304,0),
  (48024900,141007847677054,1), (48217680,55545368274754,0), (49287301,113696453763608,1), (50236200,240463890112804,1), (50239980,121470616538629,0), (50677621,56812153891208,0),
  (51602760,11378127982579,1), (52926721,295292597842958,1), (53154781,78159261598133,0), (55021680,99644259986629,1), (55198800,64769846212429,1), (55872180,299575411406629,0),
  (55940101,281827606578233,1), (57179221,66669870384833,1), (57493681,190195730642633,1), (58344181,29571431807633,0), (59931781,318250339074383,0), (60581221,152805257222333,1),
  (61746181,87682488561383,0), (62016660,265741721591704,0), (62146980,62025067876129,0), (62823481,122431849082258,1), (62853300,112629578758054,1), (63436381,317616984978008,1),
  (63983221,70794663557333,0), (65148181,243878700608258,0), (65227680,130762184949754,1), (65885400,135912514934554,1), (66078180,302669006286004,0), (68235721,150439567020458,1),
  (68436900,21085552058929,0), (69463260,6282795240079,1), (69671160,131443308592954,0), (70313760,318311266995079,1), (70549801,161616845032358,1), (71015281,194078081490008,1),
  (72014760,213735628327579,1), (72790621,84229896743708,1), (73029481,296765019343508,1), (73143000,109153930206679,1), (74583180,284228754456004,1), (76204681,159502416741383,1),
  (76941900,254864270982679,0), (77792281,97877197961258,1), (78176160,211088212056079,1), (79026660,284909878099204,1), (79669260,149498040538204,0), (80683981,294399329141633,0),
  (80713800,177595071224929,0), (81194281,43890934380008,0), (81564300,97282921807429,0), (82498500,262620499712929,1), (83008681,65542054620758,1), (83745900,46744191940804,1),
  (85549381,204913077411758,0), (86096221,98212406409833,0), (87408601,153777042061358,1), (87559801,199953158047358,0), (88174260,313215934252579,1), (88382160,116096651642329,0),
  (88512480,290708454057379,1), (88951381,263024134165508,1), (89302500,250670731257304,0), (90919800,250749491313679,0), (91003500,160107257631679,0), (91593180,23153610126004,1),
  (91812301,181512906217358,1), (92034900,192158556661429,1), (92277781,185949812591258,0), (92885400,41785582034554,0), (94065181,177336081340133,0), (94802281,248310831311258,0),
  (95142481,184061111777258,1), (95186160,202232038479829,1), (95312700,313678968924679,1), (95755381,225112432212383,1), (99081781,148038110638133,1), (99157381,269211323924258,0),
  (99508500,253764326136679,0), (100539900,145693974747679,0), (100869181,167448709470758,1), (101799180,222417515591629,1), (101867101,15414494613233,0), (102018301,257760921185483,1),
  (104271181,113462445889508,1), (105348481,204260466577883,0), (105420301,21616512059858,0), (106119601,123083728160108,1), (106242660,26928328648579,1), (106508221,208671941220458,0),
  (106811881,154748313387383,0), (108603180,224479912177879,1), (109260781,320130759491258,1), (109672801,297431726109233,1), (110111281,159506460656258,0), (110760721,316341174767333,1),
  (111075181,19502083768883,1), (111472200,146928139054054,0), (112662781,140035010533133,0), (113002981,313992096711008,0), (113540281,163809378650633,1), (113615881,158873106559883,1),
  (115327681,295317297818258,0), (115598160,180394898154829,0), (115728480,228897215193004,1), (116240760,129056050845079,0), (116942281,81798784985633,1), (117369000,66510847849804,0),
  (119070000,298227170187304,0), (119250900,130347317797054,1), (119727601,187381974672608,1), (121270381,30397930981133,1), (124596781,275603405370008,0), (125219221,177978627319208,1),
  (125521621,256318694249333,1), (125613180,313708893894754,1), (126724500,219977417356054,0), (128606400,283813887303304,0), (129933601,291654319724483,0), (130523281,17747024713133,1),
  (130784101,159054350973233,0), (131033700,149354487979054,1), (131887980,62146385322379,0), (132023221,266176410742958,0), (132738480,79919391198004,0), (133458660,231348225579829,0),
  (134265481,11608361932883,1), (134802781,211729769919383,1), (135145800,166069913831179,0), (135229500,173512835442304,1), (135819180,120632178187879,0), (136260900,303649289765179,1),
  (136578121,129905915256833,1), (138177781,113466489804383,0), (138589801,104779621464233,0), (138688200,43080405064054,0), (139677721,305847215666708,0), (140842681,100602796587008,1),
  (140990101,291351026108858,1), (141113160,153098472748579,0), (141963660,2725498121704,1), (142457281,265412739885008,0), (142606260,259654281733204,0), (142800300,312014801669929,0),
  (142884000,193348237904179,1), (143456760,193354297357579,1), (144232621,225625380348083,1), (144585000,4699608985429,1), (144981781,5493962641883,0), (145934881,192478039171133,0),
  (146466900,222669894393304,0), (146784121,206153930224958,1), (147193200,220810463820304,0), (148723981,321635095824758,1), (148767660,60836554875454,0), (148894200,116234825152804,1),
  (151048681,36729161136383,0), (152636281,297383738319383,1), (153006300,76901590837429,1), (153048301,92526559392983,1), (153090000,112368842532304,0), (154121400,270529626938929,0),
  (154530180,105285521237254,0), (155380680,24973371819754,1), (156038281,243397474738133,0), (156888900,314127843475804,0), (156991381,164150415471758,1), (157402980,315093260753629,0),
  (157739400,51657548513929,0), (159001801,243263486358608,0), (159103980,280578447295504,1), (159701101,260657712207608,1), (159852301,264797333067983,0), (160393381,82139821806758,0),
  (160744500,160228575077929,0), (160940221,297718946767958,1), (161334180,219445238158504,1), (161511300,296668144719304,1), (161595000,178001580953554,0), (162331981,287848187044133,0),
  (162445500,265835412038554,1), (164543400,95756440225804,0), (164644621,83865944404958,0), (164656681,241149058067633,0), (165393900,295687591645804,0), (165495121,175460616323708,1),
  (165654601,89114843210108,1), (166244400,145314617018929,0), (166758480,146280034296754,0), (167094781,102972530703758,0), (167744221,259807244814833,0), (168459480,111765220838629,0),
  (168897121,261596003161208,1), (168909181,54562825735133,1), (169907101,224808406840733,1), (170523781,219372769033133,1), (171801000,97022185581679,0), (171981900,13215323442679,0),
  (174851881,266057070321758,1), (175259700,36650580412804,0), (175263480,225924937759879,0), (176862301,134987665580483,1), (176964480,289495279594879,0), (178178281,188982748747508,1),
  (178327260,319524441457579,0), (178521300,49605165431179,0), (178605000,225194067544804,1), (178800721,189443125989833,1), (179177760,169151466830704,0), (179953621,51110233917458,0),
  (179965681,152344687412633,0), (180306000,162654924002929,1), (181337400,166681892948929,1), (181553281,118743798716258,0), (182505121,199784764296833,1), (183254400,80409783275179,1),
  (183367681,210455744166383,1), (184104900,280340934695179,0), (184982281,277180532171258,1), (186319980,120682053138004,1), (186769681,44372160250133,0), (187040160,75940576933579,0),
  (189006721,251678975916083,0), (189661500,316121493509179,1), (190512000,81675528631054,0), (191169601,20509827355733,0), (191759281,251040473851883,0), (192636781,316851337095008,0),
  (193460400,111527708238304,0), (193561621,129420645471833,0), (194486760,292895262005704,0), (194571601,64608719067608,1), (195422101,184227721070108,1), (195675480,274148622644254,0),
  (195810721,213767273962958,0), (196465500,234110899844179,0)
])

set_option maxRecDepth 4096 in
private def orb172 : Orbit := (580103632733625, 187988033235511, [
  (15553739,43024059592268,1), (65885387,140441262674558,1), (116217035,145711188678173,1), (166548683,170132320284863,0), (216880331,162518098730378,0), (267211979,300778120982093,1),
  (317543627,308085478363508,1), (353637900,187988033235511,1)
])

set_option maxRecDepth 4096 in
private def orb173 : Orbit := (580103632733625, 52306000539301, [
  (25379039,488935276113038,0), (45586919,41426759432813,0), (59500980,381952191838726,1), (77181779,340818112743863,0), (127513427,234014379506753,0), (133154399,229269840508463,1),
  (143700480,520072104394351,1), (160540380,547696086905476,1), (165031020,90979576054876,1), (183674099,560757630641963,1), (227457839,74575538446163,0), (228740879,175074217677113,1),
  (241090139,127192647991163,1), (249230520,229099488610501,1), (262595520,2407441654126,0), (293281560,168765202998901,0), (310121460,196389185510026,0), (328497239,157447485979538,1),
  (335233199,395013735575213,1), (350269920,394843383677251,0), (353637900,52306000539301,1)
])

set_option maxRecDepth 4096 in
private def orb174 : Orbit := (580103632733625, 103153494230414, [
  (1462741,217601217481903,0), (2138281,464119308125728,1), (2993641,381598141322653,1), (3367980,31331139701489,1), (4694760,405059238270314,0), (6055441,154710253345903,1),
  (9117241,53931850746028,0), (12781800,491118021806039,0), (19726621,36254512342303,1), (21257521,553357995238303,0), (21772681,451207665631978,1), (22963500,374698334171789,0),
  (24834481,350429263032103,1), (26025300,336920081409539,0), (28669140,249130964469014,1), (29694481,212883008686603,1), (31225381,99439064698228,0), (32756281,364323576840478,0),
  (32795161,421334457667378,1), (33611641,281802410037403,1), (35210700,526248088027289,1), (36673441,105358316211403,0), (37854540,85352412031514,0), (40410781,74544724727728,0),
  (42967260,235493843646689,0), (46029060,475156458713564,0), (51875521,176121396123928,0), (52390681,401855728497478,1), (55214460,487931185803689,0), (55452481,174967840520728,1),
  (61882261,510648361596628,0), (62698741,93675446137528,1), (63374281,516746816308978,0), (63879840,571337969964389,1), (64905181,403302872320603,0), (65930760,53044536231314,1),
  (66941640,357006437674514,0), (67291441,5562584926153,0), (67966981,327746366796103,0), (70956000,378656749132289,0), (72054360,128819413159064,0), (73065240,155340446773139,0),
  (73415041,182334235857028,1), (75116160,469369616527439,0), (79912980,347969674413989,1), (80141400,214878196694789,1), (81137700,388346546874914,1), (84539581,541722612279103,0),
  (85555321,479985203746303,1), (90148021,417094239610303,0), (90323100,98458509060539,0), (92500261,335186939085253,1), (94031161,448740068775253,1), (94847641,485761300672903,1),
  (99440341,44541880406278,1), (99508500,86011339075289,0), (102152340,48666016285514,1), (102876480,14188984546364,0), (106166700,120760121894039,0), (110326860,539357651269064,0),
  (112095781,113933033312353,0), (113626681,454483236680728,0), (117704221,544186396301803,0), (119512260,249469613454689,0), (121281181,366479561170978,0), (127672081,292042642364728,0),
  (128177640,458985882992264,1), (130733881,544370798820103,0), (131589241,461849632017028,0), (132264781,430926854831728,0), (133120141,348405688028653,0), (135253800,165417073858664,0),
  (136352160,470461473543689,0), (137712841,436846106344903,1), (144439200,178191800948789,0), (148497300,112106721763664,1), (148837381,64799467581103,0), (151661160,458123489260064,1),
  (152914921,507609186257428,1), (154445821,91502477364553,0), (157264740,100092481750889,1), (157682700,402322316682914,1), (159820981,53581070015728,1), (162207241,513385283184028,0),
  (162921661,262032518996503,0), (163738141,425163236271028,1), (164112480,292721709391739,1), (164340900,159630231672539,0), (164413681,268130973708853,1), (167402700,424514743814789,1),
  (168501060,99011716615439,1), (169861741,576712990126528,0), (171562860,464783817059189,1), (174624660,376561770146189,0), (177584400,5432291276039,0), (180646200,345982494644414,0),
  (188946961,149462060621128,0), (191969881,571776409927978,1), (195887041,237145458072778,1), (199323180,236600258756489,1), (200649960,80668518742439,0), (201660840,384630420185639,1),
  (202010641,60810549948403,1), (202613400,469280881481039,1), (203711760,194221648432439,1), (208737000,519833861333414,0), (209733300,37532887553789,0), (212620021,471905461826053,0),
  (212795100,529414473374414,1), (216196981,92423450092228,1), (217727881,357307962234478,1), (218918700,75529511719289,1), (221562540,517400233361639,0), (225042300,126082491571664,0),
  (228410280,54260137042739,1), (229566841,541009265695153,1), (231700500,463494039294914,0), (233809740,114068251558889,0), (235860660,402875524237814,1), (237824100,312271842544289,1),
  (242222281,509512830299728,0), (247830721,107443589801803,1), (249361621,447993793170178,0), (253244761,252642548656753,0), (253711440,297281858885639,0), (258653941,403326095946028,1),
  (263620980,48582480558239,1), (263849400,66822385291289,1), (266308441,517097597039278,1), (268009560,384532326364814,0), (274371181,119719875498478,0), (275902081,233273005188478,1),
  (276917821,171535596655678,1), (280154700,253174648263164,0), (280256760,485638286069564,1), (283216500,139730704274789,0), (291517261,64843141861753,0), (292333741,127086270834778,0),
  (293864641,240639400524778,1), (301893480,80792262537614,0), (304955280,345676774679864,1), (304989181,70367938363978,0), (308050981,423583683120853,0), (309241800,70834526549414,0),
  (312405660,290741808668939,0), (314369100,149694332824664,1), (315190321,135067572312928,1), (321071040,21042033774389,1), (321420841,493841042593153,0), (323121960,133296026925689,0),
  (323627281,97255350665728,0), (323666161,204710025643378,1), (324550800,58496542265789,0), (325158181,513471245260228,0), (332307360,171292651091189,0), (334270800,257242248925289,0),
  (335369160,108292501253564,1), (337104180,150780297279239,0), (337138081,210234822145603,0), (337332600,496904863992164,0), (338430960,221845630943564,1), (338668981,374231745986353,0),
  (341730781,147343858009603,0), (344554560,524617581549689,0), (351222361,357024079410253,0), (353637900,103153494230414,1)
])

set_option maxRecDepth 4096 in
private def orb175 : Orbit := (580103632733625, 576178708093243, [
  (3027780,362461042081393,0), (9151380,463567001786143,1), (13165859,418621072951709,1), (21432600,97726963572493,1), (33441779,285586787742884,0), (33645780,186999619570018,1),
  (39565379,411805458821384,1), (48376559,110280651562709,1), (56405279,52693686176759,0), (56643300,162037341829618,0), (57561959,299608658180459,1), (61236000,553140525050368,0),
  (64263780,137647682435518,0), (68652479,406018616635259,0), (71340059,356603594428709,1), (77837879,90908681745509,1), (86649059,520818889672709,1), (89710859,180377872005959,0),
  (100801379,9346962631634,1), (103488959,161707117028084,1), (117879300,189442952937493,1), (124002900,189661324340743,1), (125533800,76217380352368,1), (127030680,76831246630393,1),
  (138699659,80363769317459,0), (154008659,244579064561459,0), (154620900,241196975507743,1), (156151800,152974928594743,1), (160744500,64862067383368,1), (164724959,87133282818209,1),
  (165099179,401432817167009,1), (185000879,534202630343009,0), (188062679,420758686354634,0), (189831600,456838736217118,0), (191328480,457452602495143,0), (194186279,17317518850259,1),
  (197452080,28898723617018,0), (200309879,93092395778009,1), (200513880,129895497620143,0), (202997459,119343064797584,0), (206059259,384227576939834,1), (206433479,118423478555009,1),
  (217149779,314084255867009,0), (218918700,520930743070993,1), (226539180,521762980752268,0), (232458779,125192992055759,1), (232662780,496759455080143,1), (234193680,433759305242518,0),
  (246474900,194028752405743,1), (248005800,358025676246493,1), (249298679,346184852144759,1), (252598500,244690917959743,0), (255422279,144518861243384,1), (258688080,485076585006268,1),
  (260218980,245523155641018,1), (266342580,220519629968893,0), (270357059,423206872419959,1), (281685600,81785851135243,1), (287571179,378394634124134,0), (289306080,334837059570268,0),
  (292367880,208836759895018,1), (299444159,114757265329334,0), (302880179,340834752765134,1), (310772700,297209240441368,1), (315365400,385649658757618,0), (321489000,57983368180993,0),
  (322781879,448382668865759,0), (322985880,58597234459018,0), (325469459,373745749583834,1), (330640380,424587706306018,1), (331593059,424298729436209,0), (343840259,575848483291709,1),
  (346902059,411960745152584,1), (353637900,576178708093243,1)
])

set_option maxRecDepth 4096 in
private def orb176 : Orbit := (580103632733625, 296991157880926, [
  (40994219,137073434056313,0), (91325867,131484846225578,1), (101039400,462735052947676,0), (151371048,85965128014456,0), (178396020,108972686440126,0), (179081399,76300672531838,0),
  (185977739,471455165214788,1), (198710820,390912698418751,1), (243073019,302817329123063,1), (261579780,378021506580226,0), (273384839,501710003203163,1), (323716487,496121415372428,1),
  (353637900,296991157880926,0)
])

set_option maxRecDepth 4096 in
private def orb177 : Orbit := (580103632733625, 38280733213231, [
  (39565379,535518263854328,0), (89897027,136009501700918,1), (140228675,176306200785833,0), (190560323,520073672505323,0), (240891971,423669638389388,1), (291223619,535048140901028,0),
  (341555267,398536092101993,0), (353637900,38280733213231,1)
])

set_option maxRecDepth 4096 in
private def orb178 : Orbit := (580103632733625, 470268173117251, [
  (13846140,28898319217276,0), (14463479,362258025087713,1), (64795127,276417946562603,0), (78455099,8671048945313,1), (128786747,502934603153828,1), (133703460,242085308057101,0),
  (151559100,138780382983751,1), (155034000,393096412451251,1), (159286619,539051513158913,1), (209618267,453211434633803,0), (209806319,290435670558788,1), (223438619,343052780103788,0),
  (239233500,531216325006876,1), (273958319,94436937503663,0), (312128759,473806297323113,0), (326800980,326798854424551,1), (353637900,470268173117251,0)
])

set_option maxRecDepth 4096 in
private def orb179 : Orbit := (580103632733625, 329217381271033, [
  (9430139,505803417796304,0), (46920179,252291203065529,1), (47525940,493733543781733,1), (50764439,399347358711929,0), (56105579,416397312607904,0), (56888039,424678441488929,0),
  (68890500,142509831492283,1), (73483200,357059735185408,0), (85192679,309722882120279,1), (87329340,217712090073733,0), (88254479,70169452755029,1), (91316279,335053964897279,0),
  (97977600,130936147120033,0), (102570300,446373639114658,0), (102815039,564217768165679,0), (111823740,571692134741983,0), (114279779,556155010687904,0), (116416440,307025994002983,0),
  (118124039,123107533600679,1), (121185839,463657736969054,0), (128595600,333803180739283,0), (129588779,316819952725904,0), (134963939,344099393689679,0), (143366879,20708329918904,0),
  (145503540,295452309630733,0), (151627140,573111548863108,1), (160744500,398004373294783,0), (163806300,221560279468783,0), (169929900,473997621625783,1), (173236439,174533999066054,1),
  (174590640,258656728183108,1), (178577579,443802923715779,1), (179183340,19212484519483,1), (199017000,462423937253533,0), (206739540,297636023663233,1), (208270440,562520535805483,1),
  (208447139,93190651355429,1), (209801340,222079518138733,0), (211332240,386076441979483,1), (211508939,257187575196179,1), (215924940,272741683692733,1), (219911879,337346864631404,0),
  (231410639,314291697146054,1), (234227700,22296374003158,1), (238888440,134840142540358,1), (239813579,318785295355154,1), (245937179,167563098604529,1), (249781439,188509768874054,0),
  (263314800,389051145761533,0), (263559539,295948499273054,1), (266376600,490047919764658,0), (271037340,98153746794358,1), (275806739,397054458977804,0), (277160940,249703500649858,0),
  (289340100,49483613707783,1), (290333279,401657242888529,0), (296994600,112811320650283,0), (301832039,403823972478554,0), (309309840,313904693205358,0), (313296779,471426906226904,1),
  (316358579,307539168087779,0), (322482179,4985588884904,0), (324550800,265125374417158,0), (336260279,314199495886904,1), (339322079,225977448973904,0), (339927840,466327932673858,0),
  (346228139,284811557707304,0), (353637900,329217381271033,0)
])

set_option maxRecDepth 4096 in
private def orb180 : Orbit := (580103632733625, 537477761042731, [
  (16839900,565101743553856,0), (67121579,314744775168578,1), (101039400,123118023375856,0), (117879300,150742005886981,0), (168210948,474223659755536,0), (218542596,361652156495866,1),
  (218680679,149000880101828,1), (269012327,295202254670168,1), (269200379,480488670235328,1), (319532027,46586412070043,0), (353637900,537477761042731,0)
])

set_option maxRecDepth 4096 in
private def orb181 : Orbit := (580103632733625, 69739918375636, [
  (23616479,510542675856968,1), (45654840,260652330841411,0), (95986488,565870856351491,1), (146318136,120908961158221,1), (196649784,130167186252976,0), (246981432,1637755093756,0),
  (297313080,23157395814061,0), (327857339,121965321867143,0), (353637900,69739918375636,0)
])

set_option maxRecDepth 4096 in
private def orb182 : Orbit := (580103632733625, 286821173227343, [
  (50331648,563084555571383,1), (63372661,91960421830786,1), (113704309,571439327134366,0), (164035957,119598732738721,0), (214367605,335217933904726,1), (264699253,396999180677881,0),
  (315030901,510234810763186,1), (353637900,286821173227343,0)
])

set_option maxRecDepth 4096 in
private def orb183 : Orbit := (580103632733625, 577221356434231, [
  (50331648,442123063477786,0), (78211980,357457228901281,0), (94473659,363012134333603,1), (144805307,158399849580818,0), (195136955,152838553983233,1), (245468603,132034967976848,0),
  (270731279,101505099894953,0), (321062927,476996447875793,0), (353637900,577221356434231,1)
])

set_option maxRecDepth 4096 in
private def orb184 : Orbit := (580103632733625, 137980403284478, [
  (50331648,279595978384568,0), (55690621,323500475695906,0), (106022269,412342056772336,1), (156353917,184361266895041,0), (206685565,172139024956771,1), (257017213,214732704431026,1),
  (307348861,430304453126056,1), (353637900,137980403284478,0)
])

set_option maxRecDepth 4096 in
private def orb185 : Orbit := (580103632733625, 66935728248143, [
  (10199401,455985551048536,1), (49397040,455513082237968,1), (99728688,557516084788508,1), (150060336,425212026744623,1), (200391984,516127250640938,0), (250723632,254001158598578,0),
  (250822861,154577208538261,0), (296477701,345489621004036,0), (301995540,372641134704593,1), (352327188,474644137255133,0), (353637900,66935728248143,0)
])

set_option maxRecDepth 4096 in
private def orb186 : Orbit := (580103632733625, 8936469314281, [
  (4218599,560412603824828,1), (54550247,300770725453043,1), (80559479,158944057996478,1), (90187020,504940421958481,0), (140518668,152016654260161,0), (157546620,35332719269356,0),
  (207878268,262512584304661,1), (235758600,395672224470031,1), (256817099,477540656291453,1), (307148747,217898777919668,1), (353637900,8936469314281,0)
])

set_option maxRecDepth 4096 in
private def orb187 : Orbit := (580103632733625, 162677030479718, [
  (50331648,558171198998258,0), (50519700,494164820613218,0), (51642360,437075256756893,1), (72830221,268239523929886,0), (123161869,248630587105591,0), (140189821,378735453974386,0),
  (152681760,519947204290268,0), (169004761,542023883929036,0), (219336409,329047069526866,1), (241229221,544479349041136,0), (253204261,100040163751036,0), (253721160,22715519090018,0),
  (303118200,411292873079843,1), (337403761,238160076306661,1), (353637900,162677030479718,1)
])

set_option maxRecDepth 4096 in
private def orb188 : Orbit := (580103632733625, 378428947430288, [
  (31103881,267096112776001,1), (43623360,314762244880838,0), (77132941,226580938426351,1), (88690140,509182464649613,0), (93972841,254204920937476,0), (137926800,160067942818538,1),
  (142514521,317257757208901,1), (161332441,364700850981976,1), (211664089,345623284572256,1), (245702160,480506139947588,1), (280227481,427139820975376,1), (296221860,231890297347463,0),
  (346553508,375340192234853,0), (353637900,378428947430288,0)
])

set_option maxRecDepth 4096 in
private def orb189 : Orbit := (580103632733625, 117671862782228, [
  (50331648,557364403318568,1), (50519700,449159652915728,0), (100851348,308748560718443,0), (151182996,117462386656733,1), (176631721,293256036345781,0), (226963369,214715936831086,0),
  (260831221,431375948901406,0), (311162869,352835849386711,0), (353637900,117671862782228,0)
])

set_option maxRecDepth 4096 in
private def orb190 : Orbit := (580103632733625, 111775834894478, [
  (50331648,319885502284193,0), (50519700,443263625027978,1), (67801741,262984907157481,1), (75218220,347500485656078,0), (101039400,194647782427853,0), (125737920,98884643055953,0),
  (152001241,401104819713106,0), (162853621,70844762135656,1), (176257620,430372433189453,1), (226589268,58378467845543,1), (236200741,539224732268731,0), (247053121,208964674691281,0),
  (297384769,63930482886961,0), (314412721,319460604735781,1), (353637900,111775834894478,1)
])

set_option maxRecDepth 4096 in
private def orb191 : Orbit := (580103632733625, 262290116365786, [
  (50331648,19505605419991,1), (100663296,351836720095096,1), (101039400,428034011432536,1), (101964539,374606477333843,0), (152296187,167068015777508,0), (202627835,39349757201873,1),
  (252598500,96546221299036,1), (253523639,208862582267093,1), (257463360,568609389100261,0), (304043339,540350372400593,0), (305165999,483260808544268,0), (353637900,262290116365786,1)
])

set_option maxRecDepth 4096 in
private def orb192 : Orbit := (580103632733625, 462749611041226, [
  (942959,345018122733038,1), (16839900,490373593552351,1), (17855640,359444685967876,1), (21330540,33657082701751,0), (34695540,387068668479001,0), (39113399,144283849818863,0),
  (88350059,375272960721413,1), (95086019,32735577583463,0), (101982359,427890070266413,1), (118895040,525188581034626,0), (152502059,179274227666288,0), (202833707,281124370234553,0),
  (209597339,10636391574563,1), (250620480,277186604712526,1), (287294040,221324773412251,1), (294136920,133103419741801,1), (297164819,198479472650213,0), (304061159,13530332599538,1),
  (353637900,462749611041226,0)
])

set_option maxRecDepth 4096 in
private def orb193 : Orbit := (580103632733625, 18204267208636, [
  (9430139,431179228869143,1), (59761787,14986891507433,1), (110093435,345848579756798,1), (113014440,319612609718911,0), (163346088,40141703027116,1), (213677736,312857424614971,0),
  (264009384,255621557420101,0), (311425679,156781002591968,1), (353637900,18204267208636,1)
])

set_option maxRecDepth 4096 in
private def orb194 : Orbit := (580103632733625, 495380421424643, [
  (22718761,495127411906636,0), (34693801,50688226616536,1), (85025449,69294285360991,0), (99916740,55238300080718,0), (150248388,549327157166633,1), (200580036,256520117733998,1),
  (250911684,521695721423813,1), (301243332,252690930179078,1), (351574980,111217184867543,0), (353637900,495380421424643,1)
])

set_option maxRecDepth 4096 in
private def orb195 : Orbit := (580103632733625, 238207309232401, [
  (5210039,115279968011963,1), (48993779,209201508549788,0), (50276819,309700187780738,0), (69201659,341796624603188,0), (100796519,61084345180613,0), (119857320,451394298072226,1),
  (137712960,348089372998876,0), (168399000,514447134343651,1), (187216920,561890228116726,0), (208547460,132797699777251,0), (214185179,96074723028038,0), (251072579,374945403616538,1),
  (252598500,72463414165651,0), (257808539,32408020478588,1), (271280459,507540519669938,1), (271416420,119906507938726,0), (296114940,508483861928551,0), (302875319,226828240247363,1),
  (308328239,363895810612088,1), (309586860,298541594844001,1), (312954840,536107844439676,1), (353637900,238207309232401,0)
])

set_option maxRecDepth 4096 in
private def orb196 : Orbit := (580103632733625, 455182986440953, [
  (1409400,429824173961953,0), (3465299,171401971144289,0), (6769980,188825680501228,1), (7192919,344222832782714,0), (7805279,579452508363614,0), (9112619,451902464967839,1),
  (10254719,133166871541589,1), (15799860,438428007250003,1), (19780200,116679581701453,1), (19984320,332350458597928,0), (23046120,212901301020178,1), (27094619,271286784097214,1),
  (27556200,565569730783828,0), (30618000,370454881979953,1), (30870839,343072743392264,0), (32148900,436839788567953,1), (33932639,56351090925014,0), (34083299,78594124763039,0),
  (38355120,195759145865053,1), (39730619,409538412737339,1), (45927000,555087903427828,1), (46179839,195781231900139,1), (47710739,481192655947889,0), (52696980,36511626734353,0),
  (58101419,747145853339,0), (62766900,251224095805453,0), (63019739,333901144455764,0), (64701299,414558528663164,0), (66081539,501173639345264,1), (67763099,354833949874289,0),
  (71490719,376323429060464,0), (76083419,72350435736464,0), (76797839,102973385518889,1), (81541199,552678441218789,1), (84078000,4327494729328,1), (84282120,169554577475053,1),
  (89861519,17975956327214,1), (96446700,223600113294328,1), (96699539,30037336833389,1), (98230439,315448760881139,1), (101685780,193520665671103,1), (104028419,189420038261339,0),
  (104183820,553342318686928,0), (105782879,181579811642114,0), (109184760,225406703379628,1), (110224800,39185463249703,1), (113286600,499839938405578,0), (113690099,89512694925539,0),
  (115220999,248814633596414,1), (116431020,529539835732678,1), (117757800,556807144951828,1), (117961920,141930594963928,1), (119492820,510978266456428,1), (120056580,561367294445728,0),
  (120868319,327539950816964,1), (121023720,249478511064553,1), (122010419,210579533993714,0), (123541319,294215781438464,1), (127317539,517333123185764,1), (128595600,482697783250453,1),
  (128999099,43108771734914,0), (130379339,306277161944639,0), (134597700,252943337329453,0), (141333660,131397814280503,1), (144395460,188501936230378,1), (149906700,437576358777328,1),
  (151641720,114306612452803,0), (151709879,17146144994864,1), (152628419,142993584687839,0), (154548119,23676143194589,0), (157935539,273193894352264,1), (159466439,356830141797014,0),
  (159704460,474022545979753,0), (161147999,513153217230539,0), (162528239,549324533761889,1), (165215700,420434203622203,0), (165983580,257721858226603,1), (168481620,390546437564053,1),
  (169468319,281113497243464,1), (170012520,179490476322928,1), (174522600,456493214860453,0), (174775439,411313806907889,1), (176306339,494950054352639,1), (180524700,529401533843953,0),
  (181292580,215357805996103,1), (182055600,116570395999828,0), (183790620,474291870710428,0), (184354380,121130545493728,0), (186697019,216279720861089,0), (186920579,578797394153864,0),
  (190322460,288406853217253,1), (199099620,230152641876928,1), (199663380,230097875715478,0), (200475119,10573858999589,1), (200630520,170428063088053,1), (200698679,398313429367739,0),
  (202006019,195097694745839,0), (204679019,161773525367339,1), (211142700,394229635232203,0), (213441480,398789784726103,1), (214972380,187733823484978,1), (215939520,506392466988178,0),
  (216503280,506337700826728,1), (216926219,48984695588714,0), (226451700,477975068378578,1), (227982600,90365827609828,0), (231044400,197913743710453,0), (232624019,480618304495214,1),
  (232779420,202528659365803,1), (232847579,338698036280489,1), (237542339,233668670364014,1), (237780360,76368220661503,0), (240351300,208750857873328,1), (242285699,532042343611664,0),
  (243816599,363459620302664,0), (244822500,366605652721078,1), (245026620,481388941316053,0), (247933019,358548690078464,0), (248156579,40075142336114,0), (251218379,232569534300989,0),
  (256151160,519880540662253,0), (257594699,208197552591914,1), (258974939,521809736952389,1), (261662400,62741845098703,1), (263193300,431789516591203,0), (263397420,168244349055553,1),
  (264384119,169962452989214,1), (264772919,496668602634089,0), (266459220,174904676854678,0), (271222139,509908495475264,0), (272753039,316103875090889,1), (277175520,387380052216928,0),
  (278502300,338981670209953,1), (280237320,444484174166803,1), (280305479,232678720002614,0), (281224019,308082365544839,0), (287809200,274153093146703,0), (288062039,67924775297264,1),
  (289340100,517091279262328,1), (290749500,239513496029578,1), (296110080,427287252850228,0), (298452719,192804795011714,1), (301514519,259189701599714,1), (303118200,206567143840828,1),
  (304901939,206044687852889,1), (305139960,21120255639253,1), (309324420,268149266042428,1), (313372919,298910766608339,0), (313761719,499507430876339,0), (314903819,4218557922464,1),
  (315292619,330924707567339,0), (320210939,83975073436139,1), (320448960,558859836142378,1), (324954299,180573570080789,1), (327695220,55892262083428,1), (330212819,437030679163964,1),
  (333274619,24199541319839,0), (335519939,390677709300764,1), (336798000,178943161329703,0), (339738300,144303564212578,0), (344535120,332132087194678,1), (345098880,155524041505603,1),
  (347052719,575150591719589,0), (347665079,205054737491489,1), (352359839,528797621856389,0), (353637900,455182986440953,1)
])

set_option maxRecDepth 4096 in
private def orb197 : Orbit := (580103632733625, 313315514906279, [
  (6701821,280549364858533,0), (15887340,217236950174129,0), (25310761,113929557829858,0), (28134540,507998473601504,0), (30618000,296173359751154,0), (37319821,372374539925158,0),
  (48036240,409840527840629,1), (71237761,440831548495108,1), (78654240,342254578534754,0), (79606800,425121673370279,0), (83246821,320948074459783,0), (86308621,302386505183533,1),
  (94915800,530049132631904,1), (95494140,480374491090379,1), (99508500,150410448081779,0), (100324861,415828022822983,1), (101855761,406547238184858,1), (103148521,578626330294783,1),
  (110224800,332313826989029,0), (110803140,232195391296754,1), (111755700,88065412453904,0), (114817500,406669289795654,0), (126112140,110125776880004,1), (128595600,226185325009529,0),
  (131657400,544789202351279,1), (135297421,181954676291158,0), (136828321,551002347783658,0), (142373700,171810845600279,1), (143904600,28450019366654,1), (146013840,314630596023629,0),
  (147544621,82486502110783,0), (159791940,386365601991254,0), (160744500,166569931922279,0), (164384521,358726327222033,0), (173570040,231103534280504,1), (179693521,291140377916158,1),
  (186055261,47435465540233,1), (190409940,369223446836129,1), (196771561,461686017505483,1), (199833361,266571168701608,1), (207249840,507343359391754,1), (215142361,451204190149483,0),
  (216673261,542810993812858,1), (233513161,238947186190483,1), (241882200,336790440755654,0), (242460540,85340622611129,0), (243991321,178788290944033,1), (247291261,130198227371983,1),
  (248822161,423580207638358,0), (253176840,267244001518379,0), (260253000,558546600756029,0), (260831221,455028116055283,1), (262600261,239165557593733,0), (264131161,406438052483233,1),
  (279202021,217549215020908,0), (285325740,106741020129629,0), (294749161,473041330474483,0), (296041921,493789040132158,1), (297572821,484508255494033,0), (307710900,149864519573654,1),
  (311589061,169177522852108,0), (312881821,189925232509783,0), (314650861,74950262349733,0), (317474640,299344597796129,1), (320536440,239620019007254,0), (324550800,287984432129279,1),
  (325367161,463978917239608,0), (336798000,175195602350654,0), (337376340,377739931562879,0), (338907240,133491517027754,0), (343499821,4309539747283,0), (345030721,95916343410658,0),
  (346799761,460157417682733,0), (353637900,313315514906279,1)
])

set_option maxRecDepth 4096 in
private def orb198 : Orbit := (580103632733625, 85190908330036, [
  (43790339,208535025162218,1), (72224460,87646373442136,0), (122556108,86380634490841,1), (139584060,198142303486636,0), (145952399,234317408839268,0), (156423960,225766285997761,1),
  (168399000,361430733441286,1), (218730648,166797116912116,1), (246991799,317189356372643,1), (296388839,125663077628843,1), (297511499,68573513772518,1), (347843147,202677112600808,0),
  (353637900,85190908330036,1)
])

set_option maxRecDepth 4096 in
private def orb199 : Orbit := (580103632733625, 255474408898463, [
  (2444461,338548969025776,0), (21262381,385992062798851,1), (29121001,166841801543926,1), (42592921,537003167193001,1), (43783740,349395949436288,1), (94115388,258970071442928,0),
  (94303440,100780106836163,1), (101039400,338346356431838,0), (107935740,153397216381163,1), (126792421,95019447015001,0), (144823140,432267896969663,1), (146106180,532766576200613,1),
  (151559100,89730513831713,1), (165031020,564863013023063,0), (189661381,82128255176476,1), (195342840,183652054369538,1), (206501281,109752237687601,1), (210991921,233139359570626,1),
  (224356921,6447312614251,0), (227831821,260763342081751,1), (245862540,515139844503038,1), (252598500,172602461365088,0), (273860881,220248167732101,0), (312031321,398883254637376,0),
  (353637900,255474408898463,1)
])

set_option maxRecDepth 4096 in
private def orb200 : Orbit := (580103632733625, 952926351886, [
  (19023779,159401459430968,1), (69355427,490694435394008,0), (69543479,490889249564468,0), (70666139,433799685708143,0), (113014440,302361268862161,1), (163346088,419562016173991,0),
  (197213940,440481181417786,1), (214053840,468105163928911,1), (221102579,325145354497718,1), (271434227,76334697727133,0), (321765875,26575030111748,0), (353637900,952926351886,1)
])

set_option maxRecDepth 4096 in
private def orb201 : Orbit := (580103632733625, 245957783144828, [
  (25821180,93105079916603,0), (35584801,78160204144531,0), (58412221,463668226744231,1), (76340880,424592870050103,1), (101039400,328829730678203,0), (125771821,574164156788731,1),
  (142611721,21684506566231,0), (151559100,80213888078078,1), (177380280,507464817583478,0), (203983801,354400029255781,1), (254315449,507442802887711,1), (304647097,93737134546291,0),
  (305023201,520143924322531,1), (353637900,245957783144828,1)
])

set_option maxRecDepth 4096 in
private def orb202 : Orbit := (580103632733625, 174360871093163, [
  (12835141,458163811572976,1), (47530681,382482869010751,1), (50519700,505848661226663,1), (51005581,56695265744626,1), (101337229,399895857326656,0), (151668877,391880581943086,0),
  (188446500,287487656614913,0), (195182460,525053906210588,1), (205932661,542877357940426,1), (215929681,78619061388376,0), (219404581,332935090855876,0), (245702160,276438063610463,1),
  (252598500,91488923559788,0), (282273541,320043899017351,1), (289485900,370359604148288,0), (300129181,216738973944001,0), (309693780,502954720201688,0), (353637900,174360871093163,0)
])

set_option maxRecDepth 4096 in
private def orb203 : Orbit := (580103632733625, 11666111854906, [
  (50331648,485714848264336,1), (84199500,149786024410531,0), (93010799,443147160279578,0), (118831979,290294457051353,1), (169163627,516747322314068,1), (169351679,41678614451228,0),
  (208066320,120934309343356,1), (219871379,373166404584728,0), (269438400,453649832032906,0), (319770048,347594935708711,0), (353637900,11666111854906,0)
])

set_option maxRecDepth 4096 in
private def orb204 : Orbit := (580103632733625, 519987689655188, [
  (31594860,239275410232613,0), (81926508,462649238709503,1), (84233401,125919000574876,0), (87601381,363485250170551,0), (132634260,322147357765988,0), (138087180,459214928130713,0),
  (145124341,93208697474401,0), (181870920,553136468668538,0), (231301861,251147721291976,1), (281633509,133475466314881,0), (313523341,369448522585651,0), (332341261,416891616358726,0),
  (340165980,44855190463838,0), (353637900,519987689655188,1)
])

set_option maxRecDepth 4096 in
private def orb205 : Orbit := (580103632733625, 239215771462438, [
  (476280,53049297493963,1), (2007180,573428351438713,0), (5068980,554866782162463,1), (9055919,324473692802144,0), (9430139,482237326254569,1), (10586819,155890969493144,1),
  (16839900,515455596573688,1), (24364919,628901782394,0), (30618000,53600078699938,0), (52526880,241940561305213,0), (65828700,117582899852188,1), (69366780,518180386416463,0),
  (70291919,340633176642644,0), (75258839,572752272901694,1), (78320639,286030620434444,1), (83144880,31102971467338,1), (99984780,307342796578588,0), (102440819,180130195253894,1),
  (105502619,372624587218769,0), (111755700,394041096366688,0), (116824680,3478988956213,0), (128595600,90177288744313,1), (130602780,525277457022088,1), (156396539,364644325604444,1),
  (159213600,535109022866188,1), (161220780,339661764259588,0), (163806300,229825801122688,0), (165813480,488372689872838,1), (168269519,68869965298019,1), (171705539,166909019961569,1),
  (173236439,502764238160069,1), (174767339,535956691454069,1), (179591580,127404760300588,1), (183578519,47687939182769,0), (193369680,18655801482088,1), (194424300,296429079113938,0),
  (195955200,34929323722063,1), (200418419,185807851738394,1), (201949319,345109790409269,1), (202323539,502873423861694,1), (206916239,198900430537694,1), (211740480,8173974126088,0),
  (215727419,139403928547769,0), (217258319,323927764294019,1), (251312339,177827590124069,1), (255660300,76529076041188,1), (259198380,376238974303963,1), (262260180,256789816726213,1),
  (263185319,487378759626644,1), (266621339,131423666933444,1), (269683139,475249441350569,1), (277569180,239647661571088,1), (286523039,33265721172569,1), (289340100,48905093530063,1),
  (292401900,232118700856813,0), (292878180,348614991792838,1), (295334219,352097675313269,0), (298770239,21364479695444,0), (299926919,249899858592269,0), (301832039,12083695057319,0),
  (312174119,490217587868894,0), (313705019,321634864559894,0), (319958100,266839753973563,0), (324550800,264219297134563,0), (332075819,139840671354269,1), (335511839,288323520168569,1),
  (339859800,297520936130188,1), (353637900,239215771462438,0)
])

set_option maxRecDepth 4096 in
private def orb206 : Orbit := (580103632733625, 494831304000788, [
  (50331648,122378758710053,1), (86070481,202894920220501,0), (136402129,433743424830406,0), (165191400,381704518479038,0), (197481121,253056564653401,1), (247812769,207665244152056,0),
  (250994581,224818715864251,1), (301326229,566163150518656,0), (304401240,263842193098238,0), (353637900,494831304000788,0)
])

set_option maxRecDepth 4096 in
private def orb207 : Orbit := (580103632733625, 566001919005031, [
  (5987520,343782326359981,1), (10138079,246729362102978,0), (60469727,83389272564443,0), (60657779,578217152236478,0), (84199500,124018198827031,0), (134531148,15670402768711,0),
  (135875999,233838170264453,0), (186207647,70498080725918,1), (191226420,67542501248731,1), (236915399,316710117797828,0), (287247047,153370028259293,1), (337578695,69850141701458,0),
  (353637900,566001919005031,0)
])

set_option maxRecDepth 4096 in
private def orb208 : Orbit := (580103632733625, 526825903492643, [
  (12002461,290513407061386,1), (62334109,243389673427591,0), (99916740,86683782148718,1), (101039400,29594218292393,1), (113041861,456257302128136,1), (125016901,11818116838036,1),
  (151559100,361082008425893,1), (201890748,543336501670808,0), (252222396,323902253730173,1), (281440861,152393494505761,0), (331772509,105269760871966,1), (353637900,526825903492643,1)
])

set_option maxRecDepth 4096 in
private def orb209 : Orbit := (580103632733625, 564998403293078, [
  (23337601,388902710969281,1), (73669249,328705809327586,1), (124000897,511154071858666,1), (174332545,368236545075271,1), (214564021,470546925946606,0), (227899980,577889595131603,0),
  (252598500,482126455759703,0), (281923621,939223257481,1), (332255269,134110199193661,0), (353637900,564998403293078,0)
])

set_option maxRecDepth 4096 in
private def orb210 : Orbit := (580103632733625, 168671776106588, [
  (12076981,433487843005726,1), (50519700,500159566240088,0), (77458561,524164661788276,1), (127790209,416865048465556,1), (151559100,2927881039838,0), (158455440,398082373722788,1),
  (180475981,129624035383351,1), (197315881,157248017894476,0), (215171521,53943092821126,0), (247145580,528835890942113,0), (281515381,295367930450101,0), (303118200,417287618706713,1),
  (353449848,365841036193478,1), (353637900,168671776106588,1)
])

set_option maxRecDepth 4096 in
private def orb211 : Orbit := (1826252177124375, 1379164851685637, [
  (4490640,241670638505312,1), (6123719,1683096307215331,0), (8553600,1386618942204512,1), (11226600,1274807584421387,0), (16815719,1459473591649081,0), (24834719,378630466412206,0),
  (35526719,155007750845956,0), (41912640,502563806665937,0), (43545719,900416802733456,1), (44906400,961735782628637,0), (49717800,395224903194137,1), (54237719,676794087167206,0),
  (67359600,753021248100137,0), (71173080,33453043344737,1), (72948719,1198580423488456,1), (83397600,82153101401387,0), (93626280,1650990685940612,1), (98045640,1807029647469062,1),
  (99678719,639523634572831,0), (110370719,415900919006581,0), (112337280,868311181458737,1), (118389719,1161309970894081,0), (130977000,1379164851685637,0)
])

set_option maxRecDepth 4096 in
private def orb212 : Orbit := (1826252177124375, 1225722545668637, [
  (1069200,85246696280762,1), (2041319,232200308788456,1), (7555680,1080119310866612,0), (12733319,8577593222206,0), (18711000,443043041186762,1), (20752319,753986645109706,1),
  (23201640,1131801005130812,1), (30008880,871404776338112,0), (39463319,1275772981430956,0), (42233400,920104834394762,0), (56133000,703936209347387,0), (67430880,1132297944498737,0),
  (68866319,1573936602185956,0), (71850240,1288336906027187,1), (87577319,269470761382831,0), (95596319,1014879813270331,0), (97297200,1538794347461387,0), (104852880,1393191112659362,1),
  (106288319,791257097704081,0), (130977000,1225722545668637,1)
])

set_option maxRecDepth 4096 in
private def orb213 : Orbit := (1826252177124375, 263136257582206, [
  (9233881,586409066739512,1), (10692000,39513542015956,0), (11906881,474597708956387,1), (18711000,784922593903456,0), (26875681,944205411645512,0), (30617881,1518170381598887,0),
  (31366321,1632963375589562,0), (38102281,839848144381262,1), (45586681,161525907163637,0), (56133000,2243089421581,0), (64297681,1205098579806137,1), (66825000,1604872550979706,0),
  (68039881,1779063549759512,0), (74844000,524029425742831,1), (83008681,422419075324262,0), (85536000,300406710176581,1), (86750881,996384045277637,0), (93555000,1045815762064081,1),
  (105461881,213704540795762,0), (106531081,899480868532262,0), (109275361,1320388513164737,1), (112266000,1567602098385331,1), (130977000,263136257582206,1)
])

set_option maxRecDepth 4096 in
private def orb214 : Orbit := (1826252177124375, 1420536527205812, [
  (17962560,523064028733262,1), (20149679,1129490137849081,0), (28168679,48647012612206,1), (32931360,992671731422387,0), (36673560,1566636701375762,0), (38860679,1651276474170331,0),
  (46879679,570433348933456,1), (48648600,1577072428102187,1), (52711560,895768554677012,0), (57571679,346810633367206,0), (65590679,1092219685254706,1), (67359600,794392923620312,1),
  (76282679,868596969688456,0), (81651240,1681926634734362,1), (89064360,470885395101137,0), (90133560,1156661722837637,1), (103012679,309540180772831,0), (108844560,373982218355762,0),
  (119001960,1410100800479387,0), (121723679,831326517094081,1), (130977000,1420536527205812,1)
])

set_option maxRecDepth 4096 in
private def orb215 : Orbit := (1826252177124375, 1184889057448112, [
  (3136439,366403400936581,1), (11903760,662605781758937,1), (18711000,402209552966237,0), (30935520,450909611022887,0), (45904320,920517313712012,1), (52390800,89137751173487,0),
  (59269439,105510232775956,1), (71101800,1132710423815987,0), (74844000,1706675393769362,1), (77980439,627296569097206,1), (85999320,1069599124089512,1), (85999439,1372705620984706,1),
  (86747760,1184392118080187,1), (89812800,350030919334112,0), (96691439,1149082905418456,1), (104710439,68239780181581,0), (115402439,1670869241739706,0), (123421439,590026116502831,0),
  (130977000,1184889057448112,1)
])

set_option maxRecDepth 4096 in
private def orb216 : Orbit := (1826252177124375, 216879648433456, [
  (8019000,962288700320956,0), (8086921,1096534023505937,1), (11080681,1555705999468637,1), (12149881,415230150080762,0), (14822881,303418792297637,0), (18711000,738665984754706,1),
  (26730000,1484075036642206,0), (33533881,1346991464940137,0), (34282321,1461784458930812,0), (34603081,206515615552262,0), (45441000,179609195839081,0), (52993321,679104954448937,0),
  (56133000,1782238657397206,1), (59729281,1712241900365012,1), (64152000,701395532160331,1), (64219921,574747687184687,0), (67213681,1033919663147387,1), (72025081,467408783712887,0),
  (74769361,888316428345362,1), (82863000,1223181868481581,1), (82930921,1618320359827187,0), (97222561,679601893816862,0), (101574000,1744968204802831,1), (104635681,1294812831308012,1),
  (108377881,42525624137012,1), (109126321,157318618127687,1), (112266000,1521345489236581,1), (120285000,440502363999706,1), (130977000,216879648433456,1)
])

set_option maxRecDepth 4096 in
private def orb217 : Orbit := (1826252177124375, 498439013493437, [
  (3334079,498249468414706,0), (7805160,391100110021637,0), (14026079,274626752848456,1), (14291640,1385972724607487,0), (29260440,29328250172237,0), (32737079,796413089169706,1),
  (44906400,81009944436437,1), (59126760,435824653134887,0), (59467079,237356300254081,1), (62868960,1009789623088262,0), (63617400,1124582617078937,1), (74844000,1020225349814687,0),
  (78178079,759142636575331,1), (88870079,535519921009081,0), (96548760,696717821295512,1), (96889079,1280928972896581,1), (101039400,1385475785239562,0), (107775360,592360554031262,1),
  (112266000,1281118517975312,0), (115600079,1802715309217831,0), (120071160,1173779614503512,0), (130977000,498439013493437,1)
])

set_option maxRecDepth 4096 in
private def orb218 : Orbit := (1826252177124375, 213786053554081, [
  (8019000,959195105441581,1), (10131361,323219763712862,1), (18711000,735572389875331,0), (25777321,374901457977062,0), (26730000,1480981441762831,1), (32513281,1408038403893137,0),
  (32584561,114505229184362,1), (37003921,270544190712812,0), (41066881,1415492494412012,1), (44488321,1418474130619562,0), (45441000,176515600959706,1), (47553361,584112931873487,1),
  (56133000,1779145062517831,1), (62450881,521001632147012,1), (66264361,1627685604515987,1), (69935281,1668931572053762,0), (74844000,474679221714706,1), (100621321,896687794298312,1),
  (101574000,1741874609923456,0), (112266000,1518251894357206,1), (114841681,1251502502996762,0), (120285000,437408769120331,0), (130977000,213786053554081,1)
])

set_option maxRecDepth 4096 in
private def orb219 : Orbit := (1826252177124375, 1569811809013456, [
  (874681,646189104932387,1), (1943881,1331965432668887,0), (5365321,1334947068876437,0), (18711000,265345968210331,0), (20654881,549285928187012,1), (23327881,437474570403887,0),
  (26730000,1010755020097831,0), (27141361,1544158542772862,0), (37422000,787132304531581,1), (45441000,1532541356419081,1), (49594561,1335444008244362,0), (58076881,810179096347637,0),
  (64152000,228075515615956,1), (74844000,4452800049706,0), (80209321,30481228073312,1), (82863000,749861851937206,0), (87016561,1596337176404987,0), (93555000,526239136370956,0),
  (94429681,385295936771762,1), (95498881,1071072264508262,1), (99241081,1645037234461637,0), (101574000,1271648188258456,0), (110146921,969696633451562,0), (112266000,1048025472692206,1),
  (120285000,1793434524579706,0), (124367281,1324511342150012,1), (124438561,30978167441237,0), (128857921,187017128969687,0), (130977000,1569811809013456,0)
])

set_option maxRecDepth 4096 in
private def orb220 : Orbit := (1826252177124375, 1606787633524081, [
  (2452561,1807732826495612,1), (6871921,137519610899687,1), (10692000,1383164917957831,1), (17421361,451088352060362,0), (21092281,492334319598137,0), (29645881,499788410117012,1),
  (33067321,502770046324562,0), (33388081,1073753380070387,1), (37422000,824108129042206,0), (47287681,857584755023012,1), (48114000,600485413475956,1), (54843361,711981520220987,1),
  (56133000,1345894465363456,0), (58514281,753227487758762,1), (65998681,74905250541137,1), (66825000,1122271749797206,1), (69740881,648870220494512,1), (70810081,1334646548231012,0),
  (73554361,1755554192863487,1), (74844000,41428624560331,0), (85536000,1644058086118456,1), (89521081,551967043749137,0), (93555000,563214960881581,1), (104247000,339592245315331,1),
  (107162881,909763388655137,0), (112266000,1085001297202831,0), (114718561,764160153853112,0), (119137921,920199115381562,1), (122131681,1379371091344262,1), (122958000,861378581636581,1),
  (130977000,1606787633524081,1)
])

set_option maxRecDepth 4096 in
private def orb221 : Orbit := (1826252177124375, 792619262556137, [
  (7555680,647016027754112,0), (12247319,791109783662206,1), (18711000,9939758074262,1), (30958319,1312896119983456,0), (48719880,1481874165868112,1), (49669319,8430279180331,1),
  (56133000,270832926234887,1), (60361319,1611059740738456,0), (68380319,530216615501581,1), (75913200,173929749489512,0), (79072319,306593899935331,1), (87091319,1052002951822831,1),
  (97783319,828380236256581,1), (109272240,1116126791075312,1), (112266000,1575298767038012,0), (116494319,1350166572577831,1), (117077400,1008787887603512,1), (130977000,792619262556137,0)
])

set_option maxRecDepth 4096 in
private def orb222 : Orbit := (2900518163668125, 292849836771214, [
  (50331648,367412841389134,0), (90663181,2471286184125203,0), (140994829,351140486283668,0), (191326477,748086569197958,1), (196465500,615129632734339,1), (246797148,689692637352259,0),
  (297128796,2153257694121529,1), (327027661,1820032526595728,0), (377359309,823262117539943,0), (392931000,937409428697464,0), (443262648,1011972433315384,1), (480457861,693587906419853,1),
  (511660681,123247670679578,0), (561992329,903620136506168,0), (612323977,1300566219420458,1), (628417321,1699656272647778,1), (678748969,739717840273493,0), (729080617,2296871188655033,1),
  (779412265,1176062143687148,0), (829743913,2615899409937713,1), (880075561,313953322090853,1), (930407209,2119684738908818,0), (932658181,675727320902078,1), (982989829,1456099786728668,0),
  (1033321477,1853045869642958,1), (1083653125,2472547722875948,0), (1133984773,2752177723659263,1), (1156922881,2662461682138703,1), (1165695300,1431571782507589,0), (1185256681,2747526009236453,1),
  (1235588329,627380311394918,1), (1244864581,354324476764703,0), (1295196229,582217292368793,1), (1345527877,426683725060583,1), (1362160800,1753851578470714,0), (1412492448,861575195199259,1),
  (1462824096,1358300864079154,0), (1513155744,670436153177149,0), (1563487392,1793300858018119,0), (1613819040,396144137981314,1), (1664150688,1390648965899734,0), (1714482336,1280102208268879,0),
  (1728896400,808497510312214,1), (1768189500,292849836771214,1)
])

set_option maxRecDepth 4096 in
private def orb223 : Orbit := (2900518163668125, 341112198085103, [
  (48791160,1049455419470903,1), (99122808,2428274715904118,0), (115912739,2723068788306589,0), (153430200,2115185741577353,1), (155205839,2207421114765589,1), (205537487,940637774920384,0),
  (255869135,2037338874229654,1), (263219220,2382772975341203,0), (301389660,220735944137153,0), (321829200,595866703465478,1), (351671339,2529700910728714,1), (402002987,1262917570883509,1),
  (452334635,2359618670192779,0), (502666283,2042439416307649,0), (548136839,2851980706691839,0), (598468487,1585197366846634,0), (648800135,2681898466155904,1), (699131783,2364719212270774,0),
  (749463431,2035414085499244,1), (799795079,1662419246704939,0), (829895220,1183541353628078,1), (880226868,2783352510150293,0), (917836920,1775922311922203,1), (936815220,2106533150229953,0),
  (941067839,596022134949964,0), (974985660,2845014282694028,1), (1025317308,1323315415459118,1), (1075648956,2330172827650658,1), (1125980604,315132886374023,0), (1176312252,2477233568873963,0),
  (1226643900,1711530302890853,1), (1227584160,2016294807360278,1), (1277915808,494595940125368,1), (1320901139,445624896833839,1), (1335092220,2426620566628703,0), (1385423868,1125913559482793,1),
  (1435755516,2353762831763333,1), (1486087164,559714750575698,0), (1517366639,767904692796964,1), (1531825020,992365855614578,0), (1543051620,697710042162578,1), (1593383268,916322073128543,0),
  (1643714916,762972219852833,1), (1694046564,488243176777073,1), (1744378212,1490136593809763,1), (1768189500,341112198085103,1)
])

set_option maxRecDepth 4096 in
private def orb224 : Orbit := (2900518163668125, 1565629841809478, [
  (10620720,1535491930731203,0), (60952368,1777032959038418,1), (69230700,2649103822523603,1), (119562348,146662588059068,1), (134453639,1420107283836964,0), (184785287,883230359354884,1),
  (195859620,2474707336109453,0), (224674560,558216816115403,1), (275006208,993125722000493,0), (301389660,1445253587861528,1), (330919139,1742387079800089,1), (381250787,1205510155318009,0),
  (431582435,2642324715189154,0), (469788660,2826452713417778,1), (496839420,2447960305424078,1), (547171068,2137021683508793,1), (597502716,743322259773083,1), (645672060,1110696466337903,1),
  (696003708,1545605372222993,1), (697654739,797033011641589,1), (736947839,281385338100589,1), (787279487,711347801507884,0), (837611135,214483585600279,1), (887942783,1295973169531399,0),
  (898270560,281976991004153,1), (917836920,99921791978453,0), (933413339,603665134063714,0), (983744987,1033627597471009,1), (1026628020,973804286338328,1), (1076959668,1215345314645543,0),
  (1127291316,374125541132333,0), (1177622964,431866959504698,1), (1227954612,161201024098013,1), (1278286260,1605853101811403,0), (1279226520,145084811004578,1), (1329558168,386625839311793,1),
  (1379889816,2445924229466708,0), (1395983160,1721493412972778,1), (1446314808,222723543079118,0), (1496646456,541711035033158,1), (1522809839,1570504521953089,0), (1573141487,2000466985360384,0),
  (1623473135,1503602769452779,0), (1673804783,2585092353383899,1), (1679982239,2408431991457214,0), (1730313887,2838394454864509,0), (1768189500,1565629841809478,0)
])

set_option maxRecDepth 4096 in
private def orb225 : Orbit := (2900518163668125, 1417644163443953, [
  (11396819,2530974743914339,0), (61728467,2513821759167259,1), (112060115,927830169550279,1), (162391763,2777441164413274,1), (212723411,1255828175896744,0), (263055059,1845851225434939,1),
  (313386707,2202165627355234,0), (363718355,1900543891880629,1), (369355140,2165333290078403,1), (404327819,275016172172464,0), (454659467,257863187425384,0), (504991115,1572389761476529,0),
  (545238540,449577042998528,1), (558193680,1021145011294853,0), (561500219,1112943641676589,0), (611831867,1095790656929509,1), (645262200,1056340011234953,1), (695593848,936476367163418,1),
  (733203900,1648720969529078,1), (783535548,2495696713346918,0), (784161119,124618934056339,1), (834492767,2041144725088009,0), (884824415,2388831911249779,0), (909960480,490150680803228,0),
  (926194500,312684862998953,1), (976526148,1712140257039293,0), (980626619,446898730019464,0), (1004780700,1150612332503078,0), (1055112348,2550067726543418,1), (1094593500,1693883988555203,0),
  (1144925148,192821218927418,1), (1195256796,2320906601106083,1), (1231789680,744905186183603,1), (1282121328,2300896481120318,0), (1332452976,1684999600527233,1), (1347362219,2402062825529089,1),
  (1386655319,1886415151988089,0), (1436986967,1869262167241009,0), (1484388180,2816703874517978,0), (1534719828,1472177005786568,1), (1583120819,2208694947951214,0), (1633452467,2191541963204134,0),
  (1683784115,605550373587154,0), (1734115763,2455161368450149,1), (1768189500,1417644163443953,1)
])

set_option maxRecDepth 4096 in
private def orb226 : Orbit := (2900518163668125, 2179142018044714, [
  (43205281,2605584597123953,1), (54431881,2310928783671953,0), (104763529,2242928347872293,0), (121791481,542993902959953,0), (172123129,474993467160293,1), (222454777,218463125848958,1),
  (222660900,1190817310424464,1), (272992548,1960893234393634,0), (279569761,1954330939594478,1), (329901409,109187628912443,1), (380233057,976032576386858,1), (419126400,1513097106387589,1),
  (469458048,2283173030356759,1), (504244321,946917913900403,1), (532168261,1125611464260728,1), (582499909,2180986317246818,0), (601398961,2209085444974853,1), (651730609,2297620910071568,1),
  (702062257,2197626469656608,0), (752393905,2274329804877848,0), (785862000,567743038229089,1), (836193648,2304658350087634,1), (856866481,724961406803078,0), (907198129,2038160096559668,0),
  (925241821,1499397564122903,0), (953165761,1678091114483228,1), (1003497409,2733465967469318,0), (1021620600,374375160651214,1), (1071952248,2111290472509759,0), (1122283896,112576930750279,1),
  (1172615544,2741773835215774,0), (1218086100,696654956614339,0), (1254555421,1557714860535278,0), (1304887069,2649921690202868,1), (1355218717,653080450690658,1), (1405550365,1733455150482773,0),
  (1455882013,949179674632088,1), (1506213661,1559216249123978,1), (1556545309,120494542155068,0), (1570022881,239130095337578,1), (1598837821,1223157739011653,1), (1611017100,1341214548540589,0),
  (1661348748,177611696731009,1), (1711680396,1079416318639654,1), (1762012044,808095059437024,0), (1768189500,2179142018044714,1)
])

set_option maxRecDepth 4096 in
private def orb227 : Orbit := (2900518163668125, 1625096996531453, [
  (50331648,2256430979639918,1), (78586200,2463024466035578,0), (113456819,1742472002012464,0), (163788467,2642478910915384,0), (214120115,2546872148479654,0), (252598500,796377521197703,0),
  (270629219,2580399471516589,1), (320563980,1664442901780103,1), (331184700,1634304990701828,0), (381516348,2265638973810293,1), (431847996,1332703210932083,0), (482179644,1241406146586323,1),
  (532511292,2541376529055263,0), (582842940,374711525521778,1), (633174588,2762839474807493,0), (673596000,1348857171420203,0), (684822600,1054201357968203,1), (689755619,1914354559859464,1),
  (740087267,1847522080873009,1), (752182200,2186784640924328,0), (802513848,2818118624032793,1), (852845496,1885182861154583,0), (897860700,435073368988703,1), (948192348,2447606477653418,0),
  (998523996,2895869840331458,1), (1004780700,1358065165590578,0), (1055112348,1989399148699043,0), (1095784319,453352818159964,0), (1146115967,1353359727062884,1), (1196447615,1257752964627154,1),
  (1246779263,1903591599074524,0), (1292249819,775632614123089,0), (1342581467,1675639523026009,1), (1387233540,1761989176531028,1), (1425778200,1910544815813078,1), (1476109848,2541878798921543,0),
  (1488715319,1097912410086214,1), (1539046967,1997919318989134,1), (1589378615,1902312556553404,1), (1599790500,243897870975203,0), (1650122148,875231854083668,1), (1659398400,751214502171578,1),
  (1709730048,830068835057543,1), (1760061696,2245171585624958,0), (1768189500,1625096996531453,1)
])

set_option maxRecDepth 4096 in
private def orb228 : Orbit := (2900518163668125, 2532163654887589, [
  (50331648,2327757191853634,1), (83081581,2854082588490578,0), (133413229,2390283984300293,1), (183744877,1715026477257083,0), (190001581,876556221424328,1), (240333229,1932076655345918,1),
  (290664877,2776138186414583,1), (340996525,1584249249688823,1), (391328173,1095757839540263,0), (404055421,2799799270476653,0), (417010561,470849075104853,1), (467342209,1682905409922818,1),
  (504079081,506044075044953,0), (532412881,591108402142703,0), (563201100,1909089382692214,0), (610999081,1429035871646828,1), (649169521,2167517004110903,1), (699501169,1482726539831618,1),
  (749832817,586477172699408,1), (798959700,1715721505114339,1), (817568521,648197965999028,1), (867900169,2863925665387868,1), (918231817,1967676298255658,1), (968563465,1935994626997148,1),
  (993451921,1832959882587278,1), (995425200,2038001301077464,0), (1045756848,2800434225932884,0), (1096088496,1031010657585904,0), (1146420144,2582544687012649,1), (1196751792,1301686170579244,1),
  (1247083440,470111384959939,1), (1297415088,2867106550251484,0), (1347746736,2255943350670004,1), (1388356200,2682560893003714,0), (1438687848,544475654191009,0), (1489019496,1675570249512154,1),
  (1539351144,326586115270774,1), (1545528600,619970198839714,1), (1595860248,1382403123695134,1), (1598672581,782283900156203,1), (1627006381,867348227253953,0), (1638232981,572692413801953,0),
  (1688564629,1628212847723543,1), (1738896277,2472274378792208,0), (1768189500,2532163654887589,0)
])

set_option maxRecDepth 4096 in
private def orb229 : Orbit := (2900518163668125, 2648011965507353, [
  (50331648,317538211102193,1), (87068520,2683206965447453,0), (137400168,1577396435702168,1), (183367800,735818509459478,0), (233699448,2272702306611818,1), (284031096,296351583771233,1),
  (315610139,2482569082860589,1), (351766800,2117017635015728,0), (402098448,753383268499943,1), (408042360,2628923647433528,0), (458374008,335281869709868,1), (508705656,329441899329533,0),
  (559037304,1623820574306648,1), (604365300,1288298159681978,1), (654696948,2825181956834318,0), (673596000,2371772140396103,1), (708541139,226610511118714,0), (758872787,2032312815001009,0),
  (809204435,870507676197154,1), (859536083,1596597801338899,0), (909867731,1874911104110494,1), (960199379,676472361031189,1), (1010531027,2477313595450234,0), (1060862675,2347659340035004,0),
  (1081638360,2352683822322278,0), (1101472139,871170103044964,0), (1151803787,2676872406927259,0), (1202135435,1515067268123404,0), (1252467083,2241157393265149,0), (1258644539,1709097572549089,0),
  (1269603720,651309585184703,0), (1319935368,512338443328793,1), (1347192000,2095532315284853,0), (1397523648,2665576724547818,0), (1447855296,2622904777485983,1), (1481305439,720772864928839,1),
  (1531637087,1559635780921759,0), (1541180520,153200948158703,1), (1591512168,566709456525293,0), (1641843816,367501608567083,1), (1677770939,1043052660891964,0), (1728102587,1881915576884884,0),
  (1768189500,2648011965507353,0)
])

set_option maxRecDepth 4096 in
private def orb230 : Orbit := (2900518163668125, 2104051610941339, [
  (5945281,1101182451329078,1), (7654500,1341935413598839,0), (9932220,1129354434288139,1), (15309000,2471461496909464,0), (24145981,483907153064453,1), (25921620,652746714950389,1),
  (30618000,2334433441370089,0), (31240080,1523125792543414,1), (31410180,1974196189445539,0), (31944780,1085843989960789,0), (32386921,2799746167628528,1), (39599280,1332603675633289,1),
  (45927000,1062420017438839,1), (48204720,597620067374389,0), (63413161,532599700993478,0), (65624580,229500532115914,0), (69706980,1470869169124414,1), (77361480,456534001028164,1),
  (80933580,218581961953414,1), (85015980,1207731628208164,0), (85968421,1966659264229778,0), (94031161,2128348730242853,1), (97799281,1096269094755953,1), (99848700,413031991151839,0),
  (107979480,2830777082863789,0), (108345481,2003226191176328,1), (114953461,602005411993103,0), (115999981,2244526591767578,0), (121859521,2187299303724653,0), (130466700,391194850826839,1),
  (138121200,511845051122464,1), (147612661,2051918739105353,0), (153090000,1742646938562589,1), (160880461,2806464727801853,0), (161366580,673661033900914,0), (163022220,1398497188793764,1),
  (168399000,722852485385089,0), (169021080,794311234196539,1), (175441021,2236978797964028,0), (178331220,2648673472400014,0), (183708000,1090262371353214,0), (185885161,2880092285930978,1),
  (186666120,2555853494274139,1), (191362500,706474630141339,0), (192154680,976784805101164,1), (193640220,872222106961264,0), (199152961,2121324450104978,1), (199809180,592997063889289,1),
  (200785921,37347916516028,0), (201975120,2418825438734764,1), (207463680,839756749561789,0), (208949220,987413022175639,0), (212616781,1184709513072203,1), (221144461,1539477312358103,0),
  (222796980,100588613730664,1), (229770961,2077650169454978,1), (232593120,2396988298409764,1), (235894561,1135705121536103,1), (238105980,89670043568164,1), (249332580,1737901000065289,0),
  (251986021,2380012067092778,1), (258543781,2758621401996578,0), (262430161,2266468642798478,1), (267071461,717308979121853,0), (268247700,1932351029263714,1), (272296080,1973742115575289,0),
  (275697961,246605953203728,1), (281821561,1952960098199228,0), (282604021,2840775727950278,1), (296816281,2704028551184078,0), (298865700,1910513888938714,1), (300702661,950780938217228,1),
  (304153261,1367825257658978,0), (314456580,942803788406539,1), (327434281,516493019127203,1), (331421220,17298063237514,1), (336798000,2242171523496964,0), (343616461,860342248250603,0),
  (344452500,1480055326154464,1), (345634981,1160312574631328,1), (346730220,1267474346843764,0), (350080261,167328468292103,1), (361088280,1607751643728289,1), (373361281,1838185937297828,0),
  (383517180,2101397531838664,1), (388352761,2887144295770853,1), (391195980,1619907651842539,1), (394768080,751408185883414,0), (398850480,1866667337515039,0), (399802921,2275654799828528,0),
  (407457421,751422405143528,1), (412730521,763517754534653,1), (415520161,1669768783417853,0), (417731580,356701874509039,1), (419288281,1142127089438453,1), (423174661,145536388732853,1),
  (427815961,2379661286362478,0), (434911561,1734588694949228,1), (437488981,1281508703435078,1), (480838561,1038529847089853,0), (484002421,894455674272278,0), (484511220,2808630525280639,1),
  (496930021,2282836792646528,1), (506379481,426584659711328,1), (512987461,412568219673728,0), (513643680,747494831688664,0), (535202521,1597696514949653,1), (536607180,731116976444914,0),
  (544261680,977876662117414,1), (545646661,1105824634524728,1), (547858080,1903317338027164,0), (555512580,1141201140684664,1), (558914461,1355932681713728,1), (560547421,659160487270403,1),
  (563167080,2270727223995289,1), (570821580,1886939482783414,1), (572378281,1932631569203453,1), (574427700,1840089111390589,1), (574903980,227789956123789,0), (582082200,1077972914048089,0),
  (583919161,1807888695973478,1), (586130580,1876020912620914,1), (587369761,1846604559284603,1), (590578981,1945903697823203,1), (593785080,861685744524664,1), (595656061,1379189236159853,0),
  (597186961,1931887257785603,1), (597391200,1823711256146839,0), (604093021,490553500472153,0), (620354700,798457517888089,1), (633296761,2537750050570853,1), (635459461,1372856465465603,1),
  (648923281,2453993294462828,1), (671569261,465405433728353,1), (683019421,1493339247685403,1), (688905000,2747701322020714,1), (699517620,928986540061639,0), (703377961,1103826362874353,1),
  (705540780,1362083815072039,0), (712004461,2020327676101853,1), (714826620,918067969899139,1), (716257080,522118212470914,1), (719658961,2892175503577478,1), (727517700,1478684439011839,1),
  (728946421,797280399826028,0), (734219521,1692142146855278,0), (735172200,2482101036945589,1), (744663661,191394383415353,0), (749304961,1794971854160603,1), (750481200,2597291952159964,0),
  (750957480,732773826139414,0), (759564421,2519138914452278,0), (764055061,1517309148715478,0), (764837521,1270139410074653,1), (767218921,112140122129153,0), (779049781,1007282747931578,1),
  (781381080,2879758135234039,1), (782936161,2406772269386603,1), (789035580,1108766054876539,1), (802327561,1967154239410478,1), (811999080,714059743502164,0), (818195461,2075033178828728,1),
  (832313761,1371100828707728,1), (835522981,1218180996492578,0), (835667280,1017056997937039,0), (836109421,1905515271319778,0), (836618220,1674737013905014,1), (842130961,2213040439469978,0),
  (843321780,2020473595870789,1), (844953120,2464683433417264,1), (858096180,123498546901789,1), (858630780,2135664511085164,0), (867916620,2448305578173514,0), (881083980,2531608260411289,1),
  (888738480,760616180053789,0), (897753661,981898863180353,0), (903571200,1100901911389339,1), (905408161,1223199263771603,0), (910049461,1691791366124978,1), (911701980,365909868679414,0),
  (912067981,2243980663259453,1), (947131261,72336907878353,0), (948321961,628322632297478,1), (949780080,1498559009677789,1), (954785761,1574732162238353,1), (956812500,538874578146964,1),
  (963072061,1107316839113603,1), (966744720,573053284508764,0), (974399220,1702579367819389,0), (979776000,18058781395714,1), (982053720,1318791626607514,1), (995085000,637687638117589,0),
  (1012671720,1044735515528764,0), (1016339281,1929901926662828,1), (1024866961,2789107667456228,0), (1027880161,670173685040978,1), (1034539981,1312626628398203,0), (1041828480,1912525332197539,0),
  (1042780921,727947479294153,0), (1048054021,1496699740946528,1), (1053055080,660238125026539,0), (1055708521,2368547568422153,1), (1069603261,2293720007438978,1), (1070793961,831953965828103,0),
  (1071970200,2620220949501214,0), (1080466981,2382100575815078,1), (1081053421,1303902055366028,1), (1085544061,302072289629228,1), (1093981021,170093466202778,0), (1109066461,1407908541899978,0),
  (1117557000,1811433930586339,0), (1125347461,1430724887326853,1), (1133488080,863098226220289,1), (1138811281,494109950294078,0), (1151133120,102450778760389,1), (1156621680,1423900253255539,0),
  (1158787620,601429435186639,0), (1164276180,1922878909681789,1), (1171138500,259905110495089,1), (1174096620,1725496233416014,0), (1179609480,931491803096914,1), (1185611461,1550941811028728,1),
  (1187239680,1023734656799914,1), (1187774280,135382457315164,1), (1188624661,1575869080020353,0), (1194237961,323581872849353,0), (1208798521,2150176165172153,1), (1210227480,531326206641289,0),
  (1211179921,866067391849778,0), (1219242661,1658304284747228,1), (1233190980,514948351397539,1), (1241211481,387277807126328,0), (1254725521,1454117317312778,1), (1265169661,836135951510978,0),
  (1268620261,2892603580852103,0), (1271269080,1521488007019039,0), (1278301500,814022546241964,0), (1286091961,1075325428537478,1), (1286578080,1636678922233414,0), (1303442161,277105159190978,1),
  (1308083461,115149834659978,0), (1310101981,1171777073301953,0), (1311877620,870572189692264,1), (1318851720,1456911539163139,1), (1342495620,344297107859764,1), (1348518780,777394382870164,1),
  (1354010461,1689061723584353,1), (1357804620,459488023074139,1), (1363317480,169921534262539,1), (1374544080,1818152490759664,1), (1376100781,2173386041286578,1), (1387641661,1796424197302853,1),
  (1402542421,1349760050048528,1), (1416422700,735129810945589,1), (1432013580,2037390447197164,1), (1437019261,130205329739603,1), (1447322580,1017595994019664,1), (1448978220,1111884722028139,0),
  (1453742521,413577580826528,0), (1454977080,255479796677164,1), (1460300281,792186915730328,0), (1468827961,768626258885603,1), (1471941720,2230492235176264,1), (1477454461,2063456028243728,0),
  (1478645280,936805507242664,0), (1485108961,665333118935603,1), (1485765180,810822538631164,0), (1516407480,1069611715652539,0), (1531240200,274912078596214,1), (1531716480,1689240572374414,1),
  (1536845281,178563272597828,0), (1540731661,1578052794052853,0), (1554679980,2807848085522539,1), (1560123061,1138434764076728,0), (1561653961,682256902687478,1), (1576214521,2382741709633403,1),
  (1584821700,2254448849057464,1), (1597763761,2675324034618353,0), (1600412580,656191321640914,1), (1600972981,2774623173156953,0), (1609213921,802739684907278,0), (1630408500,815114403258214,1),
  (1632686220,1611409306962514,0), (1639245481,2593920836967578,0), (1639831921,759065404257278,0), (1645853461,2201575940799353,1), (1647486421,1000365804848528,0), (1660414021,1001542584077153,0),
  (1661842980,209228386847539,0), (1663984620,2258868385854139,1), (1673069580,1857459343344664,1), (1677151980,1837733126584414,0), (1679293620,482417020415389,1), (1680724080,1599781087509664,1),
  (1684806480,2588930753764414,1), (1701476161,1222653335263478,1), (1705244281,316683185153453,0), (1707293700,1536552860873089,1), (1709130661,1716172706608478,1), (1711342080,1956272403315289,0),
  (1715424480,2188765157308789,1), (1718996580,59170837580914,0), (1743516781,1901513644240328,1), (1747403161,1913798826549728,0), (1753502580,1555881503030914,1), (1754062981,34062062369453,0),
  (1755057661,1020113858749103,1), (1768189500,2104051610941339,0)
])

set_option maxRecDepth 4096 in
private def orb231 : Orbit := (2900518163668125, 1968085680569453, [
  (33339719,466091150016214,0), (48381300,2770058125217828,1), (98712948,1037521668145043,1), (149044596,1684503007780583,1), (199376244,880223311823573,0), (229805219,788370945979339,0),
  (273929040,2319831057877778,0), (294368580,2694961817206103,1), (344700228,1671440911252193,0), (395031876,126919638338483,1), (445363524,31655493500348,0), (449812440,604074810797903,1),
  (500144088,2517904045193618,1), (546967080,1866242341872353,1), (597298728,842721435918443,1), (622736219,1432930537905589,0), (662369400,1986501668910203,1), (712701048,806444862059918,0),
  (763032696,2005905851917958,0), (779908619,2270858007409714,0), (799565580,1037522866538603,0), (802434600,382118303700578,1), (852766248,583260622406543,1), (903097896,263402574152708,0),
  (909354600,1305110100302453,1), (959686248,125053293452168,1), (1002569519,1282533299789464,0), (1052901167,2109931717111759,0), (1055033100,2453916992034953,0), (1105364748,2655059310740918,0),
  (1123408440,327834985686653,1), (1151332380,506528536046978,0), (1199035019,1604813095752589,1), (1249366667,2432211513074884,1), (1299698315,647501946500404,0), (1350029963,1690776534862774,0),
  (1400361611,188271044130619,0), (1450693259,2138747935916314,1), (1476030600,105878478589328,1), (1504364400,190942805687078,1), (1554696048,1911404162504918,1), (1565770619,659459027594089,0),
  (1605063719,143811354053089,1), (1621121040,1767351407655278,0), (1671452688,1747501866272243,0), (1721784336,1206651957929408,1), (1728629100,2177677166923703,0), (1768189500,1968085680569453,1)
])

set_option maxRecDepth 4096 in
private def orb232 : Orbit := (2900518163668125, 1140079551819653, [
  (7484400,943642342851653,0), (57816048,1584912224807993,1), (57936179,1765400999353714,1), (108267827,1954608990677884,1), (135841860,1635469638185828,0), (175883400,2324841468407903,1),
  (195449760,2142786269382203,0), (215108579,2603328468857839,0), (265440227,2792536460182009,0), (315771875,816751915763779,1), (366103523,2758078899991774,0), (416435171,1385504394193369,0),
  (437769479,1615003761237589,0), (488101127,837372364672384,0), (538432775,795266596032904,0), (588764423,1769754192371524,1), (624804840,155496505322603,0), (634234979,1937283557200714,1),
  (635425560,125358594244328,0), (673596000,863839726708403,0), (681080400,667402517740403,1), (731412048,1308672399696743,1), (781743696,271027548960158,0), (809437860,1359229813074578,1),
  (859769508,1807131817453043,0), (888024060,2197157282578703,1), (938355708,2645059286957168,0), (946634040,410251010702978,0), (996965688,1014688915977818,1), (1000970579,991929489042214,1),
  (1040263679,476281815501214,0), (1062036360,530510337740828,1), (1073262960,235854524288828,0), (1121644260,1037826968937203,0), (1171975908,933249323093168,1), (1222307556,2050275108224333,1),
  (1236729179,798561611464339,0), (1287060827,987769602788509,1), (1309021560,2749636932801203,1), (1347192000,587599901597153,1), (1397523648,2195709171442868,1), (1433194679,1120841407427464,0),
  (1454700060,997925660865578,1), (1505031708,2827026790800293,0), (1555363356,76695024373958,0), (1605695004,1607351557667573,1), (1656026652,2866923230535263,1), (1706358300,1221619952261153,1),
  (1756689948,1780887399328118,0), (1768189500,1140079551819653,1)
])

set_option maxRecDepth 4096 in
private def orb233 : Orbit := (2900518163668125, 561543716725714, [
  (50331648,1824593083531759,1), (100663296,1472945850785404,0), (150994944,131604715657774,0), (155811481,538298917790078,0), (204192781,1340271362438453,0), (212550361,1701020111824478,1),
  (262882009,2045596047231818,1), (281781061,2784494092538603,1), (332112709,2162230640056568,0), (366735600,2516707812235339,0), (368849581,2819689092478703,0), (406028700,2001060138694339,1),
  (437224921,693607086130403,1), (456791281,511551887104703,1), (507122929,2080791047171918,1), (557454577,2292121437323708,1), (565582381,1385434381464578,0), (602494200,2323339934657464,0),
  (644168581,2223361850968703,0), (694500229,1444562497590293,1), (744831877,2208372537964583,1), (795163525,523510158401948,1), (798959700,2645619730620589,0), (849291348,1974990321647884,0),
  (877788781,1064031537327203,0), (886146361,1424780286713228,0), (896767081,1394642375634953,1), (934937521,2133123508099028,0), (985269169,2514531420187868,1), (1035600817,1538030562361283,0),
  (1054545361,2805979412269478,0), (1070779381,2628513594465203,0), (1082005981,2333857781013203,1), (1103336521,613804469987153,0), (1153668169,995212382075993,0), (1191890700,389661158878714,0),
  (1239178381,1109194556353328,1), (1289510029,330395202974918,0), (1339841677,1094205243349208,0), (1349063100,1227588628382839,0), (1399394748,556959219410134,1), (1449726396,1172151374553154,0),
  (1500058044,797649627314899,1), (1550389692,2188019301137119,1), (1571724000,239263920762589,0), (1622055648,1502313287568634,1), (1628973061,2232014442316103,1), (1679304709,1609750989834068,0),
  (1729636357,2530096931104733,0), (1768189500,561543716725714,0)
])

set_option maxRecDepth 4096 in
private def orb234 : Orbit := (3287253918823875, 764658181603123, [
  (1270080,917784253476898,1), (2306761,2857091336330846,1), (4331880,1784609538677773,0), (7999441,379314328299521,0), (11226600,2799624893255998,0), (20412000,826530079190623,1),
  (23308441,3187679759796146,1), (23473800,121190446693123,1), (25764480,3135891781988773,1), (27821761,2582998830018221,1), (31473241,1807936443594896,1), (39048361,78424415676221,0),
  (41844600,2034888239074498,1), (44135280,904791154983523,0), (45155880,622036583008648,0), (47197080,771147856194523,1), (48823441,2484815003202146,0), (49254361,1855385314389221,1),
  (62522161,2793363281815721,0), (64297800,2817567743556373,1), (66339000,108197348199748,0), (68645761,1258321502669846,1), (70256041,3186442321844396,0), (76379641,1651400542698521,1),
  (79872361,2041001007151721,0), (83954761,3209142433603721,1), (91688641,314967554808521,0), (95936400,1341304267118623,0), (97977600,2347960040867248,0), (99853441,2937098574566771,0),
  (100268280,1217862956776273,0), (101304961,455842990959971,1), (107163000,89017059947623,1), (107428561,2636827380919346,0), (108183600,663806988535498,1), (109038841,848922030988646,1),
  (120680280,1422658937790898,0), (122737561,1586242559883596,0), (131906880,170371730619898,1), (142112880,1773472597112023,1), (142718641,3196960544434271,0), (143133480,2205338442272773,0),
  (149007600,930474867137623,0), (152069400,1654376068911373,1), (152318880,3233649380177023,1), (162110041,2885744899569146,0), (169685161,1727929205358971,1), (173336641,381170485227146,1),
  (173502000,1290569311096873,0), (173751480,2869842622362523,1), (174772080,729074965835023,1), (179460241,704141790633896,1), (181501441,1895753015771,1), (183542641,2015207300513021,1),
  (185583841,3170974347447521,0), (194163480,787853268543148,1), (199282561,2336129958644096,0), (207431280,2400234919673398,1), (208467961,3106435083608471,0), (213305400,3269232595945123,1),
  (215346600,131089950307123,1), (216632761,154526849708846,0), (218657880,1147947712502398,1), (220715161,1465592359587971,0), (222325441,1964472344491271,1), (227843280,318245565854023,0),
  (228449041,1858671399616646,0), (235758600,764658181603123,0)
])

set_option maxRecDepth 4096 in
private def orb235 : Orbit := (3287253918823875, 2402415515871986, [
  (5375279,2555644424669143,1), (6123600,1581994153861736,1), (6395879,414876768141643,0), (7416479,989666696729518,1), (7802039,1702279714521193,0), (8890560,1211285242138586,1),
  (16987439,300881234164318,1), (17350200,2364673658343611,0), (18643079,3024633408382393,0), (19391400,2234123954433986,1), (22158360,2292187292992211,1), (26240760,173074800620336,0),
  (27556200,1140228805086986,0), (28214039,2335847945817193,1), (29869679,1772346201211393,0), (34405560,2795205820378586,0), (36378839,788431787153818,0), (39440639,1083560738646193,0),
  (41549760,837578980710086,0), (44906400,2245879614975611,1), (47605439,2823398498806693,0), (49261079,687731836502518,0), (49714560,2888013666759836,0), (57811439,1139245446474943,1),
  (62528879,727948569934393,0), (69038039,3174212158127818,1), (71079239,3180399347886568,1), (81920279,786726872642518,1), (83689200,1766372408672486,1), (84414960,2812529951703086,0),
  (89812800,2089343714079236,1), (91854000,1387097676461111,1), (92126279,2961524072843143,1), (94620960,2731477765863461,1), (100676639,983328264554443,1), (103080600,2169777180942986,1),
  (103352879,1709236865672143,1), (104373479,1569406377124393,0), (105394079,1000803638295268,0), (109204200,1921052152641236,0), (112538279,307838385315268,0), (112923839,877527319679818,1),
  (120135960,3029081593259336,0), (122109239,1619990090729818,0), (125171039,200030041096693,0), (128595600,1609836507776111,0), (133970879,1373272461772018,0), (135444960,3264813523067711,0),
  (136012079,2951624569229143,1), (139527360,2574941864967086,1), (148259279,3274595874635893,1), (156151800,1348118380980986,1), (167378400,2130797885462861,1), (167650679,903664759082893,0),
  (170145360,1188392640031211,1), (178310160,237421574111336,0), (178877279,2938631470735768,0), (180351360,3108277622171336,0), (184728600,2235980111361611,1), (188448239,1249377424180693,1),
  (199674839,3284344135833568,1), (200695439,2715741397004443,1), (203825160,249177234652961,1), (206161200,1365442512305486,0), (209880839,2171887417210318,0), (212284800,1974261984566486,0),
  (212557079,2469023768046643,1), (213010560,2448723193888586,0), (214326000,1129091863521236,0), (215051760,1031856739134836,0), (221107439,919600210039318,1), (223216560,80885673214961,1),
  (227593800,2067069830947736,0), (235758600,2402415515871986,0)
])

set_option maxRecDepth 4096 in
private def orb236 : Orbit := (3287253918823875, 1507996150021976, [
  (1581120,1296162486180176,1), (3078000,523918708424726,1), (5323439,2683603758466438,0), (6123600,401726621157476,1), (7507080,216372165295901,1), (9548280,2086759629366026,1),
  (9882119,2878458987935338,1), (12807720,2078841990662051,1), (13705319,2669989976809963,0), (15937560,1802439600172826,1), (17570639,2006106479883313,1), (20088119,2051850436166338,0),
  (20972520,2271263592159176,1), (21108719,1626171780764338,0), (21432600,2638395718945601,1), (21721079,227371920106138,1), (22129319,2629733959633588,1), (22890719,696895162744588,1),
  (23473800,2936618265317351,1), (26756039,2319797000651938,1), (27096120,2880083064420176,0), (28797239,753819272712313,1), (32335319,373884573593338,1), (33355919,1377446752462588,0),
  (33968279,1693735892929888,0), (35137919,448170134442838,1), (35328960,1919996205589076,0), (39923399,2962259071702738,0), (40363920,2817592447856801,0), (42865200,1482009953035226,1),
  (43561919,2408851285246213,0), (44906400,1351460249125601,1), (47984400,367382807528351,0), (48988800,89892257316476,0), (50637960,2012804051970326,0), (52066800,2535992817970226,1),
  (54108000,1833746780352101,1), (54788519,1156564078075213,1), (55549919,652966115457463,0), (59314799,1163024289858238,0), (61456439,2996675560259188,0), (61796520,803662181383676,0),
  (65606879,1932561417617638,1), (65681280,2712903232951526,1), (65878920,2114727691262801,1), (67722480,2010657195333401,1), (69417000,2498250960441851,0), (69621239,1020487151314438,0),
  (71662439,597902090791813,0), (72070560,2428583203758326,0), (72683039,1744388353088188,0), (74792279,531162937260763,1), (75200519,1933056392798338,0), (76982519,1003779774778588,1),
  (77105520,2897407195744676,1), (81868439,2486851124138188,1), (82788599,2949265973209363,0), (82889039,2632868802444688,1), (84385919,2246746913566963,0), (85270320,2661056546960426,0),
  (87113880,2128213800749651,0), (87188519,2463956557843588,0), (92890800,210846906631976,1), (93095039,1234563916967188,0), (96633119,2140945968692338,0), (96973200,2379456917073851,1),
  (97653719,2715735897280213,0), (98538120,311780595563051,0), (102179999,2722196109063238,0), (102620520,1765770188869301,0), (106158600,1291748957485601,0), (106702920,647126280487301,1),
  (108472079,61555234571638,1), (108744120,3232134161693051,1), (108880319,1463448690109213,1), (114427199,1901774747052988,1), (114527639,2585846160278188,0), (114670080,580178923110401,1),
  (114935760,2974293340480076,1), (116364600,2211165355635851,0), (117045119,1631121532571338,1), (118405800,1794767484871976,1), (119970720,727559747351051,1), (128135520,62436848285426,1),
  (128595600,1287113475634601,1), (129904679,1126989311028388,0), (130053719,2736811626204463,0), (130176720,2504520646064051,0), (130312919,1671338266003213,1), (131074319,2882829304510963,1),
  (132678000,1168938151242476,0), (133919039,71990961298063,1), (134719200,1038388447332851,0), (134839199,1677798477786238,1), (135756000,1899949710770726,1), (135960239,221102234483938,1),
  (137797200,54311005735601,0), (138143880,1294180621270151,0), (139498319,2413801037053213,0), (142491960,1712106629695076,1), (144533160,3153721843483826,0), (146166239,680810433559063,0),
  (147086399,1000301199203113,0), (151411680,231221420716901,0), (151486319,800839950691588,0), (152506919,232237211862463,1), (153650520,3075598260796676,0), (155147400,2303354483041226,0),
  (157292399,2460477982268113,1), (157392839,2715777145211938,1), (157535280,1697585393540651,0), (160522679,2934886158535138,0), (162563879,2941073348293888,1), (162712919,2835806662344463,0),
  (162835920,1273269884072801,0), (163733519,2267203923515338,0), (165337200,1509852306949601,1), (165965760,1997336077573451,0), (168518999,1208190775097113,1), (168619439,1463489938040938,0),
  (168959520,452848522062551,1), (169640039,3038748450618688,1), (171000720,322298818152926,0), (174885480,2231539869720776,0), (175543200,3143889122235476,1), (176784239,916542363367438,1),
  (176926680,1815141998956901,0), (177584400,1012402250346101,1), (178724999,2096671224453613,0), (179625600,881852546436476,0), (180662400,1743413809874351,1), (181955279,3142775734429138,0),
  (183384119,1260508866022213,1), (185166119,331232248002463,0), (185357160,1543196349281201,1), (189031439,667817335065688,0), (190392120,11083173287801,1), (191072639,2246169442522813,0),
  (191548919,3286194793036963,0), (192433320,1452698387076551,1), (193930200,680454609321101,0), (196392719,2366198959655338,1), (198012600,2849064619762976,1), (199017000,570636901571351,0),
  (199136999,14681870634238,0), (199237439,1699221867849313,1), (202441680,1541049492644276,1), (203536919,1387385539821088,1), (209342999,2189479070834863,1), (213321600,1655555715300101,1),
  (213865920,296312621166176,0), (215362800,2811322762234601,1), (216043319,930731651880838,0), (216367200,1676287711459976,1), (219649439,2475714182572438,1), (219989520,2191448844271301,0),
  (221690639,2481901372331188,0), (223874280,813435977015276,0), (224139960,2492929977249326,1), (226861679,1420880824569013,0), (227133720,948442421738426,0), (228031319,461163232936213,1),
  (231796199,2972158575316738,1), (232917239,1229614165160188,0), (234754200,2357183033942351,0), (235758600,1507996150021976,1)
])

set_option maxRecDepth 4096 in
private def orb237 : Orbit := (3792985290950625, 2214543936730843, [
  (4762919,1861107882520784,0), (6463800,40206809614843,0), (6570720,725639102404318,1), (42048720,2099614507273693,1), (43069320,3275228155203568,1), (66203039,3489509595749459,0),
  (72666720,3725893538477443,1), (73687320,1933083915228568,0), (75728520,1810625151772693,1), (91854000,2146008911710843,1), (115191839,1360354818461459,1), (130902480,2816800304016493,0),
  (143830080,2755848552598243,0), (145197479,3321513115669184,0), (165541320,1039986870436693,1), (166630079,1895270688742559,1), (179489639,1534262444449709,1), (216474120,143916348368818,0),
  (222756480,1264053643407118,0), (235684080,3182050739441368,0), (237663839,1644489609690209,0), (260253000,701062134205843,1), (266716800,340761450587968,0), (277710120,2571912391004443,1),
  (283386719,635758747684034,1), (283992480,1548188434635868,1), (302301720,915957512657443,1), (308085239,2046990100380584,0), (326251919,2730646012462034,0), (333940320,3388025383882318,1),
  (352107000,302702301277093,1), (363537720,2849216343429943,0), (387692039,3039748494055709,0), (395176320,1858123731612943,0), (397217520,2560226987928943,0), (404083080,1737103961936368,1),
  (421773480,1940123108968993,1), (434701080,2373908569413868,1), (436680839,1900068140493959,0), (450424800,3007202267772343,0), (466686479,3696314033747309,1), (488119079,291122759368184,0),
  (500978639,1249413746710334,0), (519689520,2468846954568943,1), (544245480,1848743075608993,1), (557173080,468492092555743,1), (559152839,699991296133334,0), (562554720,3360373405037443,1),
  (568581120,211023560367568,0), (581742000,2605050798042718,1), (604875719,2824596109260284,1), (629574239,442842171006209,1), (647740919,3270359334494534,0), (673596000,227742117661468,1),
  (680166720,2531822574285568,0), (686047320,2300745768200443,1), (709181039,3414549412133834,1), (756190080,1804211173935118,0), (758169839,1450307038800209,0), (788175479,2751815720190434,1),
  (804498480,829998484947118,1), (809608079,995748485355059,1), (817426080,769046733528868,0), (822467639,2118951876651584,1), (828834120,1171227817158193,0), (835116480,1466803092424618,0),
  (841178520,85113115592068,0), (865734480,3257994527582743,1), (878662080,3361955180118868,1), (879076800,3182109362875468,0), (880641839,3383565869572709,0), (884043720,2460851201649943,0),
  (915682320,2294320609604818,1), (926364719,3529221835247159,1), (940312800,2146944922469218,0), (945279720,930949549380568,0), (951063239,1147467896993084,1), (964467000,670364154248968,1),
  (969229919,2820598232800784,1), (1007536320,1401223564812943,1), (1016443080,2764415430725743,0), (1030670039,2470051098576959,0), (1062784800,3209951716789843,0), (1062891720,102398718628693,1),
  (1064751480,1625290337783368,1), (1079658839,1825107956878334,1), (1093509720,1893590153786818,1), (1109664479,1642405002679184,0), (1130008320,1474755935407318,1), (1138915080,2178298185502618,0),
  (1143956639,2658665198684084,0), (1194288287,3636627658943729,1), (1202130839,1779417940198334,1), (1231183800,1765004939284843,0), (1247853719,3574197945416534,0), (1248459480,3302256731241493,1),
  (1267789320,217566570196693,1), (1272552239,1192444007162459,0), (1290718919,3195399150878909,1), (1298407320,29809157902318,0), (1323144720,2381902207054318,0), (1329025320,2150825400969193,1),
  (1337932080,545593995703243,1), (1377810000,32131733750218,1), (1392302520,2477413832696443,1), (1401147839,880609643321459,0), (1416858480,1857309953736493,1), (1431153479,38257073304809,1),
  (1451497320,2059445367609193,0), (1452586079,2899737149191934,0), (1465445639,2208904096990334,1), (1478094480,2636181956828368,0), (1484156520,100105152315193,1), (1523619839,2484043666185209,0),
  (1527021720,1321456410692443,1), (1546209000,2380170247195843,0), (1557639720,474049382580568,1), (1558660320,1649663030510443,0), (1569342719,1640225208133409,0), (1594284120,600102608658193,0),
  (1612207919,2250900837322034,0), (1613908800,160143103399843,1), (1644633720,492905579940568,1), (1668681000,1464228194063968,0), (1673648039,3549477742641959,0), (1680111720,547581753174943,0),
  (1683173520,446349809968318,0), (1705762800,586345290242968,1), (1705869720,1271777583032443,0), (1722636839,3564184216760834,0), (1736380800,1223149897720468,0), (1738347480,3431473809664618,1),
  (1752642479,742882799291684,0), (1760535000,76393937408968,1), (1772986320,3468696819582943,1), (1774075079,2614888451452559,1), (1775027520,542727188902693,0), (1786934639,2583705015068459,0),
  (1793301120,946347266311318,0), (1799583480,3715608600893368,0), (1812511080,191496366433243,1), (1817892720,3083377678914943,1), (1823919120,758589854016943,1), (1845108839,2529019776354584,0),
  (1885155120,1042724645245693,0), (1915530239,2766607863090584,0), (1915773120,30405213179443,1), (1933696919,1141490119810784,1), (1941385320,2023750042077943,0), (1972003320,1835992629783568,0),
  (1980910080,2539534879878868,1), (1995137039,461118177678209,0), (1996740720,395100387984943,1), (2001600720,1132271185376818,0), (2002621320,164023581899818,0), (2027358720,2351204227097443,0),
  (2035280520,843281829875818,1), (2044125839,1960036287386459,1), (2074131479,787858909461059,0), (2082024000,1650557793337093,1), (2095564079,3484426581393809,1), (2114790120,1036299486650068,1),
  (2149830720,3744035829326818,0), (2164618080,588428386340743,1), (2165032800,2057706608641093,0), (2166597839,595047039071459,0), (2200617720,3127639882573693,0), (2212320719,2224914640335284,1),
  (2226268800,3001491015687343,0), (2231235720,2280232854461818,0), (2237019239,3636145993031834,1), (2255185919,3330327481387034,1), (2262874320,2113702262416693,1), (2287611720,2651758868070568,0),
  (2302399080,2629487100217618,0), (2311659000,489745807060843,0), (2316626039,506094287847584,0), (2324110320,2068012245736693,1), (2342277000,3270411665945218,0), (2354728320,1220605217624818,1),
  (2365614839,2664662013373334,0), (2379358800,2392528762124218,0), (2403513000,2235247225538968,1), (2415964320,3483688856306068,0), (2417053079,231154612475684,1), (2424871080,3362669086629493,0),
  (2429912639,529795984000334,0), (2436279120,961339303034443,1), (2460870720,3098369715638068,0), (2466897120,2752530738192568,1), (2488086839,310198341332084,1), (2510676000,1825464888440218,0),
  (2533809719,2764627962367784,0), (2534415480,3167328400733368,1), (2552724720,3029834690618068,0), (2558508239,382874024113709,0), (2576674919,241967916423284,0), (2602530000,437630631785218,0),
  (2608993800,3375578027254843,0), (2638115039,2365106841515084,0), (2639718720,80267616799318,0), (2672196480,3064525863203368,0), (2687103839,2709638123542709,1), (2700954720,364402408028068,1),
  (2717109479,2362022765389184,1), (2738542079,3574378801732559,1), (2751401639,2718633345576584,1), (2782359720,2528672320159318,0), (2809575839,1179736471273334,1), (2855298719,2314866860674034,0),
  (2862783000,408360464849593,1), (2869246800,2027008628684218,0), (2879997239,3726098213370584,1), (2880240120,1949385913739443,0), (2899864800,1014689196617968,0), (2904831720,293431035392443,0),
  (2930589720,357977249432443,1), (2936470320,126900443347318,0), (2986801968,2698260740894233,1), (3022443720,3257865495591193,1), (3038598479,3231560895330434,0), (3054921480,3438612874770868,0),
  (3060031079,156194428860059,0), (3072890639,3423259071563459,0), (3123222287,3456723218266229,0), (3131064839,1719449793305834,1), (3134466720,1111567896568693,0), (3176787719,2689667778752159,1),
  (3190735800,1127486425296718,0), (3219652919,2145956580260159,0), (3257959320,51940259731693,1), (3276126000,2243814103666468,1), (3281093039,2949796273716959,0), (3315174480,2090043476200243,1),
  (3321236520,1697827923093943,0), (3330081839,490816688520209,1), (3343825800,3322035038957968,0), (3343932720,214482040796818,1), (3380431320,1939509073824193,1), (3394379639,3468235181732834,0),
  (3444711287,2107439913184979,0), (3495042935,3657131824588349,0), (3498276719,1745169465195284,0), (3536379000,2214543936730843,1)
])

set_option maxRecDepth 4096 in
private def orb238 : Orbit := (5478756531373125, 3886007373650912, [
  (11226600,2477184265583537,1), (16144920,2225236006045562,0), (66476568,3020060567026922,1), (69760321,529644386751499,1), (94458841,4192584467726674,0), (100624561,4593117598274224,0),
  (119429640,2413079087121212,1), (151019521,3876531029726374,1), (201351169,3524011637778469,1), (231695640,4761117600566837,0), (238159321,2095003395715249,1), (270769921,3041672891612374,1),
  (281413440,4000800367641587,1), (287828640,3195758591603087,1), (292640040,2591977259574212,1), (294292321,4443041909160874,1), (343961640,1630399582639337,1), (350425321,1312323891233374,0),
  (351351961,105755105911474,1), (392931000,3886007373650912,0)
])

set_option maxRecDepth 4096 in
private def orb239 : Orbit := (5478756531373125, 2586183766696549, [
  (1496880,1479996733695499,1), (11158679,2057563163583437,1), (14968800,2481826499432299,0), (65300448,688310612671519,1), (67291679,492204154619687,0), (71101800,4829865012877924,1),
  (71529480,2165773061431999,0), (73599959,4814085837463412,0), (79013880,2113594427799874,1), (113762880,697317229213624,0), (123424679,4405601677029062,1), (127234800,1699146994950424,1),
  (130481399,232801804562837,1), (136896599,4906516559897462,0), (145877879,1587955460894312,0), (158669280,384245427420874,0), (159349799,2088870343762712,0), (159595920,4656433173472099,0),
  (169895880,3045355742659249,1), (181802999,4749980659001087,0), (189533520,4447718638943599,0), (192349080,2888819841762874,1), (193029599,3341157550933712,0), (202010879,22596451930562,1),
  (214802280,2732283940866499,1), (237935999,3184621650037337,0), (239928480,3731132070395749,0), (253973999,1172017209941087,0), (258143879,3935993974339937,1), (280665000,3368863271178424,0),
  (330996648,1575347384417644,0), (336798000,238145253250924,1), (350201999,53903632109837,0), (355013399,4928878831454087,1), (361428599,4123837055415587,1), (365491559,1057224215950412,0),
  (383201280,4297642949830249,1), (392931000,2586183766696549,1)
])

set_option maxRecDepth 4096 in
private def orb240 : Orbit := (5478756531373125, 3152946062095849, [
  (29937600,2944231527567349,1), (64936080,4996094177729674,1), (79360679,1850044819074962,1), (79904880,4891736910465424,0), (87816960,2175466325387374,0), (88886160,3733371243832249,0),
  (101813879,4511155134313337,1), (121069080,1865376159802174,0), (122565960,759189126801124,0), (139556639,2696829502019162,0), (177202080,4213414673247799,1), (195689639,1131470493055412,0),
  (200607959,879522233517437,0), (224532000,1587587053132099,1), (234287759,2131809440688437,0), (236533079,4041547431624212,1), (240596039,974934592159037,0), (252571079,2028942991527962,1),
  (257285160,5298730252795999,1), (270212879,5293834638795212,1), (279738360,5142194351899624,1), (290420759,566450431724687,1), (307955639,3479509006501037,0), (336798000,804907548650224,1),
  (346553759,4479847954134062,1), (392931000,3152946062095849,0)
])

set_option maxRecDepth 4096 in
private def orb241 : Orbit := (5478756531373125, 1751738107899799, [
  (8981280,593372441266624,1), (40279799,5432427689391212,1), (44342759,2365814849926037,1), (49261079,2113866590388062,0), (62298720,4500309751892974,0), (87567480,2784875053815874,0),
  (88494120,1578306268493974,0), (89249159,2209278949029662,1), (89997599,4672110456465962,1), (100475759,800455840962287,1), (112266000,969058603417924,1), (112693680,3783723183345124,0),
  (118865999,1049422464292712,0), (141319199,3710532779531087,1), (143700480,5132913567261499,1), (146130599,3106751447502212,0), (196462247,5162525281316822,1), (199833480,2002195549333999,0),
  (200760120,795626764012099,1), (211060080,4663305864572374,0), (212741759,3148494354407912,0), (224959680,3001043678863249,0), (232444080,2948865045231124,0), (233513280,4506769963675999,1),
  (251339879,4148833302040937,0), (256893120,3143665277457724,0), (258396599,5454789960947837,0), (269623199,4045966852880462,0), (281092680,5349082192308874,1), (287264999,1832101968774587,1),
  (309718199,4493212284012962,1), (320944799,3084389175945587,1), (321829200,4986813393091549,0), (329926079,5244584608315562,1), (342963720,5282989256374849,1), (369914159,5339996966957162,1),
  (377077799,1519030166981837,0), (379459080,749908342162999,0), (392931000,1751738107899799,1)
])

set_option maxRecDepth 4096 in
private def orb242 : Orbit := (5478756531373125, 3419091466896124, [
  (10935119,3308365445212337,1), (24449040,3613891699122724,1), (31142999,4059737769514937,1), (54386640,3405177164594224,0), (71131079,4155150128156537,1), (100747919,2995293643419587,0),
  (104353920,5352682547492299,0), (113335200,4194316880859124,1), (160486920,2221964529564799,0), (166652640,2622497660112349,1), (195372119,2078440509597962,0), (199541999,4842417273996812,1),
  (203148000,3568173277273624,0), (217047600,1905911091564499,0), (240278519,1921904608701587,1), (251505119,513081500634212,1), (259281000,437455259346124,1), (302826719,5030260355072462,1),
  (304187400,124383457553374,0), (328885920,3787323538528549,0), (336798000,1071052953450499,0), (347733119,4873724454176087,1), (351796079,1807111614710912,1), (363022679,398288506643537,1),
  (367940999,146340247105562,0), (392931000,3419091466896124,0)
])

set_option maxRecDepth 4096 in
private def orb243 : Orbit := (5478756531373125, 900929910082712, [
  (15649081,1749139488201124,1), (22453200,3562040225321087,0), (27264600,2958258893292212,0), (33679800,2153217117253712,0), (60555481,1436067686408374,0), (71782081,4097178001646749,0),
  (78586200,1996681216357337,1), (128917848,3176967699308822,0), (134719200,431322207393587,0), (145945800,4501255630699337,1), (172821481,653388181926499,0), (182551201,4420685530165924,0),
  (197947681,1652236311455749,1), (202078800,2935896621735587,0), (228954481,3001426695372124,1), (240181081,183780479237374,0), (244739880,869622729903437,0), (262274760,3782681304679787,0),
  (286014121,4142896423495849,1), (296314081,2531818992682999,0), (303118200,1214001711875462,0), (314344800,5283935135181212,0), (341220481,2218747190890249,1), (352447081,4879857506128624,0),
  (359251200,5127399234284837,1), (373831081,3165416686787374,1), (374900281,4723321605232249,0), (375289200,3114794794188587,0), (392931000,900929910082712,0)
])

set_option maxRecDepth 4096 in
private def orb244 : Orbit := (5478756531373125, 5408243511525874, [
  (13948319,2741000144334962,0), (18759719,2137218812306087,1), (24698520,3592427061127924,0), (32610600,876156476049874,0), (56133000,2277525493598374,1), (70081319,1175641135371212,0),
  (74892719,571859803342337,1), (123492600,1807917790909249,1), (136964520,2809747556646049,0), (175183679,1865889917419037,0), (178128720,5262143337355924,1), (187158719,2919898316787962,0),
  (199263240,79562669266099,0), (204800519,706033432682087,1), (227253719,3367143747920462,0), (235758600,1025238286427374,0), (247461599,4118516072223062,1), (257142600,4789553998459249,1),
  (258211800,868702385530999,0), (308543448,1119433995061219,0), (337274399,3805444270430312,1), (339519719,236425729992962,1), (359727599,987798054295562,0), (369408600,4006874493977374,0),
  (392931000,5408243511525874,0)
])

set_option maxRecDepth 4096 in
private def orb245 : Orbit := (5478756531373125, 4312793830647812, [
  (2245320,743775290210462,1), (51480241,5327743262296474,1), (56133000,2747434821684062,0), (60283321,4822852864484674,1), (61780201,3716665831483624,0), (63189720,4053391480590962,1),
  (75252121,4718495597220424,0), (106686601,3403594029690874,1), (116416321,1692134846557174,1), (118574280,25200964190912,1), (131812801,4402442159220124,1), (134719200,3843186127958687,0),
  (175455720,922673462663462,0), (181870920,117631686624962,1), (185933880,2529775378532912,0), (187518121,3935816092738549,0), (190852200,2277827118994937,1), (204324120,2778742001863337,0),
  (228682321,909455342075299,1), (243651121,805098074811049,1), (244078801,3619762654738249,0), (249816841,1205631205358599,1), (252632401,5125488939550999,1), (275085601,4968953038654624,1),
  (280665000,1964755317202187,1), (303118200,4625865632440562,1), (350269920,900311191106837,0), (392931000,4312793830647812,0)
])

set_option maxRecDepth 4096 in
private def orb246 : Orbit := (5478756531373125, 5083098955612187, [
  (4872841,3804250904033599,0), (13471920,105257307107462,1), (22453200,2265452739477437,0), (30141601,2088816205956499,1), (55267801,3087664335485749,1), (58378320,5427477937584212,1),
  (62441280,2360865098119037,1), (69604920,4018654829516837,0), (119322720,3258337596591587,0), (130549320,1849514488524212,1), (173271841,5369609912997349,0), (175018201,2252806197371749,1),
  (185933880,3300080503497287,0), (223239121,1838358764522299,0), (230840280,3143544602600912,1), (254673601,523457196992749,0), (265900201,3184567512231124,1), (286973280,1578185593637162,1),
  (294136920,3235975325034962,1), (310806601,2871495710438374,0), (311733241,1664926925116474,0), (341670841,1456212390587974,0), (376669321,3508075040750299,1), (392931000,5083098955612187,1)
])

set_option maxRecDepth 4096 in
private def orb247 : Orbit := (5478756531373125, 1599840757792787, [
  (4347961,962680887498349,0), (14647921,4830359988058624,1), (34285561,753966352969849,0), (49824720,1191356597358437,1), (56133000,34481748829037,0), (90418561,3102004866415474,1),
  (105957720,5104754119767812,0), (112266000,3947879271238412,0), (116613961,180001383016474,1), (123492600,2539056163171037,1), (125417041,5153867516577799,1), (164336040,5449133101739837,1),
  (181550041,2023149498650299,1), (196946521,4733456811313249,0), (225280440,3279992760747212,0), (228879961,4876078409907724,0), (235758600,4887094676616662,0), (260563921,1550560159753624,0),
  (292640040,305810643716087,1), (342971688,2469860298308822,0), (348024600,1756376658689162,1), (371083561,3884684370897349,1), (392931000,1599840757792787,0)
])

set_option maxRecDepth 4096 in
private def orb248 : Orbit := (5478756531373125, 383150515700462, [
  (7681921,1565931888976474,1), (31453801,956684223900424,0), (37619521,1357217354447974,0), (37849680,4399414487270312,1), (55384560,1833716530673537,1), (60302880,1581768271135562,1),
  (62888281,5120539187743999,0), (93752521,3705255867893599,0), (93982680,2834055478306562,1), (95498881,588452152267999,0), (96228000,4743793469242337,1), (100290960,1677180629777162,0),
  (112266000,2731189029146087,1), (143719801,174004719418549,0), (151631881,2936490665713624,1), (156423960,111821620813412,1), (157172400,2574653128249712,1), (168399000,1165830020182337,0),
  (172568880,3929806784581187,1), (186380881,1520213467127374,0), (219720600,204252343247462,0), (241017001,4974439013574049,0), (262151521,5270614876857349,0), (263897881,2153811161231749,0),
  (287420281,3555180178780249,0), (297150001,1843720995646549,0), (320030881,4501849674677374,0), (321100081,580998061749124,0), (324822960,894501125295287,0), (336798000,1948509524664212,1),
  (354439800,5213401171931462,0), (368679481,1423310290381999,1), (388119600,986931847729337,1), (392931000,383150515700462,1)
])

set_option maxRecDepth 4096 in
private def orb249 : Orbit := (9861761756471625, 4171256572227893, [
  (884639,2040073789663984,1), (2449440,8948262041163593,1), (7824719,9807966787979434,1), (10031159,4306270514005534,1), (25719120,7593638715382868,0), (32455080,1864424742575543,1),
  (41397599,9618632888800009,1), (41504519,415812734196934,0), (46772759,3259398006825034,1), (51438240,9300931857412343,0), (54159959,5324357857403659,0), (57221759,8524372400629159,0),
  (64297800,3937380799347143,0), (66747240,6999297267157343,0), (72122519,7547167650132184,0), (78246119,655256977860559,0), (90016920,3500812689969743,0), (93963359,8763816644292784,1),
  (98862239,5394149357882359,1), (104946959,2745242537872909,0), (115736040,1777927829748218,1), (118457759,490925217868159,0), (128595600,2417188275622268,0), (129480239,3950059268190109,0),
  (131045040,4192787992588343,1), (133358519,9804254474124184,1), (135603839,3918504600420484,0), (138626759,3214850240562034,1), (141688559,6414864783787534,1), (142543919,1824635842264309,1),
  (149075759,8051052384084784,0), (152137559,960532920557284,0), (161050680,5684395699627793,1), (163976519,2357352880492684,0), (167038319,412100420341684,0), (169993199,2524401111417259,1),
  (170100119,3183342713285809,0), (176116799,1635301943084884,0), (180033840,7118091310525343,1), (195342840,5674001220833093,0), (202924559,8243179357498159,1), (205986359,4154065645940284,1),
  (206734799,8766656859020134,0), (206841719,9425598460888684,0), (213373559,1073758493142409,1), (218612520,8607100397866118,0), (225348480,2877886425058793,0), (234290999,692374223851384,1),
  (239666159,4623673348629409,1), (250115159,9459875492152159,0), (257191200,9667337234925518,0), (259640640,5440125447952343,0), (265015919,3766175988560059,0), (267970799,1161981926540509,0),
  (282910320,226551869639243,1), (295633919,2322085898867809,1), (308629440,3648934012794218,1), (311351159,568883808828409,0), (321489000,5145738959231018,0), (323938440,3919932924227468,1),
  (329313719,2791693601556934,0), (335330399,2101197331918759,0), (335437319,2760138933787309,0), (345030959,1038491511517534,0), (347208120,9854437853230118,1), (353944080,4125223880422793,1),
  (356869919,720222470327434,1), (359931719,918831261583309,0), (365948399,4516057494758884,0), (368261759,7819975577999659,1), (372927240,9417869743852718,0), (378710759,1508099214206659,1),
  (385786800,5340635436631643,0), (386671439,7341257974960984,0), (388236240,8831324154723218,1), (393611519,1388438964272434,1), (396673319,3730909006935184,1), (405003359,1199063817161284,1),
  (411505920,8334245329505243,0), (412390559,1977706916895784,0), (418241880,2605031356697918,0), (424229519,1659437875705684,1), (433307999,5455272900137134,1), (437225040,7468904969846468,1),
  (446070359,2447314619584909,0), (450084600,1676581661499893,1), (457909319,2129045578394809,1), (460864199,1668712767782134,0), (464032919,4670124412313434,0), (482539680,7516422587193668,1),
  (484649039,404799536426359,0), (491482199,1939711679215384,0), (491589119,2598653281083934,0), (493795559,7387491013863034,0), (496857359,9729961056525784,1), (497605799,4480790513134009,1),
  (501522840,4662395695277468,1), (514382400,7445517392558393,1), (516831840,6648483607836218,0), (524413559,7658489925296284,0), (528330719,3266869775028934,1), (540101520,5722632532336868,1),
  (544047959,1513667684989534,0), (546837480,9855180316001168,0), (565820640,6143608923522218,1), (578680200,5496552618552143,1), (581129640,6843380085236843,0), (585688439,1813622644493734,0),
  (586504919,6182892308327809,1), (589459799,2292381495464134,0), (604399320,1201034256642368,0), (611135280,5333582040306668,0), (620184719,6652500011016934,0), (630118440,5909733150641468,0),
  (635901959,4899297920977534,1), (642978000,2690043343983143,0), (645427440,3179326310105093,0), (649986239,2983001508897484,0), (653009159,1850574898757659,1), (656070959,8480767444234159,0),
  (663458159,7115549292561784,1), (672643559,2137336412671534,1), (675433080,5528478517707293,0), (677542439,4341708379918984,0), (680604239,252594668361109,1), (686688959,2320182601446784,1),
  (694416240,4389540626916593,1), (697137959,7585156995250909,1), (703261559,5838513326355784,0), (707275800,4171256572227893,0)
])

set_option maxRecDepth 4096 in
private def orb250 : Orbit := (9861761756471625, 1946318386222358, [
  (10478279,1564204650939004,0), (13540079,4335446943883129,1), (41096279,3979064813779129,0), (60011280,5358306050582633,1), (64297800,9001570868124983,1), (74776079,4448672516468254,0),
  (124309080,1265480025169508,0), (128595600,621022339898108,0), (162003359,2941555587100204,0), (188606880,9178277007634883,1), (200309879,1872326700924754,0), (204868559,1434356161868704,1),
  (227866079,4517350322790379,0), (257191200,8728715799764108,1), (259980959,5866858905037204,1), (270731279,3010150897558879,1), (293660759,6336466607726329,1), (299784359,1588417186861579,0),
  (317202480,7852980961310633,0), (324278759,7036237769440954,1), (327340559,6806074310415454,1), (333464159,2058024889550704,0), (381500280,7619105188429883,0), (385786800,6117103002595733,1),
  (390141479,8612032505131129,1), (396265079,6865388836236004,0), (397761959,6228809505924079,0), (422256359,5245046334282829,0), (423821279,9081640207820254,0), (445798080,6098912664705008,1),
  (450084600,1595504726901233,0), (455936159,5714654036971954,1), (457501079,9551247910509379,0), (485057279,1048193025059254,0), (488119079,6820841069973004,1), (492677759,9384276282886579,0),
  (510095880,1148542138729133,1), (514382400,1790401204301858,1), (526357559,9853883985575704,1), (527922479,398538100390504,1), (547790159,524839267332454,1), (549355079,9077927893965004,1),
  (555478679,7760056475351254,0), (574393680,3487299867536633,1), (578680200,7988109185641733,1), (586096679,2457016133126629,1), (613652879,2100634003022629,1), (615149759,1464054672710704,0),
  (618211559,9380563969031329,1), (619776479,2926623835815754,1), (638691480,8827463348313758,0), (642978000,3895283160228608,0), (648829559,1933662375399829,0), (679447559,489572285707579,0),
  (707275800,1946318386222358,0)
])

set_option maxRecDepth 4096 in
private def orb251 : Orbit := (9861761756471625, 7236966311550049, [
  (3129840,7192253553560149,1), (9253440,300342881288524,1), (25780561,2298220990941023,1), (34353601,2724394621523723,1), (39871440,1000114043003149,1), (73483200,6858310298314549,1),
  (90078361,7209612221436773,0), (98651401,775429847517473,1), (101107440,2828428616713774,0), (104169240,8601076661627524,0), (131657400,1198887825985924,0), (134719200,9115397122306549,1),
  (154376161,9548369950244273,1), (162949201,7830682329420098,0), (168399000,9585004824995674,1), (192893400,7743697152791674,1), (196023240,3411261891988024,0), (199085040,1466009431837024,0),
  (205208640,148138013223274,0), (218673961,5026771674549773,1), (227247001,9311895557664848,1), (257191200,8484303766914049,1), (266444640,2405224837215274,0), (269506440,5176467130159399,0),
  (282971761,5221668151950398,0), (324618840,1033524867700399,1), (330674400,2102836249739299,1), (347269561,1557614376818648,0), (355168800,8836973583162799,1), (355842601,7557827261059223,0),
  (358298640,1503132570389524,0), (408630288,6014311760684119,1), (411567361,7326550107877148,1), (420140401,2607456735083348,1), (456208200,384034934758549,1), (459338040,2911955678456899,1),
  (475865161,5377585333870898,0), (484438201,4946214463890848,1), (486894240,2126801298071524,0), (517512240,5827978211755774,0), (520574040,2596409000760649,1), (523567800,1323250340136799,0),
  (540162961,2571076059301898,0), (548736001,424616188196348,0), (551124000,6540907463690674,0), (554253840,3066016703449774,1), (581742000,7240678625405299,0), (584803800,7010515166379799,0),
  (590995440,4591777697957524,0), (613033801,619512665596973,1), (642978000,9068993199115924,1), (652163400,7949730571758049,1), (668758561,3818413514665898,0), (677331601,6817220646936848,0),
  (707275800,7236966311550049,0)
])

set_option maxRecDepth 4096 in
private def orb252 : Orbit := (16436269594119375, 4820469885518477, [
  (4341600,12517962485315477,0), (4883760,5749914114181427,1), (11826119,15603796445017876,1), (14547600,9099540143606102,0), (15908519,5058350220204376,0), (16089959,13371554625234901,1),
  (18289800,8108146104595727,0), (20240280,15214037297346077,0), (20331000,12569728639630352,1), (20412000,8702931459134102,1), (22848480,4756586660212577,1), (26182559,6198608044810276,1),
  (32076119,3665417386787251,0), (34684319,3200828182458001,1), (43804919,10653219679383376,1), (50810760,11448315881990177,1), (52488119,7393199216434126,0), (55371600,1857434530989227,0),
  (59113800,866040491978852,1), (69319919,14776981653590251,0), (71270280,3838888925884202,1), (78165119,10746852484399126,1), (81567000,11353945852035977,1), (87998400,11759953172379602,1),
  (91092600,7401156554829227,0), (91634760,10637794023593927,0), (92521559,3485525335598401,1), (107943959,13352993055958651,0), (113595599,6881734029251176,1), (117369000,11601629861108477,0),
  (127575000,6039346267992227,0), (130555919,3807094211326501,1), (133345559,8797227743485276,0), (137675160,4634020067914427,1), (138448559,7763967053774026,0), (144504119,9463010609458501,0),
  (147815280,711264502836077,1), (147906000,1640057930798477,1), (150967919,13966459795194001,0), (154337400,1331444834006477,1), (157973760,5211628605170177,1), (158112000,13943284766072852,1),
  (160629480,14705587792282577,1), (162534600,7769294345474852,0), (164543400,10776190000738352,0), (164916119,8903069936291626,1), (166276800,6777900306464477,1), (168399000,9516546912409727,1),
  (171379919,3401833282128376,0), (174831599,14491977432513676,0), (179934599,4168651320039301,0), (183602160,5330078915773802,0), (184955400,1795484065912727,1), (187774319,4360926262223626,0),
  (195161400,4094025061288352,1), (195243599,6785832587990551,0), (200475119,6013455900232876,0), (210003959,1263224267361151,1), (214326000,5924883257455352,1), (217306919,1963311663219001,0),
  (218667600,9334653354438602,1), (228598319,13960351172924251,0), (228873600,2343128927051102,0), (234566280,2740662743706077,1), (234657000,14388762428702852,1), (239079600,15360976179461102,1),
  (241170599,9635033471894926,1), (244772280,5039203739081702,0), (245611559,10362586752449026,0), (246402119,10291897618408501,0), (246564119,13094890997844751,1), (247380480,11018022696067577,0),
  (249010319,11971169665486126,1), (261500400,6528684231356477,0), (265275000,8421217906388477,0), (276161519,5958586330102501,1), (277998480,5050478173753202,0), (283645919,4967192291092126,0),
  (286435559,4240362486165901,1), (287097599,16057336441477426,1), (287226119,3455052934989751,0), (296754959,848682553524901,0), (307638119,1465871427551626,1), (311177160,7263575715383177,1),
  (311950559,503299871880901,1), (316166760,462960465329552,0), (317166959,1003362297493651,0), (319366919,16314498308639626,1), (325830600,14531892751788602,0), (331695000,4845218644553477,1),
  (333315119,11251108449737251,0), (334131480,6615837182716952,1), (337397519,13568829733365001,1), (341729280,3650179638242327,1), (341820000,6722834317611602,1), (344881919,12577435694354626,1),
  (346242600,14841252239726102,0), (348333599,6516689833484926,1), (349984800,13849858200715727,1), (352107000,12300782303847227,1), (356173319,6708964775669251,1), (356448600,10708209480881102,1),
  (357809519,5862684888841876,0), (364749480,4221394746080702,0), (365293919,4871290849831501,1), (368663400,3150478623078977,1), (368745599,10244471663131801,0), (372299760,2028319474293302,0),
  (373186559,7398922858007776,0), (373977119,13045197061052251,1), (374075399,4417032615576676,0), (376860600,9588328134547352,1), (378869400,7592880869861477,0), (380602800,8596934095536977,0),
  (382644000,3768451207808477,0), (385705919,4311350176664626,1), (389384399,13465797637748551,1), (392759280,12999023363713577,0), (397928160,9292973956253177,1), (399654119,14254989077610376,0),
  (403917959,15595849343505526,1), (414899399,6870253354921051,1), (428652000,597712875171602,0), (429432959,2568721306457401,1), (433535760,812536686698927,0), (434422559,12865305009863401,1),
  (435084599,3958286868241801,1), (441294480,6096113242981952,0), (442924319,7723663896104251,0), (446941800,14604695351283227,0), (455723399,8608853677129801,0), (459098280,9002098779561077,0),
  (459189000,4213928870438477,1), (459270000,13210299198383477,1), (460728119,11201414512944751,0), (470256959,2163460377259276,0), (471912480,843189137803202,1), (477559800,15068734583189477,1),
  (479462760,7225558871643302,0), (480349559,2851338385326526,1), (481140119,9926853422642251,1), (490668959,5176621789770526,1), (492868919,478386121119001,0), (496547399,8203592747931676,0),
  (497971919,5876709185628376,0), (510899519,5593542134336251,0), (515297160,1781725589130677,0), (516650400,8966436996303977,0), (516732599,8864728346930551,0), (520286760,11417379933196427,1),
  (545849280,8887635769024202,0), (545915160,6533487323850677,0), (550362600,4357059193524227,1), (551723519,10905244542223126,0), (551904959,2067558935998651,0), (552744119,8983503403155376,0),
  (564310800,14954271572652602,0), (566327160,13989050983144427,1), (566433000,7688232338699102,1), (568053119,166757996936626,0), (568869480,7314989625455702,0), (579619919,10068530247181501,1),
  (583298399,9218291868366676,0), (596014319,11027623227276751,0), (600031919,3791626236929626,0), (603483599,6306325381687426,1), (605134919,2043745130082751,0), (607085280,6242612147158577,1),
  (607176000,10029887243663477,0), (608715119,14109393699557251,1), (608813399,9768951756895426,0), (612254160,4680423991105052,1), (613980119,15164505972146626,0), (617382000,1609121982004727,1),
  (620443919,9663269317983376,0), (623346959,13328244296923651,1), (629225399,12782113169406676,1), (632772000,3691307754546602,1), (649539119,12274891936087876,1), (653078160,13874587972607552,0),
  (657525600,978853585246727,0), (669160559,13929501648368401,0), (675216119,2765377695611626,1), (686782919,6950186608771501,1), (693927000,14917767153075977,0), (694675559,187753194184651,1),
  (695564399,10783650877330426,1), (698349600,5885295063935477,0), (704994959,1798416181493026,0), (706650480,11547027420440702,0), (714339000,4507820383979102,0), (715087559,342432938153401,1),
  (739829160,8043161624985677,1), (740602559,8753917415174026,1), (741555119,9342360409162876,0), (744001319,13220981996753626,1), (749969280,2691165225636077,1), (750035160,15344045540310677,1),
  (760241160,3350178192973802,1), (762783480,13112386429404452,1), (764688600,9749195068274852,0), (767070119,2746816126335376,1), (770381280,15149071804879202,0), (774894600,10618495229379227,0),
  (780678000,510895799826602,0), (781426559,15494860657332151,0), (784825319,7098757730470501,1), (803607480,15874966656686327,1), (805512600,6794811958471727,0), (807521400,8372466779463977,0),
  (811205280,15053170363618577,1), (817809599,69638104867426,1), (818036399,5280145586922301,0), (822912599,11184924506461801,1), (826580160,14360282368669427,1), (827933400,3679483347452102,0),
  (834225480,617356711608827,1), (837672959,7091557020103651,1), (838221599,1653558683107426,0), (843453119,13029729086655376,1), (857304000,9952743790401602,1), (861645600,8360170967435477,0),
  (863736599,3633459405907426,0), (867338280,182259778462952,0), (880696919,7705023759339001,0), (882057600,7240289621101727,1), (884375399,14715609969016051,0), (887816160,8856777078261302,1),
  (887841000,1420412694362852,0), (889380119,1586521627847251,0), (893624519,14568060879403126,0), (894645119,2641633900436626,1), (908253000,300531348029102,0), (909890399,259241097696676,0),
  (924890400,8007422583697727,0), (925199399,8593385702732926,1), (929413559,9112774421181526,0), (938732760,14900767767372677,0), (939732959,11438057825625526,0), (941388480,10816939028908202,1),
  (943949160,10422136087225052,0), (944835959,7546315467371776,1), (964361160,14304597660840677,1), (969350760,7503982410787052,1), (976293119,6833454961989751,0), (979014600,13712090108754227,0),
  (981396119,8658675940821001,0), (984879000,9742379338604102,1), (992962800,15019237065119477,0), (994913280,4974238246614827,0), (995085000,14184781585386602,1), (1008271919,16175286539067751,1),
  (1011641400,10751441241703352,0), (1011723599,2968336506841801,0), (1017933480,3401592103046327,0), (1024666319,698109925043626,0), (1025483760,9069341419750802,1), (1025531280,14013722484148577,0),
  (1026302519,2710311706758751,1), (1026483959,11023516111789276,0), (1028139480,5700133098421952,1), (1033786919,1718917667748376,1), (1035689760,16370225335075802,0), (1035737280,4878336805354202,1),
  (1042632119,5549613087049126,0), (1048551480,1721770083545702,0), (1051112160,4185448810405052,0), (1052547599,12567761417542426,0), (1055559600,2009020680078602,0), (1057779119,3934560141292876,1),
  (1057877399,16030387792750426,1), (1063044119,4989672413882251,1), (1071524160,11641012469698802,1), (1071630000,5340193825253477,0), (1076513760,4840397219645177,0), (1078289399,2607279611142301,0),
  (1083456119,3715111323579751,1), (1084272480,7265492107385702,0), (1085902319,447528739814251,0), (1086177600,14621607003290477,0), (1089919800,13630212964280102,0), (1095022919,15046124408095876,0),
  (1097812559,11460812934627151,0), (1098474599,3983035627276801,1), (1102167000,11814891489062852,1), (1107950519,15477577773939376,0), (1112373000,7681848730217852,0), (1114890480,8444151756427577,0),
  (1115434919,14486183734929001,0), (1124216399,13317305083538551,1), (1127001600,10952603476351727,1), (1131829319,15445276715024251,1), (1133465519,2450449736891251,1), (1140949919,1459055697880876,0),
  (1142852760,8704297223984552,1), (1149633119,13206063994779751,1), (1152241319,14170715624721751,1), (1153197000,4012845203279102,0), (1154058959,8059852217348026,0), (1159161959,12743554864721776,0),
  (1163264760,4725934209108302,1), (1164151559,6603868974008401,0), (1164942119,9391661508510376,1), (1169254559,8429089952839651,0), (1172928600,3073217318583602,0), (1176670919,2087055458394001,0),
  (1178621280,2041510300967327,0), (1178793000,4820469885518477,1)
])

set_option maxRecDepth 4096 in
private def orb253 : Orbit := (49308808782358125, 1, [
  (16261679,5093113695507338,1), (47702639,38014635784763138,0), (98034287,48567063717836528,0), (105802319,42667999596259538,1), (109884719,38796674964209663,1), (134113439,12169300484854013,0),
  (139556639,44167795999840013,0), (169351679,45362438240331713,0), (201835919,41539780275155663,0), (225967439,7603154442896513,1), (227866079,42040742298517463,0), (278197727,16057195987196228,0),
  (328529375,46976890307835443,0), (369191639,30608569643539388,1), (396265079,11516241623724338,0), (427291319,960153432525788,1), (430110119,24268652542922288,1), (455602439,11194818097850888,0),
  (455868119,29601273544755413,1), (488527319,39364040265087038,0), (491346119,39090065610007913,0), (517104119,20840212846365413,0), (521964119,407755238302913,0), (523324919,12695101619863163,1),
  (547722119,18603543748577288,1), (552076679,35626895154938588,1), (602408327,8993693918948603,1), (652739975,42966766385530943,1), (656518079,38597571197773088,1), (656926319,8839539590293913,0),
  (685237439,6211036747177763,1), (735569087,20986221690598028,0), (752862719,17552958927541538,1), (777357119,2900456140869788,1), (779398319,19187614461803288,0), (781711679,41362420061299838,1),
  (807709439,37997724132755888,0), (814195919,13957288330648163,1), (842947679,21882053105875463,0), (844813919,20296064238487538,0), (895145567,27357679709674178,1), (945477215,39480072824255018,0),
  (978007079,26903782553735588,1), (978415319,18584363460325163,0), (981234119,22598111308059788,1), (1031565767,12248974798123928,1), (1039651319,35549637778817663,1), (1067962439,2907077416005263,1),
  (1069861079,37344665271626213,1), (1073405639,41337156685211888,1), (1100479079,37251857425244963,0), (1100887319,26788577080427663,0), (1129464119,6120888410299163,1), (1131505319,24551907982639538,1),
  (1134324119,41428823338815413,1), (1164942119,15609680475551663,0), (1166205719,44170249269684038,1), (1190700119,46668636494267288,1), (1195560119,26236178886204788,1), (1196823719,33358135166268413,0),
  (1247155367,43547375060503178,1), (1297487015,34630229400454643,0), (1299496079,36648606423766838,0), (1299904319,43336216090204538,0), (1302217679,18346074158749838,1), (1328481119,9805359911634788,1),
  (1378812767,6741639342627053,1), (1389451439,12651901286036513,0), (1421968079,44852820043869338,1), (1422376319,45108845956086413,1), (1424689679,41557316538700463,1), (1452994319,45016038109705163,1),
  (1455307679,17882034926843588,1), (1481305439,14517338998299638,1), (1481571119,39355378199424788,0), (1486431119,29642226848396663,0), (1512189119,15680096587567913,1), (1513822079,8128755230808713,1),
  (1517366639,24984414152835638,0), (1518312719,6657317762382788,0), (1568644367,6322147876983803,1), (1618976015,17284442911799018,1), (1655147639,15991333838492513,1), (1682221079,26913063338373713,0),
  (1686808919,15599987211596288,0), (1710940439,37403753915915888,0), (1712839079,37539561749026838,0), (1717426919,13363318113808163,1), (1746684119,28853360154156038,1), (1772442119,42761426161616663,1),
  (1777619639,24195547458595013,0), (1803060119,31949312058201038,0), (1805101319,1071522848183288,0), (1807414679,25390189699086713,0), (1809183719,42221284495677788,0), (1833412439,39176383781797763,0),
  (1835311079,22161301603653713,0), (1838855639,13290625508798138,0), (1889187287,22478778100067153,0), (1939518935,22305369007084118,1), (1942882319,22092500053536413,0), (1945195679,37835721898812338,0),
  (1971193439,32327164718861513,0), (1975813679,44174497806651713,1), (2008297919,33920256087255038,1), (2034736319,34677244022833913,0), (2037555119,21540101859313538,0), (2063313119,39735890369587913,1),
  (2065354319,45303742433487038,0), (2095564079,21372434909413088,1), (2098285679,18076931404244213,0), (2099108639,42515816334253763,1), (2129409119,27693262074390413,1), (2179740767,28453224776290178,0),
  (2230072415,15953696245925393,1), (2280404063,4160523569032058,0), (2330735711,7912702483688048,0), (2356225319,48709790395678913,0), (2359044119,14134035718089788,1), (2386843319,37897676292263288,0),
  (2389662119,48343007894218538,1), (2390925719,12587739146144663,1), (2419774679,10670865263020463,1), (2421640919,30523488909701288,1), (2446038119,19281041027160413,0), (2476390439,39371280259198388,1),
  (2481833639,47787302008708763,0), (2532165287,23063467532269028,0), (2582496935,4764686041027868,1), (2618791679,14355336764356088,1), (2645055119,27253235031309788,0), (2650232639,17262801333915638,0),
  (2677306079,17465224576762463,0), (2680027679,18457443574407338,0), (2680533119,36742027096562288,0), (2706291119,18492174332919788,1), (2708332319,11196858888377663,1), (2711151119,47368525507215413,1),
  (2761482767,6420642045381428,1), (2767261439,42777328221390263,0), (2769160079,47200858557314963,1), (2772387119,23600436048977288,0), (2773747919,18736892419282538,0), (2799778079,44964189459526838,0),
  (2800186319,47364076623150788,1), (2802499679,20230073440289213,1), (2803322639,18942623353416263,0), (2804268719,43492751991100913,0), (2854600367,35361723009676928,1), (2904932015,33655747013451518,0),
  (2907349319,40607665406595788,0), (2909662679,2754355966699838,0), (2935660439,12252827546597138,1), (2935926119,26371560490687913,1), (2966544119,552417627424163,0), (2968177079,14439688784733713,1),
  (2972764919,26709086423431913,1), (3002339639,18339372351938138,1), (3027514439,41988461527149638,0), (3032134679,19534014592429838,1), (3058132439,39751792429361513,0), (3060031079,39887600262472463,1),
  (3060439319,14417291157807038,0), (3064618919,15711356627253788,1), (3088750439,31083539577352763,1), (3094193639,20204810064201263,1), (3095139719,14740881182189663,1), (3119368439,5264396714089013,1),
  (3169700087,21208960521913028,1), (3220031735,48450989249951243,0), (3228838319,33201599265372038,1), (3257415119,36116384360719163,1), (3262592639,38989118171766263,0), (3312924287,19332592107742778,0),
  (3318651119,3772849896853538,0), (3323828639,43091224981817513,1), (3324774719,14044822334330288,0), (3324871919,10634767430199413,0), (3350902079,43293648224664338,0), (3351310319,13535616617185163,1),
  (3355489919,36268294600700663,0), (3405821567,17798471532405428,1), (3443164319,23976499335075788,1), (3493495967,7854714780226178,1), (3536379000,1,0)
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

private def orbList_4 : List Orbit := [orb80, orb81, orb82, orb83, orb84, orb85, orb86, orb87, orb88, orb89, orb90, orb91, orb92, orb93, orb94, orb95, orb96]
private def orbList_4_ok : PLift (∀ o ∈ orbList_4, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_5 : List Orbit := [orb97, orb98, orb99, orb100, orb101, orb102, orb103, orb104, orb105, orb106, orb107, orb108, orb109, orb110, orb111]
private def orbList_5_ok : PLift (∀ o ∈ orbList_5, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_6 : List Orbit := [orb112, orb113, orb114, orb115, orb116, orb117, orb118, orb119, orb120, orb121, orb122, orb123, orb124, orb125, orb126, orb127, orb128, orb129, orb130, orb131]
private def orbList_6_ok : PLift (∀ o ∈ orbList_6, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_7 : List Orbit := [orb132, orb133, orb134, orb135, orb136, orb137, orb138, orb139, orb140, orb141, orb142, orb143, orb144, orb145, orb146]
private def orbList_7_ok : PLift (∀ o ∈ orbList_7, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_8 : List Orbit := [orb147, orb148, orb149, orb150, orb151, orb152, orb153, orb154, orb155, orb156, orb157, orb158, orb159]
private def orbList_8_ok : PLift (∀ o ∈ orbList_8, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_9 : List Orbit := [orb160]
private def orbList_9_ok : PLift (∀ o ∈ orbList_9, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_10 : List Orbit := [orb161]
private def orbList_10_ok : PLift (∀ o ∈ orbList_10, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_11 : List Orbit := [orb162]
private def orbList_11_ok : PLift (∀ o ∈ orbList_11, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_12 : List Orbit := [orb163]
private def orbList_12_ok : PLift (∀ o ∈ orbList_12, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_13 : List Orbit := [orb164]
private def orbList_13_ok : PLift (∀ o ∈ orbList_13, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_14 : List Orbit := [orb165]
private def orbList_14_ok : PLift (∀ o ∈ orbList_14, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_15 : List Orbit := [orb166]
private def orbList_15_ok : PLift (∀ o ∈ orbList_15, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_16 : List Orbit := [orb167]
private def orbList_16_ok : PLift (∀ o ∈ orbList_16, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_17 : List Orbit := [orb168]
private def orbList_17_ok : PLift (∀ o ∈ orbList_17, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_18 : List Orbit := [orb169]
private def orbList_18_ok : PLift (∀ o ∈ orbList_18, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_19 : List Orbit := [orb170]
private def orbList_19_ok : PLift (∀ o ∈ orbList_19, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_20 : List Orbit := [orb171, orb172, orb173, orb174, orb175]
private def orbList_20_ok : PLift (∀ o ∈ orbList_20, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_21 : List Orbit := [orb176, orb177, orb178, orb179, orb180]
private def orbList_21_ok : PLift (∀ o ∈ orbList_21, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_22 : List Orbit := [orb181, orb182, orb183, orb184, orb185]
private def orbList_22_ok : PLift (∀ o ∈ orbList_22, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_23 : List Orbit := [orb186, orb187, orb188, orb189, orb190]
private def orbList_23_ok : PLift (∀ o ∈ orbList_23, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_24 : List Orbit := [orb191, orb192, orb193, orb194, orb195]
private def orbList_24_ok : PLift (∀ o ∈ orbList_24, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_25 : List Orbit := [orb196, orb197, orb198, orb199, orb200]
private def orbList_25_ok : PLift (∀ o ∈ orbList_25, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_26 : List Orbit := [orb201, orb202, orb203, orb204, orb205]
private def orbList_26_ok : PLift (∀ o ∈ orbList_26, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_27 : List Orbit := [orb206, orb207, orb208, orb209, orb210]
private def orbList_27_ok : PLift (∀ o ∈ orbList_27, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_28 : List Orbit := [orb211, orb212, orb213, orb214, orb215, orb216, orb217, orb218, orb219, orb220, orb221]
private def orbList_28_ok : PLift (∀ o ∈ orbList_28, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_29 : List Orbit := [orb222]
private def orbList_29_ok : PLift (∀ o ∈ orbList_29, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_30 : List Orbit := [orb223]
private def orbList_30_ok : PLift (∀ o ∈ orbList_30, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_31 : List Orbit := [orb224]
private def orbList_31_ok : PLift (∀ o ∈ orbList_31, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_32 : List Orbit := [orb225]
private def orbList_32_ok : PLift (∀ o ∈ orbList_32, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_33 : List Orbit := [orb226]
private def orbList_33_ok : PLift (∀ o ∈ orbList_33, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_34 : List Orbit := [orb227]
private def orbList_34_ok : PLift (∀ o ∈ orbList_34, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_35 : List Orbit := [orb228]
private def orbList_35_ok : PLift (∀ o ∈ orbList_35, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_36 : List Orbit := [orb229]
private def orbList_36_ok : PLift (∀ o ∈ orbList_36, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_37 : List Orbit := [orb230]
private def orbList_37_ok : PLift (∀ o ∈ orbList_37, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_38 : List Orbit := [orb231]
private def orbList_38_ok : PLift (∀ o ∈ orbList_38, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_39 : List Orbit := [orb232]
private def orbList_39_ok : PLift (∀ o ∈ orbList_39, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_40 : List Orbit := [orb233]
private def orbList_40_ok : PLift (∀ o ∈ orbList_40, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_41 : List Orbit := [orb234, orb235, orb236]
private def orbList_41_ok : PLift (∀ o ∈ orbList_41, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_42 : List Orbit := [orb237]
private def orbList_42_ok : PLift (∀ o ∈ orbList_42, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_43 : List Orbit := [orb238, orb239, orb240, orb241]
private def orbList_43_ok : PLift (∀ o ∈ orbList_43, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_44 : List Orbit := [orb242, orb243, orb244, orb245]
private def orbList_44_ok : PLift (∀ o ∈ orbList_44, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_45 : List Orbit := [orb246, orb247, orb248]
private def orbList_45_ok : PLift (∀ o ∈ orbList_45, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_46 : List Orbit := [orb249, orb250]
private def orbList_46_ok : PLift (∀ o ∈ orbList_46, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_47 : List Orbit := [orb251]
private def orbList_47_ok : PLift (∀ o ∈ orbList_47, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_48 : List Orbit := [orb252]
private def orbList_48_ok : PLift (∀ o ∈ orbList_48, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_49 : List Orbit := [orb253]
private def orbList_49_ok : PLift (∀ o ∈ orbList_49, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49)))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok.down (forall_append orbList_1_ok.down (forall_append orbList_2_ok.down (forall_append orbList_3_ok.down (forall_append orbList_4_ok.down (forall_append orbList_5_ok.down (forall_append orbList_6_ok.down (forall_append orbList_7_ok.down (forall_append orbList_8_ok.down (forall_append orbList_9_ok.down (forall_append orbList_10_ok.down (forall_append orbList_11_ok.down (forall_append orbList_12_ok.down (forall_append orbList_13_ok.down (forall_append orbList_14_ok.down (forall_append orbList_15_ok.down (forall_append orbList_16_ok.down (forall_append orbList_17_ok.down (forall_append orbList_18_ok.down (forall_append orbList_19_ok.down (forall_append orbList_20_ok.down (forall_append orbList_21_ok.down (forall_append orbList_22_ok.down (forall_append orbList_23_ok.down (forall_append orbList_24_ok.down (forall_append orbList_25_ok.down (forall_append orbList_26_ok.down (forall_append orbList_27_ok.down (forall_append orbList_28_ok.down (forall_append orbList_29_ok.down (forall_append orbList_30_ok.down (forall_append orbList_31_ok.down (forall_append orbList_32_ok.down (forall_append orbList_33_ok.down (forall_append orbList_34_ok.down (forall_append orbList_35_ok.down (forall_append orbList_36_ok.down (forall_append orbList_37_ok.down (forall_append orbList_38_ok.down (forall_append orbList_39_ok.down (forall_append orbList_40_ok.down (forall_append orbList_41_ok.down (forall_append orbList_42_ok.down (forall_append orbList_43_ok.down (forall_append orbList_44_ok.down (forall_append orbList_45_ok.down (forall_append orbList_46_ok.down (forall_append orbList_47_ok.down (forall_append orbList_48_ok.down (orbList_49_ok.down)))))))))))))))))))))))))))))))))))))))))))))))))

private def list_0 : List ℕ := [5019, 14723, 32655, 33915, 41393, 43073, 52269, 62295, 69743, 70329, 202629, 202755, 211493, 232365, 239925, 240555, 241269, 249293, 251295, 260169, 260745, 401079, 401205, 401919, 410025, 428843, 438879, 439005, 439719, 448455]
private def rows_ok_0 : PLift (checkRows orbitTable list_0 [
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(126,0,5),(212,7,9),(246,23,0),(159,2,3),(183,2,3),(160,28,29),(225,13,15),(36,1,0),(87,1,2),(81,34,92),(230,129,130),(197,11,15),(175,70,73),(171,242,273),(252,168,176),(235,30,35),(250,10,12),(237,40,41),(253,0,1),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(122,3,7),(219,8,14),(248,1,5),(134,2,5),(191,9,11),(165,14,15),(231,32,33),(64,1,0),(91,4,0),(82,67,48),(230,242,248),(205,9,15),(179,8,20),(171,287,48),(252,275,290),(234,32,43),(251,3,6),(237,46,51),(253,0,2),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(118,4,1),(221,15,12),(238,11,17),(158,10,8),(210,8,12),(170,19,22),(222,2,5),(77,5,2),(111,7,4),(81,3,158),(230,304,20),(196,92,145),(174,116,157),(171,71,233),(252,204,225),(236,29,102),(249,73,93),(237,8,17),(253,0,4),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(125,2,1),(220,5,0),(241,1,13),(155,18,15),(195,21,4),(169,14,17),(233,33,36),(44,4,6),(96,17,14),(81,51,221),(230,126,139),(196,112,164),(174,152,45),(171,3,170),(252,47,76),(236,50,132),(249,5,27),(237,67,77),(253,0,5),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(121,7,5),(215,0,1),(247,22,8),(131,4,5),(187,8,13),(163,31,35),(229,33,36),(45,0,5),(85,10,2),(82,35,42),(230,53,81),(205,16,44),(179,33,60),(171,196,105),(252,243,284),(234,65,37),(251,34,46),(237,112,121),(253,0,6),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(116,2,0),(218,2,3),(240,0,10),(149,4,6),(208,1,7),(164,42,0),(226,9,12),(59,1,0),(108,1,5),(82,12,22),(230,197,220),(205,7,24),(179,7,37),(171,205,119),(252,238,276),(234,34,5),(251,33,45),(237,13,25),(253,0,7),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(116,4,3),(218,18,1),(240,8,22),(150,0,5),(203,0,6),(164,15,19),(226,41,0),(46,4,2),(112,5,0),(81,30,177),(230,146,177),(197,58,21),(175,68,25),(171,27,292),(252,203,239),(235,34,14),(250,7,17),(237,75,88),(253,0,8),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(125,5,13),(220,8,24),(241,29,9),(155,21,13),(195,13,5),(169,41,46),(233,5,12),(20,1,2),(96,7,3),(81,100,125),(230,278,9),(196,103,28),(174,27,125),(171,127,136),(252,40,101),(236,147,119),(249,6,48),(237,139,152),(253,0,9),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(126,9,2),(212,18,13),(246,1,15),(141,3,2),(200,7,3),(160,13,19),(225,14,21),(34,3,0),(83,2,0),(82,56,17),(230,297,36),(205,12,57),(179,31,2),(171,128,176),(252,215,268),(234,67,63),(251,8,26),(237,85,99),(253,0,10),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(124,3,7),(217,19,13),(245,7,26),(142,10,9),(201,6,0),(168,34,43),(224,14,20),(31,0,1),(100,2,1),(81,202,68),(230,145,186),(197,3,50),(175,4,51),(171,26,74),(252,278,33),(235,52,51),(250,24,47),(237,192,206),(253,0,11),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(120,7,6),(211,1,2),(242,20,12),(152,3,0),(180,4,2),(162,17,35),(223,32,3),(17,5,3),(114,2,4),(81,87,96),(230,11,136),(197,39,30),(175,0,63),(171,191,1),(252,217,85),(235,59,47),(250,5,2),(237,134,185),(253,0,29),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(126,1,5),(212,5,6),(246,4,19),(127,4,0),(188,5,2),(160,11,27),(225,25,41),(48,1,6),(88,6,0),(81,46,54),(230,22,151),(196,50,29),(174,103,78),(171,256,55),(252,291,167),(236,55,20),(249,106,101),(237,89,138),(253,0,30),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(118,5,10),(221,5,11),(238,6,0),(156,3,2),(181,2,1),(170,21,37),(222,12,29),(23,1,0),(95,3,2),(82,54,14),(230,75,193),(205,1,65),(179,26,22),(171,80,227),(252,34,214),(234,7,1),(251,50,49),(237,194,230),(253,0,31),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(123,9,11),(216,14,7),(239,22,17),(145,7,16),(173,0,2),(167,41,12),(232,33,3),(39,9,2),(86,7,15),(81,145,16),(230,98,224),(196,64,90),(174,137,158),(171,111,63),(252,114,293),(236,79,112),(249,111,118),(237,113,171),(253,0,33),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(119,5,7),(214,5,3),(244,16,15),(132,4,14),(202,11,15),(161,15,35),(228,16,34),(80,0,1),(97,4,10),(81,170,142),(230,127,250),(196,9,37),(174,77,112),(171,299,288),(252,75,265),(236,47,99),(249,105,115),(237,195,236),(253,0,34),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(118,8,1),(221,7,6),(238,16,14),(158,2,11),(210,11,0),(170,19,38),(222,30,5),(77,4,1),(111,6,0),(81,199,168),(230,178,295),(196,102,138),(174,99,130),(171,266,253),(252,153,39),(236,60,110),(249,73,87),(237,218,17),(253,0,35),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(124,1,7),(217,17,16),(245,4,3),(142,1,8),(201,13,1),(168,12,30),(224,25,45),(72,2,4),(100,10,4),(81,22,4),(230,233,65),(197,12,33),(175,61,3),(171,61,50),(252,68,260),(235,48,65),(250,44,53),(237,215,14),(253,0,36),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(121,1,5),(215,9,15),(247,3,5),(131,9,7),(187,11,0),(163,31,7),(229,16,36),(45,3,4),(85,8,5),(82,26,45),(230,214,40),(205,17,38),(179,25,47),(171,86,118),(252,193,107),(234,11,39),(251,34,41),(237,61,121),(253,0,37),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(121,4,5),(215,4,7),(247,14,15),(154,0,6),(206,5,9),(163,34,10),(229,31,7),(71,0,1),(90,4,3),(81,89,205),(230,82,218),(196,3,48),(174,10,67),(171,163,201),(252,210,129),(236,5,76),(249,90,110),(237,18,82),(253,0,38),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(116,8,3),(218,10,19),(240,11,15),(150,4,7),(203,2,8),(164,15,37),(226,25,0),(46,0,1),(112,4,7),(81,220,190),(230,288,147),(197,62,13),(175,60,15),(171,207,306),(252,151,58),(235,50,18),(250,7,15),(237,23,88),(253,0,39),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(123,0,8),(216,18,0),(239,7,13),(145,10,14),(173,16,4),(167,14,37),(232,7,31),(15,0,2),(86,0,3),(81,195,166),(230,256,106),(196,54,122),(174,9,81),(171,239,28),(252,106,14),(236,6,103),(249,112,7),(237,188,233),(253,0,40),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(116,1,3),(218,8,5),(240,4,13),(150,2,3),(203,7,3),(164,41,29),(226,33,21),(63,1,0),(112,2,3),(81,184,146),(230,285,219),(197,16,70),(175,66,42),(171,8,188),(252,266,304),(235,73,41),(250,52,40),(237,183,16),(253,0,63),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(125,10,1),(220,15,13),(241,18,32),(155,2,3),(195,6,1),(169,33,18),(233,32,18),(44,9,7),(96,15,16),(81,141,99),(230,296,231),(196,10,123),(174,92,29),(171,62,247),(252,44,78),(236,83,3),(249,86,63),(237,135,224),(253,0,64),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(123,3,11),(216,26,23),(239,32,5),(147,0,2),(190,8,2),(167,27,15),(232,21,8),(29,0,2),(110,4,5),(81,215,185),(230,69,277),(197,47,25),(175,56,26),(171,159,47),(252,264,300),(235,55,24),(250,51,39),(237,131,221),(253,0,65),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(121,0,6),(215,11,16),(247,2,12),(154,5,2),(206,2,0),(163,14,2),(229,38,26),(26,0,1),(90,0,2),(81,214,38),(230,140,66),(196,140,98),(174,65,21),(171,171,100),(252,174,202),(236,71,12),(249,10,122),(237,7,106),(253,0,66),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(116,7,0),(218,7,20),(240,1,17),(149,0,7),(208,6,3),(164,2,36),(226,17,7),(68,0,1),(108,3,0),(82,66,9),(230,117,46),(205,23,19),(179,18,12),(171,42,68),(252,180,223),(234,23,15),(251,4,2),(237,45,148),(253,0,68),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(123,7,11),(216,16,11),(239,3,29),(147,3,5),(190,3,4),(167,3,44),(232,40,30),(51,0,5),(110,9,10),(81,77,11),(230,135,77),(197,40,41),(175,65,67),(171,15,84),(252,137,192),(235,0,4),(250,31,33),(237,54,161),(253,0,69),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(124,3,7),(217,15,13),(245,8,27),(151,11,0),(204,12,13),(168,39,29),(224,35,27),(41,0,5),(109,6,8),(81,40,217),(230,148,89),(196,53,59),(174,86,93),(171,70,137),(252,201,252),(236,84,96),(249,51,53),(237,5,111),(253,0,70),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(122,12,10),(219,3,25),(248,22,9),(129,5,7),(207,0,2),(165,36,27),(231,31,20),(65,1,3),(89,2,3),(81,114,50),(230,209,150),(197,71,0),(175,55,57),(171,166,243),(252,132,189),(235,56,60),(250,30,32),(237,2,108),(253,0,71),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(118,0,1),(221,0,2),(238,18,10),(158,7,0),(210,1,2),(170,19,10),(222,13,5),(77,3,0),(111,5,9),(81,139,183),(230,15,268),(196,109,130),(174,84,101),(171,143,269),(252,89,165),(236,88,120),(249,73,82),(237,173,17),(253,0,72),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_1 : List ℕ := [449169, 457193, 457275, 458775, 466725, 467229, 468323, 468615, 599655, 600369, 608393, 609819, 619845, 628005, 628875, 636825, 637455, 646779, 647619, 647873, 657225, 808269, 816375, 817973, 826329, 827169, 827325, 835275, 835905, 836775]
private def rows_ok_1 : PLift (checkRows orbitTable list_1 [
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(124,4,7),(217,7,9),(245,9,0),(142,6,11),(201,2,4),(168,12,5),(224,8,45),(72,0,3),(100,8,0),(81,211,19),(230,92,24),(197,18,29),(175,54,62),(171,245,69),(252,8,82),(235,58,71),(250,44,48),(237,169,14),(253,0,73),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(121,4,5),(215,3,7),(247,6,0),(131,2,8),(187,14,2),(163,31,25),(229,0,36),(45,1,2),(85,7,3),(82,8,52),(230,70,3),(205,21,34),(179,16,32),(171,280,132),(252,147,212),(234,24,42),(251,34,39),(237,12,121),(253,0,74),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(122,4,10),(219,6,13),(248,20,11),(133,7,16),(192,4,7),(165,2,42),(231,25,16),(33,5,1),(104,11,1),(81,210,121),(230,168,112),(196,66,104),(174,62,96),(171,262,115),(252,205,277),(236,80,133),(249,127,11),(237,48,158),(253,0,75),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(120,0,3),(211,3,12),(242,21,16),(148,2,9),(178,7,12),(162,15,7),(223,21,15),(38,2,0),(102,8,1),(81,18,194),(230,204,159),(196,60,94),(174,98,128),(171,276,142),(252,0,83),(236,144,26),(249,25,41),(237,123,226),(253,0,76),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(124,9,7),(217,10,1),(245,5,1),(151,1,10),(204,3,8),(168,24,18),(224,1,41),(41,3,1),(109,2,9),(81,59,79),(230,34,291),(196,125,4),(174,61,107),(171,32,241),(252,95,183),(236,82,153),(249,21,45),(237,208,59),(253,0,77),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(119,8,7),(214,8,20),(244,3,23),(140,2,0),(186,6,9),(161,27,20),(228,21,15),(76,3,1),(98,0,7),(81,132,159),(230,91,33),(197,37,56),(175,64,9),(171,244,154),(252,92,182),(235,2,39),(250,8,13),(237,22,136),(253,0,78),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(120,5,3),(211,14,5),(242,2,24),(128,1,5),(185,7,0),(162,18,10),(223,0,39),(14,1,0),(115,3,2),(82,5,19),(230,99,43),(205,27,50),(179,0,15),(171,58,281),(252,16,117),(234,57,21),(251,43,51),(237,81,193),(253,0,79),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(119,0,7),(214,19,11),(244,19,14),(132,1,15),(202,9,17),(161,15,8),(228,42,34),(80,9,4),(97,13,8),(81,134,178),(230,208,165),(196,65,119),(174,124,4),(171,226,147),(252,7,103),(236,118,25),(249,55,74),(237,35,146),(253,0,80),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(123,4,11),(216,24,20),(239,37,35),(145,17,4),(173,8,19),(167,8,13),(232,32,37),(39,3,4),(86,6,16),(81,225,148),(230,272,301),(196,132,40),(174,74,145),(171,169,135),(252,112,294),(236,115,155),(249,59,30),(237,184,64),(253,0,101),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(121,8,6),(215,2,18),(247,11,7),(144,3,1),(189,5,0),(163,0,5),(229,25,30),(43,3,1),(103,3,0),(81,55,227),(230,29,71),(197,31,66),(175,48,11),(171,274,240),(252,21,218),(235,68,17),(250,37,22),(237,182,60),(253,0,102),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(122,11,7),(219,27,0),(248,8,12),(134,1,0),(191,3,10),(165,20,25),(231,21,27),(78,0,3),(91,5,2),(82,32,34),(230,1,52),(205,26,6),(179,10,56),(171,307,9),(252,158,51),(234,36,56),(251,30,19),(237,26,172),(253,0,103),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(123,5,11),(216,12,15),(239,0,2),(147,7,4),(190,12,5),(167,27,32),(232,1,8),(29,3,1),(110,3,0),(81,153,200),(230,227,254),(197,52,22),(175,47,17),(171,44,67),(252,211,124),(235,70,26),(250,51,36),(237,83,221),(253,0,104),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(124,6,5),(217,21,6),(245,11,13),(151,5,6),(204,7,1),(168,0,7),(224,15,21),(18,3,2),(109,0,1),(81,224,144),(230,73,109),(196,85,30),(174,147,102),(171,150,216),(252,55,256),(236,61,149),(249,104,83),(237,147,33),(253,0,105),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(119,5,7),(214,15,3),(244,0,6),(132,0,3),(202,14,8),(161,30,37),(228,14,20),(80,5,7),(97,12,2),(81,28,44),(230,234,270),(196,126,83),(174,71,26),(171,98,202),(252,66,282),(236,121,56),(249,0,113),(237,155,43),(253,0,106),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(122,11,7),(219,12,0),(248,10,18),(133,15,0),(192,5,18),(165,10,19),(231,47,6),(47,5,4),(104,12,15),(81,58,83),(230,222,260),(196,21,151),(174,89,46),(171,149,270),(252,100,13),(236,0,105),(249,60,49),(237,204,93),(253,0,107),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(125,8,1),(220,25,20),(241,20,31),(155,16,4),(195,20,12),(169,14,23),(233,27,36),(44,1,10),(96,1,6),(81,102,226),(230,67,116),(196,84,57),(174,48,14),(171,206,64),(252,185,120),(236,108,65),(249,57,50),(237,27,181),(253,0,108),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(122,0,10),(219,1,22),(248,25,33),(133,13,5),(192,0,17),(165,17,26),(231,40,1),(33,3,4),(104,2,14),(81,130,13),(230,121,174),(196,11,152),(174,69,44),(171,175,29),(252,246,184),(236,123,77),(249,23,15),(237,56,207),(253,0,109),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(123,12,11),(216,2,1),(239,6,24),(147,10,6),(190,7,6),(167,3,16),(232,20,30),(51,4,3),(110,8,6),(81,24,23),(230,281,37),(197,43,38),(175,58,53),(171,193,99),(252,72,302),(235,20,9),(250,31,29),(237,0,161),(253,0,110),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(122,2,10),(219,15,16),(248,26,4),(129,1,0),(207,5,4),(165,36,45),(231,12,20),(65,0,2),(89,1,0),(81,52,62),(230,61,120),(197,1,68),(175,45,40),(171,53,264),(252,64,299),(235,72,61),(250,30,28),(237,212,108),(253,0,111),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(124,6,5),(217,5,6),(245,2,15),(138,2,1),(194,1,0),(168,35,1),(224,0,11),(53,0,1),(105,1,4),(82,44,50),(230,284,50),(205,36,30),(179,63,58),(171,13,215),(252,295,227),(234,2,61),(251,13,11),(237,58,210),(253,0,112),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(116,9,0),(218,9,17),(240,5,18),(130,8,9),(176,5,7),(164,39,5),(226,23,32),(75,0,1),(92,3,5),(81,109,233),(230,179,236),(196,16,20),(174,83,90),(171,81,34),(252,59,303),(236,4,9),(249,2,4),(237,174,71),(253,0,113),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(121,2,6),(215,13,12),(247,13,4),(144,0,2),(189,7,2),(163,0,22),(229,10,30),(43,2,0),(103,2,4),(81,237,235),(230,200,30),(197,34,60),(175,39,72),(171,156,261),(252,258,28),(235,11,21),(250,37,18),(237,128,60),(253,0,130),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(117,10,6),(213,13,18),(243,16,9),(143,1,13),(199,20,5),(166,32,11),(227,26,3),(67,7,5),(106,17,0),(81,236,90),(230,264,122),(196,99,12),(174,30,114),(171,165,6),(252,169,232),(236,141,7),(249,114,85),(237,4,203),(253,0,131),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(125,5,13),(220,19,24),(241,19,10),(139,0,7),(198,2,9),(169,30,5),(233,26,0),(69,2,3),(113,2,5),(82,60,21),(230,306,173),(205,20,53),(179,57,19),(171,187,39),(252,86,171),(234,12,28),(251,28,15),(237,141,74),(253,0,132),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(120,4,6),(211,18,6),(242,7,3),(152,5,2),(180,1,7),(162,17,42),(223,26,3),(17,5,2),(114,1,4),(81,163,137),(230,199,41),(197,48,14),(175,52,19),(171,155,43),(252,43,140),(235,29,54),(250,5,50),(237,232,185),(253,0,133),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(125,6,1),(220,7,23),(241,33,25),(135,2,0),(209,1,6),(169,2,27),(233,13,40),(54,1,0),(93,4,2),(81,198,176),(230,259,128),(197,6,45),(175,37,8),(171,10,195),(252,37,136),(235,12,42),(250,4,49),(237,199,133),(253,0,134),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(119,6,4),(214,16,2),(244,18,12),(132,9,2),(202,2,13),(161,25,3),(228,2,26),(30,3,2),(97,3,14),(81,152,136),(230,195,38),(196,144,70),(174,70,160),(171,268,152),(252,159,230),(236,30,87),(249,40,9),(237,238,191),(253,0,135),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(123,3,11),(216,5,23),(239,1,33),(145,6,5),(173,20,11),(167,41,19),(232,26,3),(39,8,7),(86,13,12),(81,197,26),(230,27,201),(196,35,150),(174,28,136),(171,21,257),(252,233,22),(236,143,53),(249,39,12),(237,76,11),(253,0,136),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(119,8,7),(214,4,20),(244,5,1),(132,8,6),(202,1,12),(161,30,9),(228,41,20),(80,3,6),(97,11,9),(81,218,56),(230,96,249),(196,134,72),(174,55,155),(171,293,220),(252,4,105),(236,151,64),(249,0,109),(237,102,43),(253,0,137),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(122,1,7),(219,2,18),(248,15,13),(133,4,3),(192,10,1),(165,10,38),(231,29,6),(47,3,2),(104,10,9),(81,1,98),(230,78,239),(196,26,142),(174,68,8),(171,38,285),(252,31,141),(236,32,114),(249,60,42),(237,156,93),(253,0,138),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_2 : List ℕ := [854093, 854679, 855675, 856095, 864129, 864255, 864969, 865223, 865515, 996555, 1005375, 1006973, 1024275, 1025873, 1026165, 1026195, 1034229, 1034355, 1035645, 1062705, 1205423, 1213779, 1223355, 1224225, 1232093, 1232175, 1242255, 1243125, 1251075, 1252575]
private def rows_ok_2 : PLift (checkRows orbitTable list_2 [
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(120,9,3),(211,17,20),(242,4,5),(128,4,0),(185,1,9),(162,25,0),(223,10,34),(27,2,1),(115,4,1),(82,61,6),(230,303,189),(205,52,43),(179,3,65),(171,186,213),(252,241,50),(234,46,31),(251,14,9),(237,107,53),(253,0,140),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(123,3,11),(216,21,23),(239,12,15),(147,1,8),(190,11,9),(167,3,33),(232,0,30),(51,1,2),(110,7,2),(81,212,36),(230,155,0),(197,44,35),(175,50,33),(171,85,113),(252,11,126),(235,31,15),(250,31,25),(237,211,161),(253,0,141),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(118,3,10),(221,10,13),(238,12,15),(158,6,1),(210,9,6),(170,13,39),(222,28,10),(25,0,1),(111,8,1),(81,203,35),(230,149,305),(196,139,108),(174,66,40),(171,185,223),(252,123,220),(236,34,162),(249,107,100),(237,217,166),(253,0,142),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(120,11,3),(211,11,15),(242,14,15),(148,12,6),(178,1,15),(162,28,4),(223,23,5),(66,1,0),(102,2,12),(81,216,53),(230,185,45),(196,88,61),(174,133,113),(171,271,4),(252,253,73),(236,98,57),(249,47,36),(237,65,6),(253,0,143),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(125,12,1),(220,28,9),(241,0,4),(135,4,1),(209,8,7),(169,29,8),(233,34,10),(73,1,2),(93,0,5),(81,61,0),(230,21,211),(197,73,64),(175,49,43),(171,160,236),(252,200,12),(235,32,25),(250,45,42),(237,116,62),(253,0,144),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(118,6,1),(221,3,9),(238,4,7),(158,5,3),(210,7,5),(170,19,1),(222,23,5),(77,4,6),(111,2,0),(81,17,208),(230,32,221),(196,129,111),(174,54,36),(171,210,297),(252,269,88),(236,156,138),(249,73,67),(237,73,17),(253,0,145),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(124,0,7),(217,11,20),(245,19,25),(142,5,3),(201,10,9),(168,12,37),(224,18,45),(72,2,1),(100,7,4),(81,91,42),(230,103,269),(197,27,19),(175,35,30),(171,17,93),(252,197,6),(235,16,5),(250,44,41),(237,70,14),(253,0,146),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(118,7,10),(221,1,8),(238,19,1),(156,1,0),(181,0,8),(170,16,42),(222,8,35),(79,0,1),(95,1,0),(82,59,41),(230,28,215),(205,64,58),(179,55,50),(171,282,56),(252,139,236),(234,18,8),(251,25,22),(237,175,119),(253,0,147),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(125,4,1),(220,14,26),(241,24,30),(155,8,6),(195,17,15),(169,14,47),(233,4,36),(44,11,3),(96,12,4),(81,63,20),(230,153,10),(196,146,135),(174,97,87),(171,145,228),(252,130,231),(236,10,160),(249,5,1),(237,127,77),(253,0,148),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(117,8,6),(213,9,0),(243,23,4),(143,9,18),(199,17,22),(166,4,40),(227,40,32),(67,6,15),(106,6,18),(81,161,230),(230,230,180),(196,36,62),(174,43,64),(171,87,217),(252,209,145),(236,8,126),(249,13,89),(237,15,240),(253,0,171),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(116,11,3),(218,14,11),(240,9,16),(130,1,6),(176,8,11),(164,28,21),(226,4,42),(61,4,6),(92,8,1),(81,231,171),(230,56,302),(196,1,32),(174,13,56),(171,192,73),(252,23,247),(236,165,139),(249,71,18),(237,154,130),(253,0,172),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(121,4,5),(215,8,7),(247,9,17),(131,1,10),(187,4,7),(163,27,19),(229,4,41),(35,1,4),(85,0,4),(82,57,38),(230,104,57),(205,46,66),(179,51,67),(171,224,104),(252,244,187),(234,25,13),(251,7,42),(237,20,243),(253,0,173),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(117,3,6),(213,3,10),(243,20,7),(143,12,15),(199,24,7),(166,32,27),(227,9,3),(67,1,4),(106,16,19),(81,186,104),(230,132,94),(196,106,7),(174,11,82),(171,51,22),(252,115,46),(236,2,14),(249,114,80),(237,216,203),(253,0,175),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(125,9,13),(220,4,16),(241,26,3),(139,6,8),(198,6,11),(169,30,22),(233,6,0),(69,5,1),(113,1,4),(82,36,25),(230,181,137),(205,22,51),(179,49,4),(171,78,52),(252,26,271),(234,26,33),(251,28,12),(237,90,74),(253,0,176),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(116,6,3),(218,16,22),(240,6,20),(130,3,4),(176,3,9),(164,28,23),(226,2,42),(61,5,2),(92,4,6),(81,5,201),(230,274,246),(196,45,120),(174,85,141),(171,252,225),(252,19,259),(236,35,52),(249,17,108),(237,44,28),(253,0,177),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(122,9,7),(219,21,4),(248,32,17),(133,10,14),(192,14,6),(165,23,16),(231,2,43),(74,0,1),(104,3,8),(81,7,204),(230,203,171),(196,41,115),(174,123,23),(171,148,121),(252,53,297),(236,124,145),(249,81,43),(237,145,125),(253,0,178),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(120,8,6),(211,8,22),(242,9,25),(152,1,4),(180,3,9),(162,17,12),(223,9,3),(17,4,1),(114,0,3),(81,103,149),(230,49,4),(197,54,9),(175,44,5),(171,41,60),(252,288,237),(235,46,57),(250,5,46),(237,198,185),(253,0,179),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(126,4,5),(212,11,2),(246,16,8),(127,2,6),(188,3,10),(160,11,5),(225,0,41),(48,7,3),(88,4,8),(81,57,101),(230,63,18),(196,87,165),(174,38,119),(171,91,112),(252,63,15),(236,13,49),(249,106,76),(237,150,138),(253,0,180),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(124,2,5),(217,2,14),(245,21,6),(151,3,9),(204,11,5),(168,0,40),(224,26,21),(18,0,1),(109,7,4),(81,106,165),(230,86,51),(196,101,18),(174,122,37),(171,222,250),(252,235,196),(236,127,163),(249,104,69),(237,49,33),(253,0,181),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(124,1,7),(217,8,16),(245,24,14),(151,4,8),(204,9,6),(168,39,36),(224,29,27),(41,0,2),(109,5,8),(81,108,2),(230,307,289),(196,80,33),(174,32,150),(171,25,181),(252,25,306),(236,21,122),(249,51,34),(237,118,111),(253,0,183),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(117,0,4),(213,21,16),(243,19,18),(153,0,1),(172,0,1),(166,1,10),(227,8,18),(28,0,1),(84,0,1),(82,10,58),(230,80,141),(205,25,32),(179,44,48),(171,35,303),(252,2,111),(234,38,6),(251,53,27),(237,69,95),(253,0,14),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(124,9,7),(217,0,1),(245,16,17),(142,7,0),(201,3,5),(168,34,3),(224,10,20),(31,5,4),(100,5,9),(81,238,9),(230,253,7),(197,57,69),(175,34,46),(171,304,2),(252,261,69),(235,53,33),(250,24,6),(237,179,206),(253,0,15),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(123,3,11),(216,17,23),(239,16,23),(145,1,12),(173,3,6),(167,8,21),(232,24,37),(39,3,1),(86,2,16),(81,49,181),(230,158,228),(196,155,23),(174,22,60),(171,125,180),(252,226,32),(236,42,11),(249,59,8),(237,34,64),(253,0,16),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(125,9,13),(220,6,16),(241,23,28),(155,20,11),(195,7,11),(169,26,42),(233,11,23),(58,1,0),(96,0,11),(81,78,223),(230,138,213),(196,46,89),(174,39,75),(171,179,234),(252,251,70),(236,85,62),(249,117,70),(237,87,114),(253,0,17),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(122,9,7),(219,17,4),(248,23,29),(134,4,3),(191,0,4),(165,20,33),(231,14,27),(78,0,2),(91,3,2),(82,55,51),(230,194,263),(205,42,62),(179,66,11),(171,263,49),(252,273,98),(234,4,66),(251,30,10),(237,140,172),(253,0,18),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(117,5,6),(213,17,4),(243,24,2),(143,22,20),(199,4,11),(166,32,0),(227,35,3),(67,13,3),(106,15,9),(81,129,120),(230,275,60),(196,116,163),(174,163,51),(171,237,37),(252,42,173),(236,33,23),(249,114,72),(237,170,203),(253,0,19),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(126,7,5),(212,0,16),(246,20,2),(127,5,10),(188,8,12),(160,11,23),(225,30,41),(48,4,2),(88,2,5),(81,239,117),(230,225,292),(196,95,158),(174,20,91),(171,289,124),(252,1,143),(236,45,58),(249,106,68),(237,100,138),(253,0,20),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(119,10,4),(214,18,13),(244,24,7),(132,5,10),(202,10,0),(161,25,38),(228,13,26),(30,4,1),(97,1,5),(81,32,155),(230,210,279),(196,159,55),(174,35,104),(171,33,182),(252,30,170),(236,91,106),(249,40,126),(237,153,191),(253,0,21),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(123,9,11),(216,8,7),(239,10,26),(145,3,9),(173,9,18),(167,41,6),(232,39,3),(39,11,6),(86,10,17),(81,73,48),(230,47,142),(196,51,136),(174,162,76),(171,89,290),(252,133,245),(236,36,67),(249,39,128),(237,227,11),(253,0,22),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(122,9,7),(219,5,4),(248,24,0),(133,1,8),(192,15,9),(165,10,28),(231,39,6),(47,5,1),(104,7,15),(81,133,127),(230,97,184),(196,38,128),(174,33,117),(171,108,5),(252,221,57),(236,93,134),(249,60,28),(237,55,93),(253,0,23),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_3 : List ℕ := [1252995, 1260525, 1261869, 1393329, 1393455, 1394325, 1412355, 1421093, 1421679, 1422773, 1431129, 1431255, 1440075, 1440705, 1441575, 1451025, 1451415, 1458975, 1460475, 1460865, 1602323, 1610679, 1612095, 1619543, 1620129, 1621545, 1630575, 1638525, 1640123, 1647975]
private def rows_ok_3 : PLift (checkRows orbitTable list_3 [
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(118,2,10),(221,17,16),(238,8,13),(158,4,9),(210,3,10),(170,24,35),(222,32,0),(57,1,0),(111,3,10),(81,150,147),(230,131,216),(196,162,74),(174,108,15),(171,184,83),(252,74,207),(236,158,28),(249,123,92),(237,162,200),(253,0,24),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(125,6,1),(220,17,23),(241,38,14),(155,0,12),(195,10,2),(169,14,32),(233,19,36),(44,1,8),(96,18,6),(81,174,15),(230,238,16),(196,107,31),(174,159,95),(171,167,103),(252,9,160),(236,37,89),(249,57,31),(237,142,181),(253,0,25),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(119,5,7),(214,0,3),(244,11,21),(140,5,4),(186,8,3),(161,2,16),(228,25,38),(56,0,2),(98,3,1),(81,25,135),(230,39,144),(197,59,28),(175,24,69),(171,232,177),(252,307,155),(235,43,62),(250,19,9),(237,165,205),(253,0,26),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(126,4,5),(212,14,2),(246,14,3),(159,0,1),(183,0,7),(160,7,34),(225,9,36),(55,0,1),(87,3,0),(81,140,124),(230,166,13),(197,67,46),(175,29,16),(171,259,249),(252,240,194),(235,64,1),(250,0,16),(237,160,223),(253,0,43),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(116,11,3),(218,21,11),(240,21,3),(130,7,2),(176,10,6),(164,45,24),(226,1,28),(61,1,3),(92,2,7),(81,88,76),(230,176,25),(196,117,75),(174,7,135),(171,7,0),(252,18,262),(236,68,92),(249,98,16),(237,109,187),(253,0,44),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(120,5,3),(211,16,5),(242,0,11),(148,8,10),(178,0,14),(162,15,41),(223,35,15),(38,2,1),(102,0,1),(81,128,123),(230,162,8),(196,13,143),(174,24,146),(171,59,57),(252,48,296),(236,117,148),(249,25,78),(237,163,226),(253,0,45),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(117,3,6),(213,11,10),(243,5,22),(143,6,0),(199,2,0),(166,4,29),(227,6,32),(67,11,14),(106,4,20),(81,43,12),(230,240,119),(196,52,39),(174,6,161),(171,157,251),(252,102,60),(236,70,146),(249,13,77),(237,180,240),(253,0,47),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(126,8,2),(212,12,15),(246,11,7),(141,5,6),(200,8,9),(160,13,41),(225,39,21),(34,4,2),(83,4,5),(82,53,2),(230,271,167),(205,2,4),(179,59,61),(171,295,117),(252,152,127),(234,17,50),(251,8,36),(237,19,99),(253,0,48),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(124,1,7),(217,12,16),(245,20,12),(142,2,4),(201,7,8),(168,34,19),(224,38,20),(31,2,3),(100,3,6),(81,188,21),(230,114,282),(197,61,65),(175,28,31),(171,183,18),(252,208,186),(235,66,37),(250,24,3),(237,124,206),(253,0,49),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(121,9,5),(215,14,17),(247,16,10),(131,11,0),(187,10,12),(163,27,9),(229,14,41),(35,0,3),(85,9,1),(82,23,49),(230,124,290),(205,54,60),(179,34,40),(171,302,131),(252,150,122),(234,47,20),(251,7,35),(237,186,243),(253,0,50),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(118,9,1),(221,14,4),(238,5,2),(146,2,0),(177,0,1),(170,15,0),(222,16,43),(32,0,1),(107,2,0),(81,39,232),(230,287,190),(197,8,20),(175,27,36),(171,267,138),(252,104,79),(235,69,49),(250,38,11),(237,31,110),(253,0,51),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(123,5,11),(216,3,15),(239,25,14),(145,8,18),(173,7,10),(167,8,39),(232,5,37),(39,10,0),(86,1,11),(81,234,196),(230,299,198),(196,161,15),(174,3,25),(171,14,189),(252,181,162),(236,72,22),(249,59,3),(237,231,64),(253,0,52),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(117,9,6),(213,6,22),(243,1,25),(143,8,23),(199,10,16),(166,32,17),(227,20,3),(67,7,2),(106,13,0),(81,66,131),(230,143,19),(196,124,156),(174,143,12),(171,122,45),(252,287,272),(236,63,31),(249,114,64),(237,117,203),(253,0,53),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(125,2,1),(220,10,0),(241,6,2),(155,7,19),(195,9,14),(169,33,13),(233,37,18),(44,0,5),(96,8,2),(81,86,160),(230,196,87),(196,43,82),(174,1,41),(171,88,19),(252,61,49),(236,74,41),(249,86,35),(237,149,224),(253,0,54),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(126,8,2),(212,1,15),(246,12,10),(127,1,8),(188,11,0),(160,4,36),(225,17,1),(60,1,0),(88,7,1),(81,126,206),(230,183,74),(196,113,149),(174,18,59),(171,141,72),(252,90,81),(236,125,90),(249,14,94),(237,201,21),(253,0,55),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(119,3,4),(214,9,6),(244,4,2),(132,13,12),(202,16,3),(161,25,10),(228,40,26),(30,3,0),(97,0,14),(81,222,167),(230,64,255),(196,0,42),(174,17,72),(171,214,190),(252,274,270),(236,128,116),(249,40,119),(237,101,191),(253,0,56),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(120,8,6),(211,0,22),(242,8,6),(148,13,11),(178,16,4),(162,2,36),(223,41,25),(22,0,1),(102,7,3),(81,229,189),(230,187,83),(196,121,5),(174,53,100),(171,94,76),(252,99,93),(236,100,86),(249,46,124),(237,105,196),(253,0,57),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(123,1,11),(216,25,28),(239,19,20),(145,11,13),(173,14,1),(167,41,25),(232,19,3),(39,8,5),(86,8,12),(81,14,60),(230,212,111),(196,63,127),(174,142,47),(171,286,301),(252,65,71),(236,66,75),(249,39,121),(237,189,11),(253,0,58),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(122,13,7),(219,20,24),(248,27,30),(133,9,11),(192,3,11),(165,10,46),(231,22,6),(47,3,0),(104,4,9),(81,70,138),(230,247,157),(196,47,118),(174,16,88),(171,300,20),(252,178,179),(236,130,142),(249,60,20),(237,3,93),(253,0,59),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(117,3,6),(213,8,10),(243,27,0),(143,17,21),(199,3,14),(166,32,19),(227,17,3),(67,8,9),(106,3,7),(81,82,154),(230,68,265),(196,8,68),(174,52,115),(171,172,194),(252,281,286),(236,101,113),(249,65,24),(237,9,98),(253,0,60),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(116,5,0),(218,12,0),(240,14,23),(149,2,3),(208,5,0),(164,42,38),(226,15,12),(59,1,3),(108,4,5),(82,65,11),(230,5,293),(205,63,41),(179,29,6),(171,255,79),(252,125,234),(234,59,60),(251,33,52),(237,164,25),(253,0,83),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(119,2,7),(214,12,7),(244,9,17),(140,1,3),(186,4,1),(161,27,24),(228,17,15),(76,0,2),(98,2,5),(81,179,97),(230,207,192),(197,17,2),(175,23,7),(171,211,82),(252,77,206),(235,8,22),(250,8,26),(237,10,136),(253,0,84),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(123,10,8),(216,10,6),(239,27,34),(145,19,2),(173,17,12),(167,14,11),(232,34,31),(15,1,3),(86,5,14),(81,180,122),(230,235,223),(196,24,154),(174,80,42),(171,96,278),(252,24,164),(236,44,69),(249,112,38),(237,120,233),(253,0,85),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(125,3,13),(220,27,30),(241,35,8),(139,5,9),(198,0,10),(169,37,34),(233,47,45),(13,2,1),(113,3,6),(82,7,16),(230,251,244),(205,47,39),(179,54,42),(171,97,12),(252,199,29),(234,27,45),(251,54,23),(237,68,197),(253,0,86),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(122,12,10),(219,23,25),(248,2,19),(129,6,2),(207,9,7),(165,13,11),(231,44,42),(21,0,2),(89,7,4),(81,27,65),(230,90,79),(197,42,32),(175,22,14),(171,298,203),(252,255,109),(235,10,28),(250,14,43),(237,176,42),(253,0,87),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(125,7,13),(220,18,21),(241,12,27),(155,14,5),(195,0,18),(169,41,39),(233,14,12),(20,1,0),(96,13,3),(81,29,81),(230,123,108),(196,77,49),(174,79,57),(171,174,95),(252,216,54),(236,46,94),(249,6,62),(237,24,152),(253,0,88),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(123,6,8),(216,4,13),(239,9,28),(145,0,15),(173,15,13),(167,1,0),(232,43,42),(52,0,1),(86,9,4),(81,116,33),(230,262,257),(196,14,6),(174,2,156),(171,173,140),(252,248,110),(236,154,54),(249,99,29),(237,84,209),(253,0,89),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(120,7,6),(211,13,2),(242,13,1),(148,0,1),(178,8,9),(162,2,3),(223,24,25),(22,7,6),(102,10,11),(81,156,173),(230,113,115),(196,76,79),(174,132,134),(171,230,238),(252,38,195),(236,95,17),(249,97,32),(237,167,39),(253,0,90),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(123,10,8),(216,19,6),(239,18,36),(137,0,1),(193,0,1),(167,4,5),(232,17,18),(37,0,1),(101,1,2),(82,31,39),(230,164,170),(205,11,14),(179,28,30),(171,265,277),(252,263,131),(234,62,35),(251,20,47),(237,38,168),(253,0,91),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(117,1,6),(213,19,14),(243,6,21),(143,19,2),(199,18,21),(166,32,33),(227,2,3),(67,1,0),(106,10,19),(81,8,143),(230,286,294),(196,133,148),(174,131,144),(171,11,65),(252,229,91),(236,97,38),(249,114,58),(237,72,203),(253,0,92),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_4 : List ℕ := [1648605, 1649319, 1649865, 1657343, 1657929, 1659023, 1818705, 1819575, 1828155, 1829025, 1829415, 1838319, 1838895, 1846425, 1855793, 1857473, 1988805, 1989519, 1997543, 1997625, 2007075, 2007579, 2008995, 2018123, 2025893, 2027319, 2035343, 2035929, 2036055, 2037345]
private def rows_ok_4 : PLift (checkRows orbitTable list_4 [
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(125,6,1),(220,29,23),(241,15,37),(155,17,1),(195,16,19),(169,33,35),(233,17,18),(44,9,2),(96,5,16),(81,31,169),(230,42,55),(196,56,71),(174,149,5),(171,283,30),(252,305,175),(236,107,51),(249,86,26),(237,97,224),(253,0,93),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(123,12,11),(216,9,1),(239,30,11),(147,9,11),(190,14,0),(167,27,28),(232,6,8),(29,0,4),(110,1,5),(81,107,6),(230,107,118),(197,72,5),(175,13,20),(171,75,133),(252,224,87),(235,63,45),(250,51,20),(237,94,221),(253,0,94),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(116,4,3),(218,6,1),(240,19,7),(130,5,0),(176,0,1),(164,28,30),(226,40,42),(61,5,0),(92,0,6),(81,75,228),(230,160,169),(196,73,96),(174,31,58),(171,199,272),(252,157,5),(236,135,73),(249,17,91),(237,157,28),(253,0,95),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(124,8,5),(217,4,3),(245,22,10),(138,0,3),(194,2,4),(168,42,44),(224,3,5),(62,1,0),(105,0,3),(82,47,46),(230,95,102),(205,3,13),(179,52,64),(171,102,198),(252,52,219),(234,30,16),(251,38,17),(237,202,79),(253,0,96),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(120,7,6),(211,1,2),(242,20,12),(152,3,0),(180,0,2),(162,17,20),(223,1,3),(17,4,0),(114,5,3),(81,175,182),(230,229,237),(197,63,4),(175,21,32),(171,305,101),(252,128,283),(235,13,67),(250,5,34),(237,50,185),(253,0,97),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(126,3,2),(212,3,4),(246,21,13),(141,4,0),(200,0,4),(160,8,10),(225,24,27),(19,0,1),(83,1,6),(82,20,27),(230,232,243),(205,55,5),(179,27,43),(171,110,218),(252,41,213),(234,64,49),(251,37,16),(237,103,228),(253,0,98),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(120,1,6),(211,10,9),(242,19,18),(148,5,4),(178,6,2),(162,22,37),(223,40,11),(22,4,2),(102,5,4),(81,71,67),(230,72,175),(196,19,131),(174,139,94),(171,153,151),(252,97,96),(236,137,136),(249,116,37),(237,178,91),(253,0,118),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(117,7,4),(213,1,2),(243,26,28),(143,4,5),(199,19,9),(166,43,14),(227,23,37),(16,0,1),(106,12,14),(81,105,112),(230,54,161),(196,81,25),(174,154,106),(171,200,204),(252,134,135),(236,15,18),(249,52,95),(237,220,144),(253,0,119),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(117,9,6),(213,15,22),(243,11,14),(143,3,7),(199,15,8),(166,4,20),(227,16,32),(67,16,12),(106,2,8),(81,172,37),(230,252,59),(196,67,27),(174,138,105),(171,229,284),(252,280,289),(236,140,157),(249,13,61),(237,80,240),(253,0,120),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(121,3,5),(215,5,10),(247,18,19),(154,4,1),(206,7,4),(163,24,39),(229,2,17),(40,0,1),(90,5,1),(81,207,74),(230,241,35),(196,137,97),(174,151,120),(171,291,31),(252,10,17),(236,19,39),(249,75,120),(237,129,47),(253,0,121),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(122,8,10),(219,26,7),(248,28,31),(133,2,6),(192,16,13),(165,2,18),(231,0,16),(33,2,6),(104,6,13),(81,219,93),(230,58,172),(196,91,44),(174,19,140),(171,158,208),(252,138,146),(236,159,16),(249,79,125),(237,137,52),(253,0,122),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(117,10,6),(213,7,18),(243,12,17),(136,2,0),(184,2,0),(166,21,36),(227,34,7),(70,0,1),(94,2,0),(81,95,80),(230,202,298),(197,26,10),(175,6,71),(171,107,197),(252,94,121),(235,6,27),(250,23,54),(237,229,159),(253,0,123),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(126,6,2),(212,10,19),(246,5,9),(127,11,3),(188,7,4),(160,16,33),(225,19,37),(24,1,0),(88,3,10),(81,69,64),(230,163,267),(196,141,114),(174,63,34),(171,134,231),(252,45,62),(236,78,129),(249,33,88),(237,143,57),(253,0,124),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(120,10,6),(211,4,19),(242,17,22),(148,7,3),(178,13,11),(162,2,24),(223,8,25),(22,3,5),(102,9,6),(81,94,187),(230,266,88),(196,86,69),(174,121,109),(171,116,260),(252,285,3),(236,131,24),(249,97,22),(237,115,39),(253,0,125),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(122,6,7),(219,11,9),(248,3,16),(134,6,7),(191,7,8),(165,20,40),(231,8,27),(78,0,1),(91,1,2),(82,4,64),(230,62,188),(205,48,49),(179,45,46),(171,209,92),(252,119,149),(234,41,9),(251,30,1),(237,234,172),(253,0,126),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(125,11,13),(220,12,11),(241,7,21),(139,2,4),(198,4,5),(169,30,0),(233,31,0),(69,4,0),(113,7,8),(82,43,33),(230,206,6),(205,37,40),(179,21,23),(171,219,109),(252,108,144),(234,10,44),(251,28,0),(237,151,74),(253,0,127),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(122,12,10),(219,19,25),(248,7,21),(133,17,12),(192,2,8),(165,17,0),(231,17,1),(33,0,7),(104,5,0),(81,118,213),(230,93,273),(196,147,17),(174,129,164),(171,36,279),(252,188,20),(236,161,48),(249,23,44),(237,239,207),(253,0,151),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(119,5,7),(214,0,3),(244,11,21),(140,5,4),(186,0,3),(161,2,31),(228,10,38),(56,1,3),(98,6,4),(81,193,47),(230,154,31),(197,36,51),(175,2,18),(171,130,77),(252,118,242),(235,19,44),(250,19,27),(237,237,205),(253,0,152),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(120,2,3),(211,21,7),(242,10,23),(128,3,2),(185,8,2),(162,25,6),(223,4,34),(27,0,3),(115,0,5),(82,1,63),(230,133,14),(205,35,59),(179,41,62),(171,162,146),(252,228,80),(234,48,14),(251,14,24),(237,96,53),(253,0,153),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(126,1,5),(212,17,6),(246,17,6),(127,9,7),(188,1,6),(160,42,25),(225,28,10),(48,5,0),(88,11,9),(81,192,151),(230,226,125),(196,105,157),(174,111,153),(171,144,126),(252,298,156),(236,150,59),(249,84,103),(237,126,86),(253,0,154),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(119,9,7),(214,1,17),(244,8,22),(132,7,11),(202,4,7),(161,15,0),(228,5,34),(80,8,2),(97,6,7),(81,41,119),(230,105,300),(196,160,58),(174,110,0),(171,221,254),(252,191,36),(236,152,81),(249,105,129),(237,32,236),(253,0,155),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(125,6,1),(220,2,23),(241,11,34),(135,3,5),(209,5,0),(169,29,12),(233,28,10),(73,0,3),(93,1,3),(81,110,191),(230,152,44),(197,53,7),(175,12,38),(171,129,164),(252,190,35),(235,36,3),(250,45,1),(237,104,62),(253,0,156),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(117,2,4),(213,20,12),(243,13,3),(143,10,16),(199,1,12),(166,8,38),(227,42,28),(50,1,0),(106,5,11),(81,113,209),(230,182,85),(196,100,2),(174,50,118),(171,16,54),(252,148,292),(236,104,40),(249,66,96),(237,214,177),(253,0,157),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(116,10,0),(218,15,13),(240,24,12),(149,1,5),(208,10,4),(164,42,27),(226,26,12),(59,4,2),(108,2,6),(82,28,18),(230,26,245),(205,0,31),(179,14,53),(171,24,106),(252,301,177),(234,19,0),(251,33,48),(237,63,25),(253,0,158),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(123,2,8),(216,22,27),(239,21,8),(137,3,2),(193,4,8),(167,10,45),(232,28,13),(49,1,0),(101,3,0),(82,15,30),(230,84,283),(205,33,8),(179,39,5),(171,90,212),(252,198,67),(234,52,40),(251,44,5),(237,66,29),(253,0,159),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(116,11,3),(218,4,11),(240,2,25),(150,6,1),(203,9,4),(164,15,4),(226,14,0),(46,5,3),(112,6,1),(81,84,164),(230,276,205),(197,55,24),(175,1,41),(171,139,275),(252,250,142),(235,23,7),(250,7,21),(237,122,88),(253,0,160),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(125,11,13),(220,1,11),(241,5,36),(139,3,1),(198,7,1),(169,37,20),(233,8,45),(13,3,0),(113,0,9),(82,40,24),(230,261,191),(205,56,29),(179,38,9),(171,168,40),(252,84,254),(234,53,51),(251,54,18),(237,222,197),(253,0,161),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(122,5,10),(219,28,10),(248,14,6),(129,4,3),(207,1,10),(165,13,1),(231,7,42),(21,3,1),(89,6,5),(81,157,85),(230,101,2),(197,49,23),(175,10,59),(171,66,235),(252,161,27),(235,40,38),(250,14,35),(237,78,42),(253,0,162),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(117,1,6),(213,5,14),(243,15,10),(143,14,11),(199,23,13),(166,4,35),(227,0,32),(67,11,10),(106,1,20),(81,115,45),(230,110,17),(196,78,22),(174,126,73),(171,114,296),(252,222,116),(236,1,164),(249,13,56),(237,30,240),(253,0,163),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(125,0,13),(220,22,3),(241,22,16),(155,10,9),(195,8,3),(169,41,24),(233,25,12),(20,4,3),(96,10,9),(81,162,111),(230,134,48),(196,93,34),(174,49,148),(171,246,123),(252,113,279),(236,111,109),(249,6,54),(237,190,152),(253,0,164),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_5 : List ℕ := [2044793, 2046473, 2046765, 2054243]
private def rows_ok_5 : PLift (checkRows orbitTable list_5 [
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(126,6,2),(212,8,19),(246,22,18),(141,7,1),(200,5,1),(160,13,0),(225,33,21),(34,4,1),(83,3,5),(82,0,13),(230,156,76),(205,10,61),(179,36,17),(171,248,161),(252,267,166),(234,54,58),(251,8,31),(237,132,99),(253,0,165),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(121,7,5),(215,6,1),(247,1,21),(131,3,6),(187,6,3),(163,27,15),(229,8,41),(35,0,2),(85,6,1),(82,37,62),(230,280,217),(205,67,45),(179,13,1),(171,258,178),(252,257,163),(234,22,29),(251,7,29),(237,36,243),(253,0,166),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(124,4,7),(217,18,9),(245,23,18),(151,2,7),(204,4,0),(168,24,14),(224,7,41),(41,6,4),(109,10,3),(81,10,72),(230,100,12),(196,153,110),(174,165,127),(171,120,46),(252,249,154),(236,27,43),(249,102,19),(237,235,213),(253,0,167),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(119,1,4),(214,14,10),(244,13,10),(157,2,0),(182,2,0),(161,33,21),(228,11,0),(42,1,0),(99,0,2),(82,29,3),(230,23,258),(205,28,18),(179,35,24),(171,23,294),(252,172,56),(234,55,3),(251,21,40),(237,37,1),(253,0,168),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 :=
  forall_append (checkRows_sound orbitTable_ok rows_ok_0.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_1.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_2.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_3.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_4.down) (checkRows_sound orbitTable_ok rows_ok_5.down)))))

end A249609CertH3

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 :=
  A249609CertH3.all_rows
