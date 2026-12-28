import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib.Tactic

/-!
# Shared-orbit binary long-division parity certificate for `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H3`

Verifies all 159 column-23 residue rows in `H3` via folded `2^22`-bit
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
private def orb13 : Orbit := (550905634125, 502498008547, [
  (2363461,351474702494,0), (2751541,339232355069,0), (3714480,483260034022,0), (4130280,378325627522,1), (4206841,155597143694,1), (4365900,502498008547,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (550905634125, 461045000797, [
  (220201,240551615219,0), (1787940,9827052847,1), (1966561,460913868869,1), (1995840,508265483722,1), (3130801,424186826594,0), (4365900,461045000797,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (550905634125, 98768448082, [
  (55440,268412405257,0), (91681,469767930239,1), (263340,215945202007,1), (415800,544739675707,0), (1546981,286132718864,1), (2226121,310617413714,1),
  (3002281,102497507489,1), (3681421,126982202339,1), (3742200,256170057832,0), (3950100,203702854582,0), (4365900,98768448082,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (550905634125, 359215823189, [
  (626519,253464897682,0), (834419,200997694432,1), (2910600,542851034564,1), (4365900,359215823189,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (550905634125, 549094660957, [
  (55440,167832984007,1), (263340,115365780757,0), (1263481,419685599864,1), (1942621,444170294714,1), (2718781,236050388489,1), (3397921,260535083339,1),
  (3950100,103123433332,0), (4365900,549094660957,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (550905634125, 25131715297, [
  (1683061,43561115744,0), (4365900,25131715297,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (550905634125, 410782074464, [
  (533279,290802559582,1), (776160,202662168239,0), (1004519,355512110257,1), (1364879,80933746582,1), (1628219,198110500507,0), (2231460,19026956864,0),
  (4365900,410782074464,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (550905634125, 136669986757, [
  (736981,424031368214,1), (4365900,136669986757,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (550905634125, 117757160744, [
  (388080,105514813319,0), (1455300,485027583494,0), (1843380,472785236069,0), (2493839,189768591547,1), (2674019,511567438147,0), (2881919,459100234897,0),
  (2909639,84834185047,1), (3089819,406633031647,0), (3297719,354165828397,1), (3298680,289150024694,0), (4365900,117757160744,1)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (550905634125, 410979414457, [
  (887040,370754558632,1), (1073221,510946735214,0), (3304681,119191617614,1), (4365900,410979414457,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (550905634125, 425992263689, [
  (2535419,547633782307,1), (4365900,425992263689,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (550905634125, 359914825882, [
  (623581,257090266964,1), (3534181,440725478339,0), (3534300,18878004757,0), (4365900,359914825882,1)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (550905634125, 278575727272, [
  (95461,305844134819,1), (443520,350280905047,1), (1162681,134451270869,0), (4365900,278575727272,1)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (550905634125, 157081064594, [
  (291060,10172895494,1), (1499699,452335030297,1), (1707599,399867827047,1), (1746360,377443318244,1), (3703439,447088309972,0), (4365900,157081064594,0)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (550905634125, 365251871827, [
  (2562721,542522452079,0), (4365900,365251871827,1)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (550905634125, 358191923932, [
  (207900,305724720682,1), (2624281,125498281439,0), (4079581,492768704189,1), (4365900,358191923932,0)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (550905634125, 290633945594, [
  (743699,111090828922,0), (951599,58623625672,1), (1455300,106998734219,1), (1746360,510996199244,1), (2910600,474269156969,0), (2947439,105844108597,1),
  (3155339,53376905347,1), (3201660,327360987869,0), (3363239,909702097,1), (3571139,499348132972,1), (4365900,290633945594,1)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (550905634125, 176703635797, [
  (19861,451639363244,1), (180180,498502482397,0), (388080,446035279147,1), (1863241,255761804444,1), (2930461,84368940494,0), (3318541,72126593069,1),
  (3950100,281638042297,1), (4365900,176703635797,0)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (550905634125, 495407908222, [
  (207900,442940704972,0), (813661,440880936719,1), (2162160,500654628547,0), (2785860,343253018797,0), (3724261,73610513969,1), (4015321,477607978994,0),
  (4365900,495407908222,1)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (550905634125, 8310928079, [
  (1455300,375581350829,1), (1916579,21622797577,0), (2332379,467594025202,0), (2748179,362659618702,0), (2910600,191946139454,1), (4365900,8310928079,0)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (550905634125, 210502216994, [
  (407279,179878857847,0), (2910600,394137428369,1), (3193139,27723968422,1), (3608939,473695196047,0), (4074840,357410386094,1), (4365900,210502216994,0)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (550905634125, 209707664932, [
  (415800,104773258432,1), (885481,442686373814,0), (2340781,259051162439,0), (3742200,367109274682,1), (4365900,209707664932,1)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (550905634125, 50980720244, [
  (377039,498972544297,1), (557219,269865756772,1), (584939,446505341047,0), (765119,217398553522,1), (792839,394038137797,0), (1455300,418251142994,1),
  (1843380,406008795569,1), (2910600,234615931619,1), (3298680,222373584194,1), (4365900,50980720244,0)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (550905634125, 92110061189, [
  (1514819,39448479682,0), (4365900,92110061189,1)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (550905634125, 307172597339, [
  (340319,153675167257,0), (4365900,307172597339,1)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (550905634125, 172291253819, [
  (244739,269658376522,1), (452639,217191173272,0), (868439,112256766772,0), (1455300,539561676569,0), (4365900,172291253819,0)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (550905634125, 75087368579, [
  (291179,129875288077,0), (499079,77408084827,1), (2910600,258722579954,1), (4365900,75087368579,1)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (550905634125, 277229193464, [
  (457679,267057520957,1), (513119,436701478132,1), (721019,384234274882,1), (776160,69109287239,1), (873479,162123114457,0), (1081379,109655911207,0),
  (2231460,436379709989,0), (2910600,460864404839,0), (4365900,277229193464,1)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (550905634125, 506173456319, [
  (2124659,337423329547,0), (2512739,55849338772,0), (2910600,138903033569,1), (2928539,501820566397,1), (3977820,518415803744,1), (4365900,506173456319,1)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (550905634125, 141863809079, [
  (2200079,376139334952,1), (2615879,271204928452,0), (2910600,325499020454,0), (4365900,141863809079,0)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (550905634125, 143034914557, [
  (207900,90567711307,0), (831600,484071735682,1), (1320181,42027730814,0), (2775481,409298153564,0), (4365900,143034914557,1)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (550905634125, 239067694319, [
  (2361539,343693125772,0), (2910600,422702905694,0), (3193139,133824312772,1), (4365900,239067694319,0)
])

set_option maxRecDepth 4096 in
private def orb45 : Orbit := (550905634125, 269438608739, [
  (679140,293923303589,1), (1455300,85803397364,1), (1873919,77408282332,1), (1929359,247052239507,1), (2289719,523379509957,0), (2497619,470912306707,0),
  (2705519,418445103457,1), (2760959,37183426507,0), (2910600,453073820114,0), (3589740,477558514964,1), (4365900,269438608739,1)
])

set_option maxRecDepth 4096 in
private def orb46 : Orbit := (550905634125, 379759469932, [
  (299581,192274721939,0), (4365900,379759469932,1)
])

set_option maxRecDepth 4096 in
private def orb47 : Orbit := (550905634125, 236701046347, [
  (623700,79299436597,1), (1388221,160419886619,0), (2370060,189480563422,0), (2993760,32078953672,0), (4007761,490963267094,1), (4365900,236701046347,1)
])

set_option maxRecDepth 4096 in
private def orb48 : Orbit := (550905634125, 6380349202, [
  (1258621,459051901454,1), (4365900,6380349202,0)
])

set_option maxRecDepth 4096 in
private def orb49 : Orbit := (550905634125, 541516064932, [
  (415800,436581658432,0), (623700,384114455182,0), (1055581,325827602939,0), (2510881,142192391564,0), (4365900,541516064932,0)
])

set_option maxRecDepth 4096 in
private def orb50 : Orbit := (550905634125, 108475588829, [
  (725879,396151529077,0), (1455300,475746011579,1), (1557479,186282716077,1), (4365900,108475588829,1)
])

set_option maxRecDepth 4096 in
private def orb51 : Orbit := (550905634125, 336215049239, [
  (2910600,519850260614,0), (3574919,424044370207,0), (3782819,371577166957,1), (4365900,336215049239,0)
])

set_option maxRecDepth 4096 in
private def orb52 : Orbit := (550905634125, 108804171314, [
  (1628219,414391971682,0), (4365900,108804171314,1)
])

set_option maxRecDepth 4096 in
private def orb53 : Orbit := (550905634125, 91078634797, [
  (207900,38611431547,0), (983761,360749208119,1), (3894361,544384419494,1), (3950100,196013041297,1), (4365900,91078634797,0)
])

set_option maxRecDepth 4096 in
private def orb54 : Orbit := (550905634125, 427476184589, [
  (1741619,141910452757,1), (2157419,36976046257,0), (2910600,60205761839,0), (4365900,427476184589,1)
])

set_option maxRecDepth 4096 in
private def orb55 : Orbit := (550905634125, 25333620689, [
  (2932319,534568826557,1), (4365900,25333620689,1)
])

set_option maxRecDepth 4096 in
private def orb56 : Orbit := (550905634125, 242028469829, [
  (1009379,247667270077,0), (1217279,195200066827,0), (1455300,58393258454,0), (4365900,242028469829,1)
])

set_option maxRecDepth 4096 in
private def orb57 : Orbit := (550905634125, 323866707464, [
  (453719,265142051632,0), (1077419,107740441882,0), (4365900,323866707464,1)
])

set_option maxRecDepth 4096 in
private def orb58 : Orbit := (550905634125, 384862922744, [
  (1455300,201227711369,1), (1813439,183650874172,1), (2229239,78716467672,0), (4365900,384862922744,1)
])

set_option maxRecDepth 4096 in
private def orb59 : Orbit := (550905634125, 207163394969, [
  (301439,336658326847,0), (4365900,207163394969,1)
])

set_option maxRecDepth 4096 in
private def orb60 : Orbit := (550905634125, 392275460954, [
  (782579,128527316452,0), (4365900,392275460954,1)
])

set_option maxRecDepth 4096 in
private def orb61 : Orbit := (550905634125, 10123431464, [
  (777719,308229413257,1), (1138079,33651049582,1), (1193519,203295006757,1), (2025119,544331827882,1), (2231460,169273947989,1), (2910600,193758642839,0),
  (4365900,10123431464,1)
])

set_option maxRecDepth 4096 in
private def orb62 : Orbit := (550905634125, 156925606214, [
  (567119,416529634132,0), (4365900,156925606214,1)
])

set_option maxRecDepth 4096 in
private def orb63 : Orbit := (550905634125, 354580588897, [
  (152161,22044262694,1), (443520,426285766672,0), (1219381,401557032869,0), (3562020,190183352047,1), (4365900,354580588897,0)
])

set_option maxRecDepth 4096 in
private def orb64 : Orbit := (550905634125, 9889266922, [
  (492361,494302089119,1), (748440,371912969347,0), (3111901,273939835469,1), (4365900,9889266922,0)
])

set_option maxRecDepth 4096 in
private def orb65 : Orbit := (550905634125, 158557919204, [
  (2105579,396358909327,0), (2729279,238957299577,1), (2910600,342193130579,0), (2937179,186490096327,1), (4365900,158557919204,0)
])

set_option maxRecDepth 4096 in
private def orb66 : Orbit := (550905634125, 479007049132, [
  (356281,210452752964,1), (2587741,369603269489,0), (2855160,125727880582,0), (3266881,394087964339,1), (3686760,466764701707,0), (4043041,185968058114,1),
  (4158000,531474252382,1), (4365900,479007049132,0)
])

set_option maxRecDepth 4096 in
private def orb67 : Orbit := (550905634125, 474541263577, [
  (1655521,308804910329,0), (4365900,474541263577,0)
])

set_option maxRecDepth 4096 in
private def orb68 : Orbit := (550905634125, 225334359704, [
  (64379,34687753327,0), (272279,533126184202,0), (2910600,408969571079,0), (4365900,225334359704,0)
])

set_option maxRecDepth 4096 in
private def orb69 : Orbit := (550905634125, 160370422589, [
  (776160,503156150489,0), (1174619,31687849882,1), (1950779,203080713832,1), (4365900,160370422589,1)
])

set_option maxRecDepth 4096 in
private def orb70 : Orbit := (550905634125, 342521713064, [
  (721019,233245323307,0), (4365900,342521713064,1)
])

set_option maxRecDepth 4096 in
private def orb71 : Orbit := (550905634125, 264727291132, [
  (850381,407337258089,1), (4365900,264727291132,0)
])

set_option maxRecDepth 4096 in
private def orb72 : Orbit := (550905634125, 88820703194, [
  (1455300,456091125944,1), (1756739,2034163897,1), (2408159,21272138422,1), (2796239,290603781772,1), (3977820,101063050619,0), (4365900,88820703194,0)
])

set_option maxRecDepth 4096 in
private def orb73 : Orbit := (550905634125, 76949335994, [
  (955379,190351560472,1), (1164240,40222293719,0), (2909639,248065484047,1), (4365900,76949335994,1)
])

set_option maxRecDepth 4096 in
private def orb74 : Orbit := (550905634125, 106843275839, [
  (1455300,474113698589,0), (2513819,127752636007,1), (2910600,290478487214,1), (2929619,22818229507,1), (3345419,468789457132,1), (4365900,106843275839,0)
])

set_option maxRecDepth 4096 in
private def orb75 : Orbit := (8263584511875, 1409019439747, [
  (850500,2990812296622,0), (1324739,1882616554586,0), (1344719,5719325971511,1), (1562760,4053165028447,0), (1719900,5645694257122,1), (1891739,5763219482711,1),
  (1911719,2773489520261,1), (2413260,7431389300947,0), (2570400,4712483132122,1), (2774819,5179584307511,0), (3376019,8234645961386,1), (3685500,8023930964122,0),
  (3987900,1121175652747,1), (4159739,1884171906461,0), (4443239,1489112530211,1), (4726739,375480587711,1), (5248260,1685919474697,0), (5893319,4786080283136,0),
  (5927519,2882680159511,0), (6176819,3313162057511,0), (6296519,783053880761,1), (7298219,2453087034011,1), (7581719,4932317922761,1), (8221500,5442046851622,1),
  (8290800,2670029613247,0), (8366760,898911425947,0), (8444819,511973330636,0), (8478900,3409567335247,1), (9045900,1829329830247,0), (9072000,556686612247,1),
  (9131519,784609232636,0), (9295319,2919658033136,1), (9374400,839656963372,1), (9784260,5930474741572,0), (10113239,4007227215836,0), (10396739,1097163857711,1),
  (10983719,3784468239011,0), (11683019,1540510243886,0), (11846819,7268421875636,0), (12164400,1042321781497,0), (12533519,8259630343886,0), (13535219,1666078985261,1),
  (13581900,6073885097122,1), (13626900,4077899567122,1), (13818719,4145309874011,1), (14102219,3390964214636,0), (14681819,7988549793761,1), (14965319,6874917851261,1),
  (15283019,1702168086386,0), (15327900,5085767582122,0), (15592500,5737563707872,1), (15894900,6739106625247,1), (16350239,3220219167086,0), (16633739,310155808961,0),
  (16745400,3290891518372,0), (16937219,3751805849636,1), (17362800,3254841918247,0), (17860500,2650190235997,1), (18005760,3496349057197,1), (19423260,2779331842822,1),
  (19488719,5585565710261,0), (19580400,5449719920872,1), (20351819,2243079967511,1), (20953019,1345992507011,0), (21038519,359998170761,1), (21322019,2120656493261,0),
  (21803400,3639759412747,1), (22323719,1275685664636,0), (24037319,6808037720636,1), (24440519,1727152468886,1), (24664500,4885230880372,0), (24733800,2113213641997,1),
  (24966900,5168201231497,0), (25158719,2355099865886,1), (25231500,7257142489747,0), (26227260,702937089697,0), (26384400,499034902747,1), (26872319,6809593072511,0),
  (27001800,6211565832622,1), (27644760,7890218104072,1), (28277219,1961595841511,1), (28350000,6470134440997,0), (28540739,8149129258961,1), (29062260,6454628323447,1),
  (29458019,3147089978261,0), (29543519,7909676172011,1), (29767500,2878826961622,1), (29827019,2125322548886,0), (30687300,3844320278872,0), (31185000,1802523464122,1),
  (31375739,1683531514586,1), (31395719,1568091817136,1), (31487400,2804066381497,0), (31962719,4011549612761,1), (32035500,3384316320997,0), (32180760,5667620274697,1),
  (32292900,1351836804622,1), (32542319,7171990059386,1), (32662019,7516172147636,0), (32860019,6310675692011,1), (32945519,1731818524511,1), (34210739,2044373149586,1),
  (34303500,1015515415372,0), (34372800,6507082688872,0), (34448760,5454537067822,1), (34494239,1290027490211,0), (35015760,7107876110947,0), (35497019,3565578385136,1),
  (36023400,5252190232747,0), (36571500,6191726455372,0), (37632719,781083768386,1), (38058300,4858409701372,0), (38615519,3172074360761,0), (38813400,7251286466497,0),
  (38839500,7056502097872,0), (39475800,3063533637622,1), (39708900,7914952642747,1), (39880739,3484628985836,0), (40969260,6323978765947,0), (41176800,4071401652622,1),
  (41365019,7393200597011,1), (41674500,233173422247,1), (41931900,6464278417747,1), (41932019,1573073880761,0), (41976900,4827579170872,1), (42827400,7127944593997,1),
  (42999239,3091124961461,0), (43237260,3955177860322,0), (43349400,1435825805872,0), (44011800,8026661470747,1), (44244900,5692354813372,0), (44732819,7789464753761,1),
  (44793000,7709749885372,0), (45505260,867804388447,1), (45617400,5174891713372,0), (46279800,8172864546997,0), (46355760,3168169811572,0), (46401239,6254710675211,1),
  (46421219,3983553279011,0), (47318519,1611957677636,1), (47567819,8150306388761,1), (47628000,7712860589122,0), (48547800,3648345942622,0), (49045500,3043694260372,1),
  (49347900,1170946912747,0), (49965300,2572042445122,1), (50119319,1720481737511,1), (50522519,7418184979511,1), (51048900,2897387493997,1), (51458760,7988205272197,1),
  (52164000,2256686211622,1), (52233300,7748253485122,1), (53357519,2030446084511,0), (53521319,4884067451261,1), (53555519,824949628886,1), (54501300,349444615747,1),
  (54906239,7337235580211,1), (54926219,4347505617761,0), (55209719,6108163940261,1), (55994760,4687748593447,1), (56639819,4490563426886,1), (56769300,136361408872,0),
  (57336300,1789700451997,1), (57741239,1949496685211,0), (58024739,6943731555836,1), (58328219,5714659915886,0), (59311019,2357069978261,1), (59594519,1243438035761,1),
  (59792519,37941580136,0), (60161519,4764754680761,1), (60952500,3272330985997,0), (61426739,5077309305836,0), (61730219,2411092533386,0), (62309819,4493674130636,0),
  (62627400,163547972122,1), (62876819,3703555378136,0), (62996519,5844168882011,0), (63289800,1005803106997,0), (63365760,6061124299072,1), (64140300,7976890210747,1),
  (64565219,4927651867136,0), (65488500,1409019439747,1)
])

set_option maxRecDepth 4096 in
private def orb76 : Orbit := (8263584511875, 2750087606647, [
  (698339,4611118174661,1), (718200,5443127533147,0), (981839,2419627382786,1), (1537200,5955011116897,1), (1668539,7243222871036,1), (2607239,4729532297411,0),
  (2835000,3112484593522,1), (2859239,6733689596786,1), (3805200,2867637645022,0), (3816839,4217614150286,0), (5127239,7525363701161,1), (5725739,4336028273036,1),
  (5953500,2325476544772,1), (6671700,347794790647,0), (6935339,3824110125911,0), (7037100,5644873953022,1), (8189039,4264724030411,0), (8221500,3190252187272,0),
  (8844239,3942524248661,0), (9203339,6412215645911,1), (9639000,5347525237897,0), (9758700,1724454016897,0), (9770339,4184951760911,1), (11176200,7474589898772,0),
  (11364239,6738355652411,0), (11395739,7932001808036,1), (11573100,8092997804272,1), (11647739,5984009993036,0), (13575539,3944321544161,0), (13841100,3568479199897,0),
  (13859039,6423552432911,1), (14326200,3446055725647,1), (15156839,1708831575911,1), (15440339,5625207597161,1), (15592500,7078631874772,1), (15712200,3096274370647,0),
  (15743700,2369752228147,1), (16562700,6833784926272,1), (17317739,3472116714911,0), (17526600,7668386742397,0), (17980200,3601763730022,0), (19529039,7863808269161,0),
  (20152739,7785107464286,1), (20184239,1793027957411,1), (20279700,147154398772,1), (20846700,7189787688772,1), (21697200,2304427449397,0), (22647539,7470304244786,0),
  (22931039,2763809471036,0), (23114700,1587410235022,1), (23814000,7518796455397,1), (25231500,1412484994147,0), (26082000,7305713248522,0), (26137739,7508946098036,1),
  (26201700,1167638045647,0), (26649000,695467779772,1), (26673239,2291604641786,1), (26704739,6359541062411,1), (27165600,4157957560522,1), (28016100,3224746435522,1),
  (28317539,4239838400411,1), (29508239,6604595391161,1), (30182339,4483579320911,1), (30749339,8004895965911,1), (31336200,6698296496272,1), (31719539,2373416150411,1),
  (32035500,2210380506022,0), (32059739,3767633571161,0), (32155200,2898744682522,1), (32186700,16504841272,0), (32941739,5572533013661,1), (33572700,7930307998147,0),
  (33584339,820725655286,0), (34271039,6722179992911,1), (34423200,6637810590022,1), (34990200,3261141669397,1), (35178239,3374129546786,0), (35721000,7388146897897,0),
  (36419339,3696571272161,0), (36702839,427221630911,0), (36804600,6755395191772,0), (37389539,6328675968536,1), (37989000,5019345992272,0), (38328239,8126420792411,1),
  (38556000,4157681053522,0), (38895239,7695588323036,0), (39072600,2590162870522,1), (39537839,3303067247786,0), (40508039,5935171944161,0), (42758100,222917316772,1),
  (43211700,4779165099397,0), (43343039,6655299862286,1), (43626539,5541667919786,1), (43942500,4954021213522,1), (44565239,7339412743661,0), (45511200,3839559750022,0),
  (46443600,2885679726772,1), (46461539,6261795837911,0), (46777500,7472135899147,1), (46801739,6578154409286,1), (46928700,2763256252522,1), (47085239,6183095033036,0),
  (47368739,5069463090536,1), (48609839,3236187117161,1), (50487239,4675959066161,0), (51433200,1626466848772,0), (51444839,3237742469036,1), (51464700,540658423147,1),
  (52283700,3208259705647,0), (52850700,190877068147,1), (52882200,2697931473772,0), (53247600,449998690522,1), (53581500,1084305748522,1), (54563339,2844238444661,1),
  (54665100,6918707138647,0), (55905239,4830630169286,1), (56188739,483421678661,0), (56472239,4040511416786,0), (56933100,1316329684897,0), (57398339,5360797778411,1),
  (58350600,4551461584897,1), (58708739,6153543347411,0), (58992239,7914201669911,1), (59535000,1018980969772,0), (60233339,3206635431536,1), (60253200,1197016914397,1),
  (60618600,26942980522,0), (60952500,301963755397,1), (61803000,5117333160397,1), (61922700,57116806897,0), (62110739,7520697645536,1), (62709239,3253503368036,0),
  (62784839,5758967858411,0), (63068339,5004622199036,1), (63220500,2603884530397,1), (65488500,2750087606647,1)
])

set_option maxRecDepth 4096 in
private def orb77 : Orbit := (14874452121375, 12272732884288, [
  (4429199,3137929818269,1), (5613300,12981040128163,1), (7048739,6773907003494,0), (19209960,1144439074963,1), (39356399,6994269257144,0), (46341839,1815756296369,1),
  (70353360,14208772684213,0), (81579960,750935050588,0), (83015399,8096080525394,1), (117879300,12272732884288,1)
])

set_option maxRecDepth 4096 in
private def orb78 : Orbit := (14874452121375, 2236447871519, [
  (2619540,5872425056744,1), (3492720,7084417451819,0), (21618781,10387148699188,1), (34927200,6092787310394,0), (39293100,12152749285769,0), (59290261,927311953213,1),
  (64903561,1635619197088,0), (70516861,2343926440963,1), (74220300,1134636603269,0), (78586200,7194598578644,1), (81205740,10830575763869,0), (95589601,12449109786913,1),
  (101202901,13157417030788,1), (103572961,14778653611213,0), (109186261,612508733713,0), (117879300,2236447871519,1)
])

set_option maxRecDepth 4096 in
private def orb79 : Orbit := (14874452121375, 4940893711769, [
  (6219061,8281948829338,1), (28048561,4425609390463,1), (41912640,3618720189869,1), (42785820,4830712584944,1), (44888461,6550531122088,1), (48131701,5637601785538,0),
  (59358301,7054216273288,1), (63973681,34104478438,0), (69586981,742411722313,0), (74220300,3839082443519,0), (81205740,13535021604119,0), (82078920,14747013999194,0),
  (117879300,4940893711769,1)
])

set_option maxRecDepth 4096 in
private def orb80 : Orbit := (14874452121375, 14381079105254, [
  (873180,718619378954,1), (3293341,7425650891458,1), (4665481,1318468433158,0), (6112260,7990573749404,0), (14519941,8842265379208,1), (20507461,10589423247433,1),
  (26120761,11297730491308,0), (45405360,3032423042279,0), (79459380,5676770086079,0), (84698460,12948724456529,1), (104332741,5300729159833,1), (109946041,6009036403708,0),
  (117879300,14381079105254,1)
])

set_option maxRecDepth 4096 in
private def orb81 : Orbit := (14874452121375, 1282689511349, [
  (578221,5699791567423,0), (11804821,7116406055173,0), (39293100,11198990925599,0), (78586200,6240840218474,0), (107230921,4283177079673,1), (117879300,1282689511349,0)
])

set_option maxRecDepth 4096 in
private def orb82 : Orbit := (14874452121375, 7312483489033, [
  (21455280,2417293425808,0), (71786928,2361243151423,1), (90250319,9873669371504,0), (91123499,11085661766579,1), (96362579,3483164015654,1), (99667260,11294744215708,1),
  (117879300,7312483489033,1)
])

set_option maxRecDepth 4096 in
private def orb83 : Orbit := (14874452121375, 6691581191849, [
  (50331648,10682479972319,1), (90901321,9630476825923,1), (117879300,6691581191849,0)
])

set_option maxRecDepth 4096 in
private def orb84 : Orbit := (14874452121375, 7930474952954, [
  (4971661,2534691385333,1), (6860581,9195028072183,0), (27424861,5367920360833,1), (29313781,12028257047683,0), (33056100,9189687830954,1), (39293100,2972324245829,0),
  (44532180,10244278616279,0), (45636901,1385659634158,0), (55865581,9948307204558,0), (61478881,10656614448433,1), (72349200,4231537123829,1), (77713020,11676633265004,0),
  (83825280,5286127909154,0), (117879300,7930474952954,0)
])

set_option maxRecDepth 4096 in
private def orb85 : Orbit := (14874452121375, 9639771016213, [
  (13846140,3453887753038,1), (28991639,8546821498769,1), (31611179,12182798683994,0), (40914720,14141457055063,0), (41912640,6995423972413,1), (71777459,8436640371944,0),
  (110197379,2266497269744,1), (117879300,9639771016213,0)
])

set_option maxRecDepth 4096 in
private def orb86 : Orbit := (14874452121375, 14613927331033, [
  (36521399,9733438846454,0), (41760479,2130941095529,1), (73489680,6840536403808,1), (74941319,3563295744254,1), (75814499,4775288139329,1), (81053579,12047242509779,1),
  (82827360,1596814204708,0), (90329580,8965458135433,1), (94053960,3013428692458,1), (99667260,3721735936333,1), (100041480,4760586560683,0), (105654780,5468893804558,0),
  (108870599,6034501017329,0), (117879300,14613927331033,1)
])

set_option maxRecDepth 4096 in
private def orb87 : Orbit := (14874452121375, 8494545085349, [
  (14356321,9339314954923,1), (64687969,3837417839488,1), (115019617,5527822721878,1), (117879300,8494545085349,0)
])

set_option maxRecDepth 4096 in
private def orb88 : Orbit := (14874452121375, 5339358271724, [
  (5170921,3751246738423,1), (22010821,5876168470048,1), (27624121,6584475713923,0), (39293100,381207564599,0), (89624748,1667660504819,1), (117879300,5339358271724,1)
])

set_option maxRecDepth 4096 in
private def orb89 : Orbit := (14874452121375, 6518179803088, [
  (11641439,4039411765019,0), (14260979,7675388950244,1), (21829500,2661840364213,1), (25072740,1748911027663,1), (30686040,2457218271538,1), (36299340,3165525515413,1),
  (41912640,3873832759288,1), (46568639,7895751203894,1), (53554079,2717238243119,1), (54427259,3929230638194,0), (63367920,13853094817438,0), (90227639,8997562472144,1),
  (92847179,12633539657369,0), (106652700,5101565315338,1), (117879300,6518179803088,0)
])

set_option maxRecDepth 4096 in
private def orb90 : Orbit := (14874452121375, 12127374238379, [
  (6112260,5736868882529,1), (6355141,2893044457333,1), (24567181,13785235852033,1), (28808341,5726273432833,1), (34795861,7473431301058,0), (40166280,8381215926329,1),
  (45405360,778718175404,1), (51635761,9598353032683,1), (101967409,1546549839298,0), (117879300,12127374238379,0)
])

set_option maxRecDepth 4096 in
private def orb91 : Orbit := (14874452121375, 174868363454, [
  (5363820,7619964504629,0), (6237000,8831956899704,1), (30958081,10312081788808,1), (39293100,10091169777704,0), (42184681,11728696276558,1), (47281201,14543936496658,1),
  (52894501,377791619158,0), (53411281,13145310764308,0), (74349781,10357053677308,1), (78586200,5133019070579,0), (83950020,12578115211754,0), (84823200,13790107606829,0),
  (85576381,11773668165058,1), (117879300,174868363454,1)
])

set_option maxRecDepth 4096 in
private def orb92 : Orbit := (14874452121375, 13903436765849, [
  (3640021,11514630087298,1), (26093221,14347859062798,0), (39293100,8945286058724,0), (89624748,7527293158694,1), (117879300,13903436765849,0)
])

set_option maxRecDepth 4096 in
private def orb93 : Orbit := (14874452121375, 14656865804519, [
  (7858620,10690345238819,1), (44661661,4834355863213,0), (46278540,4520202136619,0), (47151720,5732194531694,1), (50274961,5542663107088,0), (59131501,5338041014413,1),
  (64744801,6046348258288,0), (75971401,7462962746038,1), (78586200,4740564390269,1), (80586781,442850951188,1), (85571640,14436503550869,0), (86200081,1151158195063,1),
  (86444820,774043824569,1), (91813381,1859465438938,0), (97426681,2567772682813,0), (117879300,14656865804519,0)
])

set_option maxRecDepth 4096 in
private def orb94 : Orbit := (14874452121375, 7869507433048, [
  (7076279,4437876324974,1), (57407927,13837666785944,1), (107739575,2473826342639,1), (117879300,7869507433048,0)
])

set_option maxRecDepth 4096 in
private def orb95 : Orbit := (14874452121375, 6278717828413, [
  (2370060,7899954408838,0), (13596660,9316568896588,1), (21455280,1383527765188,0), (22453200,9111946803913,0), (23026799,1585377576644,1), (30012239,11281316737244,1),
  (30885419,12493309132319,0), (62319899,11501678990894,0), (69305339,6323166030119,1), (117879300,6278717828413,0)
])

set_option maxRecDepth 4096 in
private def orb96 : Orbit := (14874452121375, 8738946857579, [
  (5363820,1309590877379,1), (6237000,2521583272454,1), (18200581,1137683218933,0), (34523701,5369537926783,1), (38764861,12185027628958,1), (44752381,13932185497183,1),
  (45530100,12437884686704,1), (50769180,4835386935779,1), (51363601,7494459658408,1), (55978981,474347863558,0), (62590201,8911074146158,0), (78432181,3307576839058,1),
  (83950020,6267741584504,1), (117879300,8738946857579,0)
])

set_option maxRecDepth 4096 in
private def orb97 : Orbit := (14874452121375, 3085653404849, [
  (39293100,13001954819099,1), (41912521,12522498102298,0), (47525821,13230805346173,1), (97857469,4671708585238,0), (117879300,3085653404849,0)
])

set_option maxRecDepth 4096 in
private def orb98 : Orbit := (14874452121375, 1620101325704, [
  (4812901,11951475991408,0), (10426201,12659783235283,1), (20654881,6347978684308,0), (25893961,6017435303833,1), (27266101,14784704966908,0), (38419920,10324410344879,0),
  (77713020,5366259637754,1), (83825280,13850206403279,0), (117879300,1620101325704,1)
])

set_option maxRecDepth 4096 in
private def orb99 : Orbit := (14874452121375, 13088794906063, [
  (1855019,1334965924769,0), (32058180,2920650916213,1), (41148119,11251267339019,0), (43284780,4337265403963,1), (44640839,1224784797944,1), (70727580,1189233208963,1),
  (87567480,3314154940588,0), (101039400,10963873174438,0), (115368419,10149456070769,0), (117879300,13088794906063,0)
])

set_option maxRecDepth 4096 in
private def orb100 : Orbit := (14874452121375, 8905474879408, [
  (4241160,846512460208,0), (18298019,4014036717629,0), (19171199,5226029112704,0), (21455280,4010284816183,1), (24410279,12497983483154,0), (63703379,7539832776029,1),
  (91520399,1527091283579,0), (96884219,8972187424754,1), (97757399,10184179819829,1), (99667260,12887735606083,1), (102996479,2581682068904,0), (110893860,14304350093833,1),
  (112266000,8197167635533,0), (112782780,6090234659308,0), (116507160,138205216333,0), (116881380,1177055840683,0), (117879300,8905474879408,0)
])

set_option maxRecDepth 4096 in
private def orb101 : Orbit := (14874452121375, 2184171458099, [
  (7212121,8633807344423,0), (12825421,9342114588298,1), (63157069,10836501276988,0), (78586200,7142322165224,0), (117879300,2184171458099,0)
])

set_option maxRecDepth 4096 in
private def orb102 : Orbit := (14874452121375, 683895629894, [
  (23852761,3802535429338,1), (43659000,1785706898144,1), (57532561,8052378892588,0), (62522161,2071117722088,1), (73748761,3487732209838,0), (76992001,2574802873288,0),
  (78586200,5642046337019,0), (79362061,4196039453713,0), (85571640,463533376244,1), (117879300,683895629894,1)
])

set_option maxRecDepth 4096 in
private def orb103 : Orbit := (14874452121375, 7420238266933, [
  (5613300,8128545510808,1), (14703239,3112554770879,1), (15576419,4324547165954,0), (20815499,11596501536404,0), (48632519,5583760043954,1), (53996339,13028856185129,1),
  (60108599,6638350829279,0), (73970820,9482199354658,1), (74487600,7375266378433,1), (85197420,10898813842408,0), (89438580,2839851423208,0), (90810720,11607121086283,1),
  (94162619,9282697873079,0), (100665180,4256465910958,0), (117879300,7420238266933,1)
])

set_option maxRecDepth 4096 in
private def orb104 : Orbit := (14874452121375, 10748249952224, [
  (11294521,13871921389048,1), (61626169,1020986664238,0), (111957817,65738007253,0), (117879300,10748249952224,0)
])

set_option maxRecDepth 4096 in
private def orb105 : Orbit := (14874452121375, 770922359083, [
  (5613300,1479229602958,0), (7502220,8139566289808,0), (12015659,5817000611129,1), (18127919,14300947376654,1), (18212040,11663113753783,0), (45944939,8288205884204,1),
  (57421019,9342796669529,0), (107752667,12251917113899,1), (117879300,770922359083,0)
])

set_option maxRecDepth 4096 in
private def orb106 : Orbit := (14874452121375, 4888617298349, [
  (39293100,14804918712599,1), (72020221,10168006433923,1), (83246821,11584620921673,0), (117879300,4888617298349,0)
])

set_option maxRecDepth 4096 in
private def orb107 : Orbit := (14874452121375, 4069461163244, [
  (32307660,4289823416894,0), (43402921,8640301901338,0), (57249061,2454418638163,0), (68475661,3871033125913,1), (73091041,11725373452438,0), (76459021,6200576950213,0),
  (78586200,9027611870369,0), (79459380,10239604265444,0), (115259760,433483978019,1), (117879300,4069461163244,1)
])

set_option maxRecDepth 4096 in
private def orb108 : Orbit := (14874452121375, 4465153249048, [
  (5613300,5173460492923,1), (31570679,2634912431474,1), (70863779,12551213845724,1), (117879300,4465153249048,0)
])

set_option maxRecDepth 4096 in
private def orb109 : Orbit := (14874452121375, 1641218463838, [
  (12378539,3388341470144,1), (16744439,9448303445519,1), (19459440,11038094565913,1), (20237159,14296273025819,0), (27442800,13367638390213,1), (52141320,7559518990438,1),
  (57754620,8267826234313,0), (58657079,8126129923619,0), (59530259,9338122318694,0), (109861907,10504377666014,0), (117879300,1641218463838,0)
])

set_option maxRecDepth 4096 in
private def orb110 : Orbit := (24350029028325, 11555120692177, [
  (97319,252426118976,1), (142560,7579605748777,0), (249480,4597969541227,1), (346799,21123879571826,1), (498960,21990847418602,1), (641520,18015332475202,0),
  (748440,15033696267652,0), (997920,8076545116702,0), (1247400,1119393965752,1), (1496880,18512271843127,0), (1639440,14536756899727,0), (1746360,11555120692177,0)
])

set_option maxRecDepth 4096 in
private def orb111 : Orbit := (24350029028325, 19969698764077, [
  (249480,13012547613127,0), (392040,9037032669727,1), (498960,6055396462177,0), (641520,2079881518777,1), (709679,12186827698076,1), (748440,23448274339552,1),
  (891000,19472759396152,1), (959159,8708252122601,0), (997920,16491123188602,0), (1140480,12515608245202,1), (1247400,9533972037652,0), (1496880,2576820886702,1),
  (1746360,19969698764077,1)
])

set_option maxRecDepth 4096 in
private def orb112 : Orbit := (24350029028325, 3674801545477, [
  (22799,13039284953726,1), (106920,693165337927,0), (249480,21067679422852,1), (356400,18086043215302,0), (855360,4171740913402,0), (1354320,14607467639827,0),
  (1496880,10631952696427,0), (1519679,16517860529201,1), (1603800,7650316488877,0), (1746360,3674801545477,1)
])

set_option maxRecDepth 4096 in
private def orb113 : Orbit := (24350029028325, 14041781719027, [
  (106920,11060145511477,1), (249480,7084630568077,1), (356400,4102994360527,1), (476399,19790196446051,0), (605880,21495872237902,1), (725879,16311620870576,0),
  (855360,14538721086952,0), (997920,10563206143552,1), (1104840,7581569936002,0), (1354320,624418785052,0), (1496880,20998932869977,0), (1603800,18017296662427,0),
  (1746360,14041781719027,0)
])

set_option maxRecDepth 4096 in
private def orb114 : Orbit := (24350029028325, 23735045674402, [
  (106920,20753409466852,1), (356400,13796258315902,0), (385679,18923989879826,0), (498960,9820743372502,0), (605880,6839107164952,1), (635159,15445414304351,1),
  (855360,24231985042327,0), (1104840,17274833891377,0), (1354320,10317682740427,0), (1603800,3360531589477,1), (1746360,23735045674402,1)
])

set_option maxRecDepth 4096 in
private def orb115 : Orbit := (24350029028325, 7994049253252, [
  (249480,1036898102302,0), (641520,14454261036277,1), (891000,7497109885327,0), (891119,12860543916251,1), (997920,4515473677777,1), (1140480,539958734377,1),
  (1140599,9381968340776,0), (1247400,21908351555152,0), (1496880,14951200404202,1), (1746360,7994049253252,0)
])

set_option maxRecDepth 4096 in
private def orb116 : Orbit := (24350029028325, 1655617078177, [
  (249480,19048494955552,0), (301439,19405215749951,1), (498960,12091343804602,0), (550919,15926640174476,1), (641520,8115828861202,1), (748440,5134192653652,1),
  (997920,22527070531027,0), (1746360,1655617078177,0)
])

set_option maxRecDepth 4096 in
private def orb117 : Orbit := (24350029028325, 1916853979102, [
  (249480,19309731856477,1), (641520,8377065762127,1), (748440,5395429554577,1), (997920,22788307431952,0), (1247400,15831156281002,1), (1322039,10358169391601,1),
  (1496880,8874005130052,0), (1571519,6879593816126,0), (1746360,1916853979102,1)
])

set_option maxRecDepth 4096 in
private def orb118 : Orbit := (24350029028325, 17962299420127, [
  (249480,11005148269177,0), (498960,4047997118227,1), (748440,21440874995602,1), (997920,14483723844652,1), (1140480,10508208901252,1), (1231319,24313719625226,0),
  (1389960,3551057750302,0), (1480799,20835144049751,1), (1746360,17962299420127,0)
])

set_option maxRecDepth 4096 in
private def orb119 : Orbit := (24350029028325, 6880355096677, [
  (6599,2259825462926,1), (249480,24273232974052,0), (392040,20297718030652,0), (498960,17316081823102,1), (748440,10358930672152,0), (997920,3401779521202,0),
  (1247400,20794657398577,1), (1496880,13837506247627,0), (1503479,5738401038401,1), (1746360,6880355096677,1)
])

set_option maxRecDepth 4096 in
private def orb120 : Orbit := (24350029028325, 5037947479627, [
  (142560,1062432536227,1), (188039,15940389485051,1), (437519,12461813909576,0), (498960,15473674206052,1), (748440,8516523055102,1), (891000,4541008111702,1),
  (997920,1559371904152,1), (1140480,21933885989077,1), (1247400,18952249781527,0), (1496880,11995098630577,1), (1746360,5037947479627,1)
])

set_option maxRecDepth 4096 in
private def orb121 : Orbit := (193367877577875, 33733807602182, [
  (13909439,92809092273241,1), (17214120,160190260875332,0), (21704760,75476714507882,0), (72036408,120182345449217,1), (90250319,146215458461416,0), (91372979,87284295771016,0),
  (117879300,33733807602182,0)
])

set_option maxRecDepth 4096 in
private def orb122 : Orbit := (193367877577875, 60745861768936, [
  (10199401,184673253824747,0), (12444721,142316480641022,1), (16839900,143617809302311,1), (29189160,75478652441536,1), (48744061,5424300641447,1), (49397040,174924989481586,1),
  (90935460,121518623293411,0), (105999721,182217788712647,1), (116103661,88296248174822,0), (117879300,60745861768936,1)
])

set_option maxRecDepth 4096 in
private def orb123 : Orbit := (193367877577875, 185651950548752, [
  (26977979,36558490550926,1), (77309627,159391359933331,1), (117879300,185651950548752,1)
])

set_option maxRecDepth 4096 in
private def orb124 : Orbit := (193367877577875, 46643023747007, [
  (9238979,58852339067866,0), (11012760,188796914701082,0), (18541019,95421230201641,0), (19342919,108575507587891,0), (27852660,161172932189957,0), (33679800,184762936302632,0),
  (35060159,57010740233791,0), (36182819,191447455121266,1), (49183200,48835403311382,0), (69060719,150669195223891,1), (76598579,3604374045616,1), (77998140,117588426450182,0),
  (93438479,86476321578991,0), (95212260,50677002145457,1), (99702900,159331333355882,1), (117879300,46643023747007,0)
])

set_option maxRecDepth 4096 in
private def orb125 : Orbit := (193367877577875, 145858950071522, [
  (1265339,164464999265911,0), (7484400,133581624511022,1), (29331839,44761075051036,1), (33679800,90610985049272,1), (38313119,153415406261461,1), (38918880,120690432672497,1),
  (55758780,93066450161372,0), (60623640,162433339578197,1), (71992919,125791423750336,0), (73115579,66860261059936,0), (79851539,100009040073286,0), (89955479,149732208593311,0),
  (111143340,79561392044822,0), (117879300,145858950071522,0)
])

set_option maxRecDepth 4096 in
private def orb126 : Orbit := (193367877577875, 66377833569391, [
  (2891581,74922120467882,0), (18394981,132362465054507,1), (19731481,47298137956757,0), (33679800,38753851058266,0), (34481700,51908128444516,0), (35234881,104738482543382,0),
  (47209921,7747610615432,1), (67038840,83215308623791,1), (68161500,24284145933391,1), (83878740,166087256157166,1), (84199500,94001816080516,0), (103930981,102546102979007,1),
  (114569521,90619558148807,1), (117879300,66377833569391,1)
])

set_option maxRecDepth 4096 in
private def orb127 : Orbit := (193367877577875, 67035446597807, [
  (4864860,136402336014632,1), (7785839,4041116852116,0), (16767119,112695448062541,1), (50519700,177531376642307,1), (67286819,167943413084791,0), (67733820,110619952337582,0),
  (84126719,57447483040291,1), (84199500,122283411620057,1), (102089279,81388267883266,1), (117879300,67035446597807,1)
])

set_option maxRecDepth 4096 in
private def orb128 : Orbit := (193367877577875, 86842865168747, [
  (2047799,121780668977311,1), (17765039,70215901623211,0), (51444839,42591919112086,1), (69604920,127358039518397,1), (89064360,18089842029947,1), (98596559,81265494627661,1),
  (101039400,114466847679872,1), (117879300,86842865168747,1)
])

set_option maxRecDepth 4096 in
private def orb129 : Orbit := (193367877577875, 154697419709176, [
  (14356321,27005126087627,0), (64687969,40330786381937,0), (115019617,99838065482297,0), (117879300,154697419709176,0)
])

set_option maxRecDepth 4096 in
private def orb130 : Orbit := (193367877577875, 177953974155301, [
  (5170921,55720965615002,0), (38850721,473000592752,1), (50519700,39834061599676,1), (67359600,122706009133051,0), (89370421,110968930637252,0), (117879300,177953974155301,0)
])

set_option maxRecDepth 4096 in
private def orb131 : Orbit := (193367877577875, 114436110781336, [
  (7858620,88653727104286,1), (37347361,55069825995872,0), (59052121,96812732901572,1), (65788081,163110290928272,1), (67359600,59188145759086,1), (68482260,256983068686,0),
  (71027161,193189738551497,0), (82627981,135486308417147,0), (92058120,116277709615411,1), (117879300,114436110781336,1)
])

set_option maxRecDepth 4096 in
private def orb132 : Orbit := (193367877577875, 125659595270897, [
  (10103940,31738054733072,1), (16574339,29074729250911,0), (27800939,19866735080536,1), (33679800,70411630248647,0), (41164200,58134304688147,0), (43783740,169857967288697,1),
  (50254139,1450746739786,0), (54744779,152461851133936,0), (58004100,30510322177022,1), (78320639,75114700102786,1), (105264479,14341938578311,0), (117879300,125659595270897,1)
])

set_option maxRecDepth 4096 in
private def orb133 : Orbit := (193367877577875, 8612523128897, [
  (5239080,38691970752122,0), (22078980,11067988240997,1), (28821539,88908493741411,0), (32189519,105482883248086,0), (65869319,77858900736961,1), (73727939,52076517059911,0),
  (74844000,79207145101772,0), (77463540,190930807702322,1), (83831879,101799685579936,0), (117879300,8612523128897,0)
])

set_option maxRecDepth 4096 in
private def orb134 : Orbit := (193367877577875, 34702333623301, [
  (3640021,126364114566377,0), (37319821,71116149544127,1), (50519700,89950298645551,0), (100851348,21708190184206,0), (117879300,34702333623301,1)
])

set_option maxRecDepth 4096 in
private def orb135 : Orbit := (193367877577875, 53541226173122, [
  (3680759,59537540004286,0), (40728539,48487946999836,0), (45280620,133957708594397,0), (50519700,164037156217622,1), (57568439,131359894533211,1), (65427059,105577510856161,0),
  (69604920,94056400522772,0), (86444820,66432418011647,1), (87880259,87161522515411,1), (117879300,53541226173122,0)
])

set_option maxRecDepth 4096 in
private def orb136 : Orbit := (193367877577875, 116428215718502, [
  (7076279,150111620240926,1), (57407927,178171300612831,0), (107739575,58368907286761,1), (117879300,116428215718502,0)
])

set_option maxRecDepth 4096 in
private def orb137 : Orbit := (193367877577875, 174056844981707, [
  (4490640,89343298614257,1), (8942519,62564652923116,1), (16465680,185720304264182,0), (25782419,145436600456491,1), (33679800,118808879959457,0), (34763699,60723054089041,1),
  (35886359,1791891398641,1), (38170440,34095333592007,0), (42622319,34940670411991,1), (50519700,91184897448332,1), (51603599,143595001622416,1), (66985380,102848356730807,1),
  (67359600,63560914937207,1), (68764259,154381509079141,0), (76302119,7316687900866,1), (90026640,59526936538757,0), (103245959,139911803954266,0), (117879300,174056844981707,1)
])

set_option maxRecDepth 4096 in
private def orb138 : Orbit := (193367877577875, 119757995189176, [
  (8232721,191875535541377,1), (16839900,9262065144676,1), (58752421,109003588008002,1), (109084069,66535354771937,0), (117879300,119757995189176,0)
])

set_option maxRecDepth 4096 in
private def orb139 : Orbit := (193367877577875, 106470895675832, [
  (2818919,158757256054741,1), (11800199,74043709687291,0), (12922859,15112546996891,1), (16465680,118134354958307,0), (16839900,78846913164707,0), (29762759,97984494530266,1),
  (33679800,51222930653582,0), (36498719,131133273543616,1), (38170440,159877261864007,1), (53338619,20637343499116,1), (87018419,186381238565866,1), (88690140,77005314330632,1),
  (101039400,134094878186957,0), (117879300,106470895675832,1)
])

set_option maxRecDepth 4096 in
private def orb140 : Orbit := (193367877577875, 129147965528926, [
  (12825421,30389882838002,0), (16839900,18652035484426,0), (63345121,140885812882502,0), (113676769,104531978937437,0), (117879300,129147965528926,0)
])

set_option maxRecDepth 4096 in
private def orb141 : Orbit := (193367877577875, 53154717197926, [
  (11294521,126254928864752,0), (61626169,73850796780812,0), (111957817,171573071449922,1), (117879300,53154717197926,0)
])

set_option maxRecDepth 4096 in
private def orb142 : Orbit := (193367877577875, 192489817764932, [
  (16839900,164865835253807,1), (21359819,51660640854166,0), (21704760,40864847092757,0), (22482479,186097355741641,0), (38544660,13240864581632,0), (39322379,75601425697141,0),
  (55039619,24036658343041,0), (55360379,145319095844266,0), (67733820,42706445926832,0), (72224460,151360777137257,0), (73560960,66296450039507,0), (79738139,81126222199366,1),
  (101039400,26745922698182,1), (105559319,79284623365291,1), (106681979,20353460674891,1), (117879300,192489817764932,0)
])

set_option maxRecDepth 4096 in
private def orb143 : Orbit := (193367877577875, 24444449864522, [
  (4837439,16372792628536,1), (10450739,108452734332286,1), (27290639,191324681865661,0), (38517239,182116687695286,1), (38918880,192643810043372,1), (41164200,150287036859647,1),
  (47498519,97403141327836,1), (67359600,107316397397897,1), (101039400,52068432375647,0), (105876839,126868722673036,0), (108523800,39791106815147,1), (117879300,24444449864522,0)
])

set_option maxRecDepth 4096 in
private def orb144 : Orbit := (193367877577875, 91369712766676, [
  (32727121,70461035334377,0), (49567021,42837052823252,1), (84199500,118993695277801,0), (117879300,91369712766676,1)
])

set_option maxRecDepth 4096 in
private def orb145 : Orbit := (193367877577875, 175482151664507, [
  (8626619,56821485017641,1), (15362579,89970264030991,0), (24343859,5256717663541,1), (32343300,11930636162132,1), (41183759,88128665196916,0), (44692560,69020200018457,0),
  (61158240,80683659300932,1), (61532460,41396217507332,1), (74863559,60504682685791,0), (92024219,71291190142516,1), (94838040,25435694278682,0), (99562079,117594246542116,0),
  (99702900,94802583695507,1), (109666019,167317415062141,0), (111677940,191179589345432,1), (117879300,175482151664507,0)
])

set_option maxRecDepth 4096 in
private def orb146 : Orbit := (193367877577875, 34866496604627, [
  (50331648,163601443516562,0), (50519700,145362426649127,0), (65250479,3147665853676,1), (82090379,86019613387051,1), (117879300,34866496604627,0)
])

set_option maxRecDepth 4096 in
private def orb147 : Orbit := (193367877577875, 128739437694211, [
  (9144781,147824292700772,1), (13471920,1669118143036,1), (16629181,135546967140272,0), (16839900,18243507649711,1), (30311820,84541065676411,1), (31223761,150279757812872,1),
  (41538420,75333071506036,1), (47151720,167413013209786,0), (58378320,158205019039411,0), (67148881,52675019606897,1), (68482260,14560309981561,1), (76504381,37328362656272,0),
  (83988781,25051037095772,1), (86608321,136774699696322,1), (98583361,39783827768372,1), (117879300,128739437694211,1)
])

set_option maxRecDepth 4096 in
private def orb148 : Orbit := (193367877577875, 68561547601891, [
  (801900,81715824988141,1), (7484281,168057523954007,0), (17641800,164587772521516,1), (22987681,32129990962757,0), (24377760,4368673956991,0), (50519700,123809512624141,0),
  (52176841,61595572307957,0), (68642521,73259031590432,1), (73507381,142625921007257,1), (85856641,6347607285707,0), (91683781,29937611398382,0), (91737360,142488586512616,1),
  (100718640,57775040145166,0), (117879300,68561547601891,0)
])

set_option maxRecDepth 4096 in
private def orb149 : Orbit := (193367877577875, 74132517203432, [
  (4864860,143499406620257,1), (10235279,33783301974766,0), (16971239,66932080988116,1), (17214120,7221092898707,0), (50893920,145341005454332,0), (67490939,122180046010366,1),
  (77594879,171903214530391,0), (89064360,5379494064632,1), (93312119,120338447176291,0), (117879300,74132517203432,1)
])

set_option maxRecDepth 4096 in
private def orb150 : Orbit := (193367877577875, 27343936829897, [
  (6028139,90983022072286,1), (14594580,42076727502497,0), (26195400,177741174946022,0), (31434480,14452744991372,0), (43075919,79933429067836,0), (44198579,21002266377436,0),
  (50934539,54151045390786,1), (53139240,56195651897072,1), (59915819,162805376601211,1), (65114280,152572657546997,0), (76755719,52309446556711,0), (81954180,124948675035872,1),
  (90227639,118607004583411,1), (93595619,135181394090086,0), (101039400,54967919341022,1), (117879300,27343936829897,1)
])

set_option maxRecDepth 4096 in
private def orb151 : Orbit := (193367877577875, 82802994208622, [
  (3986939,178855674740086,0), (4864860,152169883625447,1), (5109599,119924512049686,0), (11845559,153073291063036,1), (20826839,68359744695586,1), (21704760,124545901114322,0),
  (21949499,9428582005186,0), (33679800,27555029186372,0), (45280620,163219476629897,1), (55384560,69297936092072,0), (72224460,41673953580947,0), (88186439,13111779673336,0),
  (89309099,147548494560811,0), (95800320,80347529096522,1), (101039400,110426976719747,1), (106148999,37052564516311,1), (112884959,70201343529661,0), (117879300,82802994208622,0)
])

set_option maxRecDepth 4096 in
private def orb152 : Orbit := (193367877577875, 150036958018291, [
  (6196381,22269308931557,0), (12397741,6571871250632,1), (23410501,148725762204707,0), (24698520,13758644296741,0), (41538420,96630591830116,1), (50840460,133199482963891,1),
  (90770101,38229832160207,0), (117879300,150036958018291,1)
])

set_option maxRecDepth 4096 in
private def orb153 : Orbit := (193367877577875, 97102346530877, [
  (16261679,14830535927551,1), (66593327,175878400878706,1), (66781379,70078500949801,0), (84199500,152350311553127,0), (100461179,42454518438676,0), (101039400,124726329042002,0),
  (117879300,97102346530877,0)
])

set_option maxRecDepth 4096 in
private def orb154 : Orbit := (223116781820625, 10882873226557, [
  (45342061,130228938267014,1), (95673709,193396407392684,1), (146005357,68242269980954,1), (183367800,88560567638182,0), (233699448,83792116100017,1), (241807561,105438184731389,0),
  (292139209,168605653857059,0), (333491461,34371357929264,0), (383823109,23166566448059,0), (434154757,46756950250079,1), (484486405,186156393332699,0), (529956961,9580604393639,0),
  (566800740,134400413586232,1), (617132388,92091678122692,1), (634738561,55856677660139,1), (685070209,119024146785809,0), (735401857,216986791194704,0), (785733505,207641713063574,0),
  (803575080,211349563404157,0), (853906728,18171384995242,0), (904238376,135423139578877,1), (935550000,47478747493432,1), (985881648,42710295955267,1), (987798240,28154327004982,1),
  (1038129888,208962373362067,1), (1058044680,23175938948032,1), (1106255761,40982225538764,1), (1119353461,158325125607389,0), (1169685109,147120334126184,0), (1220016757,170710717928204,0),
  (1270348405,86993379190199,1), (1277961300,35437524347557,1), (1328292948,30669072809392,0), (1356547500,164349442732807,0), (1406879148,159580991194642,0), (1408795740,145025022244357,0),
  (1459127388,102716286780817,0), (1509459036,147720702489202,0), (1559790684,215144540391637,0), (1574468280,41591927288782,0), (1624799928,145902791307367,1), (1675131576,114410024677252,0),
  (1725463224,105336680241187,0), (1768189500,10882873226557,0)
])

set_option maxRecDepth 4096 in
private def orb155 : Orbit := (223116781820625, 178852476826432, [
  (50331648,9465582838267,0), (67359600,161853102973432,1), (117691248,215582990805892,1), (168022896,179367242672152,0), (216802861,51564839696264,1), (267134509,9788051760059,1),
  (317466157,132443462536454,1), (365737680,43581533407282,0), (416069328,57646215582742,0), (420997500,72606390245182,1), (471329148,126336278077642,0), (521660796,90120529943902,0),
  (571992444,39285054452962,1), (620207280,78524690771782,1), (670538928,166961633554117,0), (720870576,165452940370252,0), (771202224,149324519829187,1), (775241280,96063727286782,1),
  (802559340,19755426879982,0), (840123900,90786276171307,0), (890455548,70143903396892,1), (924078661,140811552424514,0), (974410309,99034764488309,1), (1024741957,221690175264704,1),
  (1039333680,96704576697907,0), (1041204780,195395386011157,1), (1091536428,60715546972867,0), (1094593500,125729433535807,0), (1120544161,116020798888889,0), (1161953100,108730059682807,1),
  (1196238780,212934422526157,0), (1212228061,44953972086764,0), (1261121400,207656971410682,0), (1311453048,187014598636267,0), (1317009661,91230045353264,0), (1367341309,49453257417059,0),
  (1408693561,20163218551139,1), (1459025209,127130951828684,1), (1509356857,175414101998204,0), (1513719900,143909319461932,1), (1515591000,19483346954557,1), (1565922648,73213234787017,0),
  (1616254296,36997486653277,1), (1617236280,106688335944907,0), (1644554340,30380035538107,1), (1694885988,195314160658942,1), (1745217636,47185867992952,0), (1768189500,178852476826432,1)
])

set_option maxRecDepth 4096 in
private def orb156 : Orbit := (223116781820625, 28841463687907, [
  (50331648,21740917548367,0), (86070600,106283055684907,0), (136402248,173554770152242,1), (186733896,137652580956502,1), (237065544,37745131668562,0), (287397192,192441715826797,1),
  (305987220,118544641084432,0), (307858320,217235450397682,0), (358189968,26683328094517,0), (408521616,179190865769527,1), (436821660,5015357160607,1), (487153308,148784253966442,0),
  (489450481,87016597123889,0), (539782129,151065950762684,1), (590113777,222572059777829,1), (640445425,114455916176699,1), (685915981,62225843588264,0), (736247629,126275197227059,1),
  (777599881,214275798606764,0), (827931529,203952891638684,0), (878263177,201086740046954,0), (882381481,37435090052639,0), (928065600,116907664343032,0), (974065381,189485045071139,0),
  (981454320,47241711867682,0), (1031785968,79806371385142,1), (1078846981,12644336517014,1), (1110417660,58138400451232,0), (1160749308,201907297257067,1), (1211080956,19385508579202,0),
  (1226568420,34964386307182,0), (1276900068,216273567038392,0), (1327231716,71292062285902,1), (1335698100,70699048909282,0), (1347192000,135087550269157,1), (1397523648,127987004129617,0),
  (1433262600,212529142266157,1), (1444489200,135323652683782,0), (1469811420,147113033254057,0), (1520143068,179677692771517,1), (1550364181,220886666216264,1), (1563461881,115112784464264,1),
  (1599790500,71339898320407,1), (1650122148,64239352180867,0), (1700453796,177081684198877,1), (1750785444,2801974304062,1), (1768189500,28841463687907,0)
])

set_option maxRecDepth 4096 in
private def orb157 : Orbit := (223116781820625, 183847516665014, [
  (13097700,78073634913014,0), (63429348,100380454930559,1), (113760996,11089621052579,0), (164092644,190173867225824,1), (214424292,113162330211419,1), (264755940,3108561194864,1),
  (315087588,209921049357284,1), (365419236,36039052929179,1), (415750884,110343341772299,1), (435966419,12326693040532,0), (463284479,159135174454357,1), (513616127,125645284122067,1),
  (533530919,154156786397407,1), (583862567,44169713726617,1), (628957019,55702079498782,1), (679288667,168831788648617,0), (700058819,12967542451657,1), (707275800,49977447572639,1),
  (753447539,166418371796932,1), (803779187,170468765390017,0), (832033739,72213508361557,1), (882365387,76263901954642,0), (903741300,25186694037014,1), (954072948,121865774661434,0),
  (995425200,177236649055514,1), (1007917139,201361529161432,0), (1058248787,56667401540767,0), (1100206800,395940501389,0), (1136880479,212258217744982,0), (1174445039,60172285215682,0),
  (1191890700,152445895519889,0), (1242222348,174752715537434,0), (1292553996,85461881659454,1), (1296672300,198721968786389,1), (1347003948,72284267590184,0), (1362160919,1702084382407,1),
  (1412492567,221077880113492,1), (1462824215,31265846127127,1), (1470952019,66326688156907,0), (1496274239,78116068727182,0), (1546605887,156538722927142,1), (1596937535,48890329230277,0),
  (1628124419,101033743106782,0), (1678456067,214163452256617,1), (1681513139,31367790631432,0), (1731844787,109790444831392,1), (1748872739,14368416778432,0), (1768189500,183847516665014,0)
])

set_option maxRecDepth 4096 in
private def orb158 : Orbit := (223116781820625, 33391486248014, [
  (44130539,111165740719057,0), (94462187,4392647162767,0), (104781600,79667559514514,1), (155113248,74048036616434,1), (205444896,4452623531579,1), (221885039,115887789011557,0),
  (272216687,157859216669017,1), (322548335,176908231357777,0), (372879983,178691865149962,0), (423211631,148467065622697,1), (428579219,70335763149907,1), (439805819,216247055388157,0),
  (490137467,144181016781742,0), (540469115,49192565206627,1), (576298800,64793107393139,0), (589396500,182136007461764,1), (639728148,102144223956809,0), (690059796,181293332085704,0),
  (692404319,152499403439407,1), (727082039,211509266934682,1), (752012219,45376365032407,0), (779330279,192184846446232,1), (829661927,196615990178317,1), (879993575,178124720941702,0),
  (930325223,142368070808512,1), (980656871,74602987355872,1), (1004610719,204745494904282,0), (1054942367,15808761058492,1), (1069493339,199468043788807,0), (1102175219,123458806440532,0),
  (1113401819,46253316858157,1), (1138724039,58042697428432,1), (1189055687,174386385692767,0), (1200327779,85938759864982,0), (1250659427,90369903597067,1), (1283574600,154039820121389,1),
  (1333906248,148420297223309,0), (1384237896,78824884138454,0), (1391322539,217411827300307,0), (1437102119,162887909682907,0), (1480040100,129249066585764,1), (1530371748,123629543687684,1),
  (1571724000,58182239783639,1), (1622055648,201307238099309,0), (1672387296,57339564407579,0), (1676505600,104458313050139,1), (1726837248,98838790152059,1), (1768189500,33391486248014,0)
])

set_option maxRecDepth 4096 in
private def orb159 : Orbit := (223116781820625, 21324448076032, [
  (15824160,103744428129982,0), (66155808,204300983792692,0), (86070600,98766040073032,1), (106725481,141693436937639,0), (157057129,72578229094559,1), (207388777,122919109794704,1),
  (252598500,180693577947907,1), (302930148,130380690665242,0), (303190981,116902683402014,0), (307858320,209718434785807,1), (358189968,199070753160142,1), (394874881,45835856599889,0),
  (445206529,125465169970559,0), (495538177,101433790063829,0), (518294700,138431245730032,1), (568626348,162490619054242,1), (591340381,21045103064264,0), (641672029,100674416434934,0),
  (692003677,76643036528204,0), (696121981,67321176330764,0), (726984720,4781538891307,0), (777316368,142878378479392,0), (827648016,178683198917527,0), (877979664,124026223869712,0),
  (895383720,185399886079432,1), (926194500,10699839417907,1), (973969920,91195022644057,0), (1024301568,6175080411517,1), (1074633216,41979900849652,0), (1124964864,210439707622462,0),
  (1167639181,52446724209389,0), (1180736881,169789624278014,0), (1231068529,26302155828059,0), (1281400177,2270775921329,1), (1331731825,8505657522074,0), (1382063473,208405857628919,1),
  (1432395121,46320902337989,0), (1482726769,29134724166659,1), (1533058417,104826044952929,1), (1583390065,54784617445424,0), (1633721713,10692599486519,1), (1684053361,459518331089,1),
  (1734385009,24102314663384,0), (1768189500,21324448076032,0)
])

set_option maxRecDepth 4096 in
private def orb160 : Orbit := (223116781820625, 67185366820057, [
  (1871100,165876176133307,1), (19997161,59946008809889,1), (69230700,148876802280307,0), (78586200,196097285205307,1), (103516380,29964383303032,1), (124778761,106222082076389,0),
  (175110409,45925719364559,0), (201080880,171794476659907,0), (216462661,35155255274264,1), (266794309,123603413776184,0), (317125957,58123461752579,0), (321244261,81431328540764,1),
  (371575909,21134965828934,1), (421907557,30027274412204,1), (464905980,30841335128782,1), (499583700,89851198624057,0), (549915348,216483539541517,0), (600246996,149989756457152,1),
  (620207280,189974362586032,0), (670538928,128196976632742,0), (673596000,120308410110682,1), (717504480,190210465000657,1), (767836128,202805339654242,1), (792761461,66556876419389,0),
  (804430440,6779126186857,1), (805859161,183899776488014,0), (856190809,49231153169309,0), (906522457,206867982966329,1), (956854105,117859337149574,0), (1007185753,51430414292669,1),
  (1057517401,70131784192364,1), (1107849049,207275395817909,1), (1127275380,161169868001782,1), (1138501980,83964378419407,0), (1163824200,95753758989682,1), (1173179700,142974241914682,0),
  (1223511348,46489801011517,1), (1273842996,203112799747777,1), (1324174644,93778984886212,1), (1374506292,50325917662072,0), (1424837940,78345930486232,0), (1475169588,21630161612692,0),
  (1478026440,59902169477482,0), (1500037261,155803589147639,0), (1550368909,95507226435809,0), (1559499480,200835073658782,1), (1609831128,213429948312367,0), (1660162776,32898698964127,0),
  (1696502761,131012835612014,1), (1714800780,136851319295407,0), (1730624940,219271299349357,0), (1768189500,67185366820057,1)
])

set_option maxRecDepth 4096 in
private def orb161 : Orbit := (223116781820625, 19586808961282, [
  (50331648,19835300431117,0), (75767281,16367848905764,1), (126098929,163314346778309,1), (167451181,168417803924264,0), (217782829,17875259369309,1), (252598500,178955938833157,0),
  (302930148,179204430302992,1), (339524460,218641381839982,0), (363916681,143627050388639,1), (409770900,213662993783032,0), (420997500,136457504200657,0), (468698281,189903123655139,0),
  (519029929,113732839707059,1), (569361577,152609221736579,0), (619693225,130917760421699,1), (629687520,2807797361932,1), (680019168,117093755095642,0), (698918220,84499232822182,1),
  (749249868,50040669342142,1), (799581516,205193860556527,0), (849913164,214326531958087,0), (884157120,37750954726432,0), (934488768,3292391246392,0), (940215481,175028671533764,0),
  (990547129,98858387585684,0), (1040878777,137734769615204,0), (1091210425,116043308300324,0), (1119915720,201369928061557,1), (1170247368,166911364581517,1), (1220579016,98947773975277,1),
  (1249894800,125596793127907,0), (1300226448,51473023990867,1), (1347192000,125832895542532,1), (1397523648,126081387012367,1), (1447855296,92824851356002,0), (1471682520,13432406020057,1),
  (1504364400,160539950492407,0), (1554696048,160788441962242,0), (1605027696,127531906305877,0), (1647491281,41158602441389,0), (1697822929,188105100313934,0), (1748154577,3864700522829,1),
  (1768189500,19586808961282,1)
])

set_option maxRecDepth 4096 in
private def orb162 : Orbit := (223116781820625, 48801601555139, [
  (8092019,42027736884157,0), (9963119,140718546197407,0), (60294767,139203268640992,0), (110626415,158859803772127,0), (140066939,101273702794057,0), (190398587,213795891501517,0),
  (240730235,124373111075902,1), (273788219,222882186486907,0), (324119867,221366908930492,1), (374451515,17906662241002,1), (424783163,36171737711812,0), (471517200,33927149433764,0),
  (484614900,151270049502389,1), (534946548,135655835455559,0), (551708939,170923915108432,0), (561064439,218144398033432,0), (611396087,107549804920267,1), (661727735,18127024494652,1),
  (683559119,193841589488032,0), (733890767,192326311931617,0), (784222415,211982847062752,1), (804307439,107176263159682,1), (838593119,211380626003032,0), (888924767,92994653207242,1),
  (939256415,218897274919627,0), (989588063,120291655151062,1), (1039919711,182810310437422,0), (1090251359,136897605094582,1), (1102685519,212021475414157,1), (1153017167,136133937250867,1),
  (1157945339,17929550431432,1), (1178793000,123173862162014,0), (1229124648,181931908722059,1), (1279456296,189060448279079,0), (1329787944,4220352036074,1), (1355284019,148273823465407,0),
  (1375258500,98383108626389,0), (1410543839,177298680303307,0), (1460875487,141076347797017,1), (1466942400,27316281824264,0), (1517274048,11702067777434,1), (1539507179,188195368886857,0),
  (1571724000,73592355090764,0), (1620980219,106011491247532,0), (1671311867,104496213691117,1), (1721643515,124152748822252,1), (1768189500,48801601555139,0)
])

set_option maxRecDepth 4096 in
private def orb163 : Orbit := (223116781820625, 163509552720307, [
  (32924761,137107637469389,0), (46022461,31333755717389,1), (96354109,163876139875559,1), (136447740,122935914915607,1), (174012300,193966764206932,0), (224343948,98364207816892,1),
  (274675596,5413889338777,0), (325007244,20425790827837,0), (375093180,75459092226157,0), (425424828,88935851392867,1), (475756476,105064848471502,1), (526088124,6039283696687,0),
  (576419772,134279332461172,1), (626751420,177898902450832,1), (627691680,11711440277407,1), (638918280,157622732515657,0), (681080400,165162269622682,1), (731412048,143931973839517,1),
  (740200561,3237568377014,1), (790532209,210152213142059,0), (794219580,93638978152282,1), (844551228,32743476712117,1), (894882876,197616995004502,0), (936666061,201563596662014,1),
  (986997709,185361459606434,0), (1028349961,130496769859889,1), (1078681609,39922372197434,1), (1129013257,213433123230704,0), (1179344905,94440403967699,0), (1224815461,105706016324264,1),
  (1275147109,15131618661809,0), (1325478757,188642369695079,0), (1329597061,151982089590764,0), (1337836500,222535156376557,0), (1388168148,201304860593392,0), (1438499796,182726802722152,1),
  (1488831444,48994182997462,1), (1521204300,77096068967557,1), (1565112780,146998123857532,0), (1615444428,160474883024242,0), (1665776076,176603880102877,0), (1716107724,77578315328062,1),
  (1766439372,205818364092547,1), (1768189500,163509552720307,1)
])

set_option maxRecDepth 4096 in
private def orb164 : Orbit := (223116781820625, 151156219335607, [
  (37564560,222187068626932,1), (87896208,144222202499392,1), (138227856,191491521608152,0), (188559504,16016368262212,0), (236774340,4988587332907,1), (287105988,184847557975867,0),
  (334071540,5224689747532,0), (359393760,17014070317807,0), (409725408,13421464797142,1), (460057056,135063044512777,1), (478729321,41060615273264,1), (529060969,91881701215184,1),
  (570413221,193110570291764,0), (620744869,169559395626809,0), (671076517,117307711300079,0), (675194821,16269861737639,1), (711160560,52193330096932,0), (761492208,197345245790017,0),
  (766878721,168319816756139,0), (789746760,181105248482182,0), (840078408,103140382354642,0), (871660321,214595890022639,0), (921991969,42300194143934,0), (972323617,64420770424079,1),
  (1007667540,58347733038157,0), (1057999188,89462182467367,1), (1067275440,174341476451782,1), (1094593500,98033176044982,1), (1132158060,169064025336307,1), (1182489708,91099159208767,1),
  (1210744260,74859161900932,1), (1261075908,220011077594017,0), (1311407556,44163614882152,1), (1343177521,199721437901264,1), (1356275221,93947556149264,1), (1384756560,105316373387557,0),
  (1386627660,204007182700807,0), (1436959308,200414577180142,0), (1487290956,98939375075152,1), (1537622604,220953264156712,0), (1587954252,4944793864447,1), (1638285900,152313177464857,1),
  (1688617548,159387055040692,0), (1738949196,139617313849702,0), (1768189500,151156219335607,1)
])

set_option maxRecDepth 4096 in
private def orb165 : Orbit := (322279795963125, 99694456279133, [
  (226800,140934300174383,0), (849240,225467667667958,1), (904979,308582955777454,0), (1000440,173558628360833,0), (1684919,188849286322054,0), (3402000,17683862614133,0),
  (3438540,7357770913208,0), (3473399,210930101403379,1), (4479300,122494048344383,0), (4703879,103989170506579,1), (5030219,321344113286554,1), (5880719,16837323199054,0),
  (6196979,210544979491204,0), (6218100,149081440675883,1), (7030800,313205073849383,0), (8515800,198226945584383,1), (8559479,202308872862454,0), (10189919,44299549115179,0),
  (10260479,139769729320579,1), (11905740,197140043968583,0), (12828899,42116874946504,0), (13208879,57524588592829,1), (13608000,37883217414758,0), (13679399,101926375947754,1),
  (13851479,132295226659954,1), (16011119,3716167401304,1), (16086719,258137723790304,1), (16861619,301732474114429,1), (16993919,200495761162054,0), (17010000,81982109126633,1),
  (17319420,90003156510983,0), (18087300,284877450150008,1), (18199440,269615086358333,1), (18860940,289477448252708,0), (19545419,197766118621429,1), (20676600,276950029023383,1),
  (21262500,147614847547883,1), (21299040,25191435511958,1), (21601440,89519337400208,1), (21713879,165193822139704,0), (22111740,7156923141083,0), (22339800,238412868236258,1),
  (22564379,210991158099079,0), (24591719,1490666248429,1), (24701040,27253832098208,0), (25003440,175654724237708,1), (25442219,89324497333429,0), (25853940,1018260360833,0),
  (26349419,31682534705179,0), (26376419,212625580113304,1), (26419979,211225705161829,0), (26515440,76929282422708,1), (27199919,287662346292679,0), (27480600,112928841693383,1),
  (28066500,53654485427258,1), (29778300,302195997020633,1), (29838899,299491837165879,0), (29917440,219113329427708,0), (30689399,177143192622754,0), (31069379,318660391645954,0),
  (32052179,165135859359829,1), (32246219,217496379296554,1), (32902679,84823709942329,1), (33871619,320900630621929,1), (34284600,103041469824008,1), (34854419,125339603210179,0),
  (34881419,54063677864554,0), (36570240,64964686279208,1), (36721440,223238122600208,1), (37432800,271805976735008,0), (38309040,189637233903833,0), (39349800,10518045455633,0),
  (40424879,149847165189079,1), (40973940,302883026063333,0), (41088600,191239253247758,0), (41983920,125973779324108,1), (42452219,290650799385304,0), (42525000,167510908732883,1),
  (42751800,152702092460633,0), (44928119,117572590706929,0), (45341100,102738176208383,0), (48787920,102074242412858,1), (49062179,184304015867329,0), (49329000,101574876696008,0),
  (49365540,301431260623208,0), (49780379,303313734695329,0), (50422979,223950557301829,0), (51179940,84875575152083,1), (53040420,237767806043483,1), (54283619,271039160213179,1),
  (56584379,109205820695329,1), (58077479,243785959763704,1), (58285379,46666677153454,1), (58417679,15490789410454,1), (58834440,250655865452708,1), (58949100,68951267427758,1),
  (59462219,57599985139054,0), (59778479,55137330844954,1), (59844420,227880434174108,1), (61246919,184661908752679,1), (62991479,190783715468704,1), (63246420,173894170592858,1),
  (63787500,5248824373508,0), (66582479,57199727431204,0), (66648420,316078217597858,1), (66790379,182360240784079,1), (67260899,268798523264629,0), (67432979,74972733306829,1),
  (67640879,200133246659704,1), (68266800,126133571731883,1), (68283479,162806564391829,1), (68817719,211066554645304,1), (68889240,252703434351083,1), (70575419,45088112515804,0),
  (70900920,227577140558483,0), (71425919,245019263935804,0), (71780940,98921439484583,1), (72276419,94646289308929,0), (72303300,313963789306883,1), (74844000,299200996637258,0),
  (74880540,260850574852583,1), (74915399,288633925726504,0), (75765899,54187960848379,1), (76555800,225462712267508,1), (77322719,52504652396554,0), (78282540,206864311271333,0),
  (78584940,75021902573333,0), (79323300,322000588702508,1), (79435440,96555749282708,0), (80781419,76206037478929,1), (82552979,165185734309954,1), (82725300,310050820246883,0),
  (82837440,210715466203958,1), (84270899,119820699269629,1), (84464100,294601717452758,1), (84508920,193790231777858,0), (84783179,146089020298579,1), (85121399,207654530354629,0),
  (85501379,167013583833454,0), (85900500,88715227393508,0), (86239440,212777862790208,0), (86761919,213414143513929,0), (87453119,207529477101304,0), (87528719,195719897694679,0),
  (87751440,226149741310208,0), (89154119,201038993726929,0), (89286419,29741455565179,0), (89302500,90777623979758,1), (89641440,200828094334583,1), (90987419,79299632358304,1),
  (92305379,113027320252204,0), (93043440,146841830753333,0), (94332719,29636313778429,0), (95520600,154176773418383,1), (95565420,25340957659733,1), (96143040,224697975870083,1),
  (96333300,80093600880008,0), (97659119,98525751645679,0), (97818419,94159093850179,0), (98922600,198275665130258,1), (99508500,167025638947883,0), (99562979,86268735524329,0),
  (100697940,200524800718958,1), (101359440,276435822780833,1), (102643679,70932862346704,1), (103361879,231979076300329,0), (104610240,176273443213583,1), (105472919,198067486563304,1),
  (105611940,173922580699583,0), (106164119,192182820150679,1), (106312500,171150432120383,1), (107014619,251992321151929,1), (107217479,246225788404954,0), (107501940,50515778430833,0),
  (108874800,160982489585633,1), (109751040,303008387424458,0), (110601540,58311098338208,0), (111016379,97680663301579,0), (111866879,87429339093454,0), (111999179,224399431852954,1),
  (112337399,257940611825254,0), (112849679,284208932854204,0), (113043719,14289656827804,1), (114003540,214507310385083,1), (114744719,21811338495304,1), (115651919,34230201076429,1),
  (116783100,146048504519633,1), (117369000,44737653127883,0), (117423479,137222062949329,0), (118273979,70922078573704,0), (119068740,304142031561083,0), (119141399,175930018160254,1),
  (119219940,294269487379583,0), (120185100,302244716566508,1), (120842399,71354379492754,1), (121014479,115735395246829,0), (121080420,279015737768483,1), (122482919,49089662568304,1),
  (123587100,108136802566508,0), (124156919,169923764707054,1), (124173000,301081417054133,1), (124183919,182720829612679,1), (124482420,834833517233,1), (125725619,236645664201304,0),
  (125872740,140120844231083,1), (127884420,114994550438483,0), (128652300,113698533491258,1), (129009179,159494598109204,1), (129502800,233317535493758,1), (129519479,279453288961204,1),
  (130053719,89506473502804,0), (130369979,269201964753079,1), (131286420,117056947024733,1), (131864040,36170664397583,0), (132605219,254922811464679,0), (132688919,290390063159554,1),
  (132904800,179331271912508,0), (133016940,136044578037083,1), (133380119,158395911370054,0), (133539300,112880122147508,1), (134230619,8022936743179,0), (134688420,105107178569108,1),
  (135266040,276439866695708,0), (136134479,121875405998704,1), (136941300,114942518733758,0), (137001899,170834685417754,0), (137852399,160583361209629,0), (138024479,36818396461204,1),
  (138045600,123908070579008,0), (138364679,312961167615454,1), (139215179,190612523072329,1), (139708800,85370909791883,0), (140259719,92600068382179,1), (141332940,265638570064583,0),
  (141447600,41897476914008,1), (142070040,168467339533208,0), (142342920,270887468869733,1), (143733240,129930178746083,1), (143745300,49006486696883,0), (145472040,296639221496333,0),
  (145700100,121542380377133,1), (146357399,2021458960879,0), (147587879,315445479320329,0), (147720179,144147941158579,1), (148058399,289786441465879,0), (148136940,199702538027708,0),
  (148764719,74159816552179,1), (149080979,253855307802454,1), (149914800,217667584927508,1), (150026940,216417386177708,0), (151240619,265397898962554,1), (152223419,308043677262679,1),
  (153073919,3536887175179,1), (154862399,81666362424004,0), (156225179,251817174705454,0), (156528540,226275102671333,1), (156801420,20427601086608,1), (156943379,146632252863454,1),
  (157075679,297614510664829,1), (157585979,95293405553704,0), (158191740,187737941884208,1), (159308100,171828461847758,1), (160596119,96584672505679,1), (160744500,288221767751633,1),
  (161083440,90004607185208,1), (163747379,134682484407829,0), (164183040,265945907595083,1), (164373300,275475348065633,1), (164730179,317449913126704,1), (165858300,160497219800633,0),
  (165997440,217536202626458,1), (167475719,58813159601554,1), (167548500,278334395882258,0), (169248240,271507638519833,0), (170154479,258296874306829,1), (170950500,224348132301008,1),
  (170987040,101924720265083,1), (173573399,66319705473379,1), (173766600,75502409525258,1), (173811420,58763914101608,1), (174595979,72425066935579,0), (175203000,121834890219758,1),
  (176831219,212279729107804,0), (177606119,269886644473804,0), (177738419,238710756730804,1), (177754500,130387770180383,1), (178456619,35440679595679,1), (179454240,53500187608583,0),
  (179466300,56649485810633,0), (182043540,199706581942583,1), (182856240,321793719990458,1), (183635219,32183980149679,0), (183706740,161169421155458,0), (183972600,179774754577133,1),
  (184867920,296667426197858,0), (185445540,257817638696333,1), (185635800,141237593790008,1), (186961619,101073418016929,1), (187093919,69897530273929,0), (187164479,137343380395579,1),
  (188014979,155116386271204,0), (188269920,116571677239733,0), (188847540,91734054780083,0), (188865479,242950217356204,0), (190000440,135559308252083,1), (190510740,53196893992958,1),
  (190963379,72871245543454,1), (191605979,147641883610579,1), (192284399,50973048522754,1), (192456479,319548704946829,1), (192664379,122429422336579,1), (192990719,185650549655929,1),
  (193063500,13559069441633,0), (193290300,307017884090633,0), (193924919,84756991765804,0), (194775419,74505667557679,1), (195466619,236766981647554,1), (196465500,99694456279133,0)
])

set_option maxRecDepth 4096 in
private def orb166 : Orbit := (580103632733625, 407660628739118, [
  (5613300,122212809457493,1), (25610461,404682829378336,0), (30311820,26449670085593,0), (46941001,555693933772486,1), (48437881,210087219244411,0), (98769529,357859963011241,1),
  (99916740,547622140128818,0), (150248388,64935710477483,0), (150436440,299006297528693,0), (200768088,396423500610983,1), (210849361,128443004267086,1), (220204861,143789661217711,0),
  (258211800,39340861924118,1), (295048861,266562916822711,0), (303118200,76172838605618,0), (304404361,281909573773336,1), (308731500,370828652057618,1), (316379401,417574021216861,0),
  (353637900,407660628739118,1)
])

set_option maxRecDepth 4096 in
private def orb167 : Orbit := (580103632733625, 75627880637063, [
  (13471920,550760379828413,0), (30860881,494728196630176,0), (47700781,522352179141301,1), (63991620,302144537228288,0), (101039400,158499828170438,0), (115060381,52744476452176,1),
  (156598801,468945812953126,0), (171941821,262072877258701,0), (202078800,241371775703813,0), (216099781,218488371518926,1), (240798301,26962092775126,0), (252598500,572859565837313,0),
  (285155640,77469479471138,0), (335487288,550769378967653,1), (353637900,75627880637063,1)
])

set_option maxRecDepth 4096 in
private def orb168 : Orbit := (580103632733625, 415937600364914, [
  (1127401,380876129206828,0), (2284081,59198067777103,0), (2658301,494429258896828,1), (3814981,424970168220853,1), (8709120,562940376334964,0), (15104880,216113208297614,0),
  (16985581,417432888595978,1), (19901700,548707413540914,0), (20047381,165323103543853,1), (20217600,214923257460539,0), (22963500,435263469552539,1), (23279400,378920181301289,1),
  (24290280,506328803216864,1), (24640081,304207316010853,1), (26025300,94822451885789,0), (34807201,104636304095578,1), (36780361,400083107297128,0), (37869001,3857901495703,0),
  (43618381,249836302814353,1), (45965761,47304105346753,1), (46981620,292487393409839,0), (48988800,366367291827164,0), (53105220,343040373262214,1), (55428300,259689395126789,1),
  (58490100,196689245289164,0), (61236000,517917045682664,1), (65425201,55284366961078,1), (68112781,553372553331853,1), (69643681,86822050288228,1), (70017901,522053241407953,1),
  (70460161,123843282185878,0), (74236381,326593851056728,1), (76068720,286700551223714,1), (78114661,187170989128378,1), (82464480,519977015919989,1), (85876081,230725338817228,1),
  (90323100,159023644441289,1), (91377720,249140669864714,1), (91649880,230088978105614,1), (92981401,384151700255578,1), (94711680,192310725343364,0), (96043201,535592268409453,0),
  (102609061,465485342570503,1), (105155820,558354576866714,1), (107916181,50354025945478,0), (108217620,470132529953714,1), (114341220,16247568298589,1), (114963181,219151654444978,0),
  (116664300,437334531670664,0), (117675180,438633668209364,1), (119410200,52349213953664,0), (120736980,22526959316489,1), (125130301,347465304509578,1), (126661201,107911875144328,1),
  (126860580,224411321621114,0), (128192101,574571563889578,0), (128595600,241677220571414,1), (131253901,499015058365078,1), (134315701,19908199634578,1), (139350661,63245217784003,0),
  (140638680,79631081266364,0), (140881561,403795421152378,0), (142373700,298672156819664,1), (159009480,533952785727989,1), (160744500,122446434396914,1), (161871901,298331738778328,0),
  (165375961,177671833087003,1), (169968661,493109325081628,0), (172787580,61287883393364,0), (178639020,80448760854089,0), (178911180,137062760321114,1), (185034780,162393843098114,1),
  (190147500,287313377637914,0), (192489901,375089287020703,1), (196271100,337866357490289,0), (199770181,255404773597228,0), (200586661,317647902570253,0), (202117561,431201032260253,1),
  (202831981,28516885620478,0), (203648461,216869499970378,0), (204362881,142070015310478,1), (204936480,547382627027864,1), (206671500,337651452299789,1), (206710261,90869200295128,1),
  (209733300,22432331708414,0), (214121880,80941309685864,0), (215856900,22541517410039,0), (217183680,547600998431114,0), (217533481,386751706439353,0), (222296400,546411047594039,0),
  (224638801,187071508822453,1), (226169701,98849461909453,0), (227326381,4168474158103,1), (227700601,439399665277828,1), (231204661,268295965435753,1), (231919081,395271657378853,0),
  (233449981,559268581219603,1), (234980881,496268431381978,0), (238820400,521083431029789,0), (239875020,5874926644214,1), (240147180,365151691015739,1), (243208980,478704820705739,1),
  (243558781,248959350988603,0), (249682381,274399619467228,0), (255256801,162941468763328,0), (261822661,168500234150503,1), (264067981,459472849934353,0), (264884461,572159773058128,0),
  (267946261,345271885081378,1), (268660681,220028606270728,0), (278147520,38084708623589,1), (284271120,466966144606589,1), (286278300,112073792742539,1), (289340100,23851745829539,0),
  (292717800,434168146323539,0), (297033361,131923024106128,1), (300095161,232919798109253,1), (301626061,69032059970128,1), (304172820,524070266556464,0), (307234620,309738734266589,1),
  (310296420,221516687353589,0), (310918381,276583333499728,0), (315681300,276940735983539,1), (316692180,505236946200614,0), (318427200,421615256849414,0), (321489000,383837004087164,0),
  (323773081,121106360598478,0), (324866700,314937360149039,1), (329896681,222212320303228,1), (332244061,19680122835628,0), (332958481,146655814778728,0), (335305861,372895867592503,1),
  (336321720,505727068683464,0), (336593880,411009685698239,0), (338474581,479341181417353,1), (339383520,39176565639839,1), (341536381,353340881742103,0), (342445320,1398312877589,0),
  (345779280,196787339109989,1), (348568920,26729395654589,0), (351902880,575224980942239,1), (353637900,415937600364914,1)
])

set_option maxRecDepth 4096 in
private def orb169 : Orbit := (580103632733625, 146076818600968, [
  (1530900,32632874612593,0), (7654500,58073143091218,0), (36741600,21277561643593,0), (37694279,512695473471809,0), (40756079,474917220709559,0), (46879679,500248303486559,0),
  (49941479,84141594593684,0), (53003279,500357489188184,0), (65828700,413254230477343,0), (72904979,507017816987309,1), (79028579,305351826085934,0), (97977600,225236452279093,1),
  (104101200,48901544154718,1), (117301079,388005402216059,0), (131657400,529100259901468,1), (136250100,87880839634843,0), (137202779,445109524165934,0), (143326379,142555944963059,0),
  (149449979,268774616041559,0), (160744500,391417090152343,0), (169351679,426766326292934,1), (181598879,527872285997684,0), (197486100,14398862441218,1), (210685979,446419752585434,1),
  (229635000,532594202353468,1), (233649479,213526651019309,0), (236711279,150526501181684,0), (239773079,264079630871684,0), (261783900,142801247552218,1), (262736579,207739808833184,0),
  (263314800,256354377242218,1), (264845700,42022844952343,0), (271921979,472733506677059,0), (290871000,509556019310593,1), (295463700,446665055174593,0), (307132679,567943438494059,1),
  (323019900,573757211866093,1), (326081700,397313118040093,1), (327612600,334312968202468,0), (353637900,146076818600968,1)
])

set_option maxRecDepth 4096 in
private def orb170 : Orbit := (580103632733625, 419890397860688, [
  (18613681,48813791193676,1), (20591701,68632902455626,1), (32557140,504603944228138,0), (50519700,171274555260563,0), (55972620,308342125625288,0), (63991620,66303421718288,1),
  (75495121,258142192000201,1), (102813181,186933703749301,0), (114511320,397791211851788,0), (121631101,234376797522376,1), (151559100,254146502793938,0), (201890748,165685967429828,1),
  (211711201,133527337561126,1), (258051420,474086020692038,1), (271212181,463173528860551,1), (295910701,271647250116751,0), (346242349,198741132805906,0), (353637900,419890397860688,0)
])

set_option maxRecDepth 4096 in
private def orb171 : Orbit := (580103632733625, 200347276052678, [
  (50331648,380942146632893,1), (50519700,531835066186178,0), (100851348,132326304032768,0), (151182996,172623003117683,1), (201514644,516390474837173,1), (248584021,420719424422806,1),
  (298915669,280271032086736,1), (332783521,558839336978431,1), (353637900,200347276052678,1)
])

set_option maxRecDepth 4096 in
private def orb172 : Orbit := (580103632733625, 287949888543826, [
  (2274599,186516879207413,1), (21359819,376201559117138,1), (27318060,216741400292926,0), (39322379,42872170149563,0), (44775299,179939740514288,1), (52016580,25215121549126,0),
  (67359600,398445818588326,0), (68856480,52839104060251,1), (103313999,269388826740788,0), (122399219,459073506650513,0), (153833699,20772984140663,1), (168399000,564189713655076,0),
  (218730648,534084391381231,0), (220415580,301454946660376,0), (270747228,464717501964406,0), (273958319,293329611583763,0), (298734480,98440598999251,0), (349066128,537942979414531,1),
  (353637900,287949888543826,0)
])

set_option maxRecDepth 4096 in
private def orb173 : Orbit := (580103632733625, 402789133374883, [
  (3061800,276788833699633,0), (6402359,69344494120529,0), (9089939,171260854366229,1), (9185400,428338587555133,0), (11056500,284080012219258,0), (15893939,199406501896229,1),
  (17248140,81404660165083,1), (26059320,453601732562233,0), (27590220,390601582724608,1), (35210700,88771055501383,0), (35489459,290554725612779,1), (35550900,562394365661383,0),
  (37081800,524616112899133,0), (38551259,530217340679654,1), (39605879,267227807047829,0), (41613059,467217190842029,1), (43205400,348281204774758,1), (44674859,666687798404,1),
  (50927940,385268467787458,1), (55520640,524152680254458,0), (57228239,496500796017854,1), (59507579,147778649470079,1), (60290039,80394087124979,0), (61270020,114361757613358,1),
  (62569379,84778499632454,0), (62800920,530577652207858,0), (63351839,496609981719479,1), (67638359,524430498493529,0), (71754779,501103579928579,1), (72292500,160154240874883,1),
  (73761959,373208301742904,0), (79511339,260793129698729,1), (81545940,361138427728333,0), (83076840,146806895438458,0), (84607740,109028642676208,1), (88594679,141991807283954,0),
  (89377139,301604318617229,1), (91656479,406876319426204,0), (96725459,215980891402904,0), (102570300,116395038012508,0), (102910500,9914715438883,1), (105632100,368723194467883,1),
  (105910859,253977515568404,1), (111660239,570334593805604,0), (113694840,551449105660708,0), (118287540,412892450298583,0), (120743579,325423786013954,0), (121349340,85116974020333,0),
  (122506020,116545471645858,1), (123805379,211979842025579,0), (126867179,451642457092454,0), (129928979,388642307254829,1), (131657400,558815500997008,1), (136590300,313778523061258,1),
  (137685539,198775651175729,1), (143809139,198884836877354,1), (147374640,275209280549458,1), (152892479,105305411537954,0), (153124020,193303019888233,1), (153674939,138808437494354,0),
  (154654920,533853223256608,0), (156185820,420409279268233,0), (162077879,294633418155704,0), (165337200,282575675885758,0), (165677400,302204838689008,0), (167146859,431622652112279,1),
  (168739200,251870230239883,1), (173270459,557841323190779,0), (175958039,180541639004354,0), (176638439,486018968661854,1), (179019839,294094768694354,1), (179700239,423018818824229,1),
  (188205239,281647598709104,1), (189865620,144169454156983,0), (192893400,409667832577258,0), (199017000,6335850774508,0), (200547900,119888980464508,1), (200888100,442180908172258,1),
  (202078800,485661080908258,0), (208787339,165013005884354,1), (210141540,365724227196583,1), (211672440,529721151037333,0), (211849139,329009929725104,0), (217190279,446947471922579,0),
  (217292339,200195065296854,0), (217972739,530894292029729,1), (223545420,448033261779358,0), (224096339,329228301128354,0), (231165900,474087396536008,0), (234506459,155382827001029,1),
  (234567900,165941083061008,0), (242290440,429925419752083,0), (243998039,209779143550604,0), (246379439,17854943583104,1), (246883140,190481176088458,1), (249339179,75497714994329,0),
  (250121639,260332123402979,0), (252503039,320626894189229,1), (254163420,524790810021733,1), (260253000,437291815088383,0), (260593200,28148727610258,1), (261586379,479266439603579,0),
  (265185900,116589145926508,1), (266716800,53588996088883,0), (275970240,153685594640833,1), (277501140,393348209707708,1), (281488079,57154517121329,1), (284549879,170707646811329,0),
  (286312320,336773031823483,1), (287611679,132929394049079,1), (289340100,249164851188508,0), (294273000,332012535232633,0), (296797079,322257400666829,0), (298430039,233169147187604,0),
  (298804259,547468681536404,0), (306588240,306108834109333,0), (308119140,192664890120958,0), (310677239,208165621515479,0), (314242740,218105158599583,1), (316698779,379361522616704,0),
  (316800839,283940498443229,1), (316930320,312642991764358,1), (317481239,564195931025354,1), (320543039,526417678263104,1), (324829559,226353533057279,1), (324891000,408770083475008,0),
  (332545500,144213128437633,1), (341798940,496528697743333,1), (342826139,114156732416354,0), (343506539,192636988395479,1), (344486520,565844633832733,0), (346391640,4865483325958,0),
  (348847679,361018324743704,0), (350610120,36403166653108,0), (350854859,460120120236404,1), (353637900,402789133374883,0)
])

set_option maxRecDepth 4096 in
private def orb174 : Orbit := (580103632733625, 393933525033803, [
  (2109121,229316889474181,1), (52440769,359430665764861,0), (86308621,367436802029806,0), (136640269,497550578320486,1), (186971917,191611197482941,0), (237303565,197732153417671,1),
  (287635213,270133529435551,1), (303118200,62445734900303,1), (353449848,208647109468643,0), (353637900,393933525033803,0)
])

set_option maxRecDepth 4096 in
private def orb175 : Orbit := (580103632733625, 377947559803568, [
  (1122660,320857995947243,0), (50519700,129331717203443,1), (55718161,50710063756861,0), (106049809,355928589266941,1), (118587121,37818871918336,1), (139917661,188829976312486,0),
  (158295060,449769914332493,1), (208626708,6062780161283,1), (212142121,191285441424586,0), (225614041,561446807073661,0), (240957061,354573871379236,1), (252598500,295075612270193,0),
  (259334460,532641861865868,1), (303118200,46459769670068,0), (303826021,341682679540711,0), (325156561,492693783934861,1), (334552680,188262879893843,0), (353637900,377947559803568,0)
])

set_option maxRecDepth 4096 in
private def orb176 : Orbit := (580103632733625, 492201235103086, [
  (13471920,282258968018536,1), (28814940,75386032324111,0), (66481679,71354109640568,1), (97671420,420378880574161,0), (113014440,213505944879736,0), (148435859,544645009997843,0),
  (167521079,154226057173943,1), (198710820,6019142907286,1), (198955559,296029167397718,1), (214053840,379249839946486,0), (218040779,485713847307443,0), (219163439,428624283451118,0),
  (249475259,47413324797593,0), (269438400,354081322547461,0), (269683139,180008440850993,1), (282910320,144139055462911,0), (299994959,378901114931093,0), (350326607,75060864541508,0),
  (353637900,492201235103086,0)
])

set_option maxRecDepth 4096 in
private def orb177 : Orbit := (580103632733625, 97821902226803, [
  (34258021,490052344954681,0), (51097921,517676327465806,0), (101039400,180693849760178,0), (151371048,556185197741018,1), (201702696,550623902143433,0), (202078800,263565797293553,0),
  (219496921,213812519843431,0), (269828569,465449982042736,1), (320160217,574525453081816,0), (353637900,97821902226803,1)
])

set_option maxRecDepth 4096 in
private def orb178 : Orbit := (580103632733625, 287149908844553, [
  (50331648,428765483944643,0), (50519700,38534066244428,1), (72530521,69359836593556,1), (122862169,158201417669986,0), (173193817,510324260526316,0), (202078800,452893803911303,0),
  (252410448,14405746277768,0), (302742096,63874044299183,1), (325129021,483719574260431,0), (341968921,511343556771556,1), (353637900,287149908844553,0)
])

set_option maxRecDepth 4096 in
private def orb179 : Orbit := (580103632733625, 133233286274843, [
  (30407281,273667266475111,0), (50519700,464721076408343,0), (69604920,74302123584443,1), (110116141,288400057147711,0), (116103661,66180464502661,1), (126860580,63252530579993,0),
  (177192228,165255533130533,1), (200303161,204300377058286,1), (250634809,393345316039366,1), (272806380,182956454794868,1), (287870641,579986539209586,1), (338202289,188927845457041,1),
  (353637900,133233286274843,0)
])

set_option maxRecDepth 4096 in
private def orb180 : Orbit := (580103632733625, 141531585367681, [
  (16839900,169155567878806,1), (30039779,473857458623303,0), (80371427,214215580251518,1), (130703075,119231195023058,1), (181034723,460705767008423,1), (231366371,433088724916238,0),
  (232118579,59497720956428,1), (282450227,379959475318268,0), (332781875,284975090089808,1), (353637900,141531585367681,0)
])

set_option maxRecDepth 4096 in
private def orb181 : Orbit := (580103632733625, 361569704559818, [
  (50331648,176960240344733,1), (55990321,58297256845336,0), (69462241,428458622494411,1), (81954180,254756972183468,0), (84805261,221585686799986,1), (102162060,387352088236868,1),
  (132473880,6141129583343,0), (147674221,208694494961461,0), (153661741,566578535050036,0), (157029721,224041151912086,0), (207361369,204432215087791,1), (252598500,278697757026443,1),
  (259334460,516264006622118,0), (270044161,525449494422361,0), (304240860,553095983303618,1), (353637900,361569704559818,1)
])

set_option maxRecDepth 4096 in
private def orb182 : Orbit := (580103632733625, 243992232542813, [
  (32557140,328705778910263,1), (82888788,389283726264278,1), (114511320,221893046533913,0), (121183981,477476855773426,1), (162722401,313574559540751,1), (178065421,106701623846326,0),
  (228397069,198119987481106,1), (278728717,146976359955661,1), (329060365,304712581166866,0), (353637900,243992232542813,0)
])

set_option maxRecDepth 4096 in
private def orb183 : Orbit := (580103632733625, 183969420808928, [
  (50331648,43558328611643,0), (100663296,432375787283558,0), (150994944,182282227864673,0), (193471621,453475134910306,0), (243803269,374935035395611,1), (277671121,11491414732306,0),
  (303118200,432585263409053,1), (353449848,292174171211768,1), (353637900,183969420808928,0)
])

set_option maxRecDepth 4096 in
private def orb184 : Orbit := (580103632733625, 507303685811431, [
  (50331648,362269494007111,1), (100663296,189318297748816,1), (106584779,260945340454553,0), (156916427,469055007844268,1), (207248075,264011435377808,0), (257579723,426639828101423,1),
  (307911371,543475469259113,0), (353637900,507303685811431,1)
])

set_option maxRecDepth 4096 in
private def orb185 : Orbit := (580103632733625, 300942523970843, [
  (50331648,93404062414508,0), (69604920,242011361280443,1), (87016561,424964680042411,0), (119199481,245715726859111,1), (169531129,2931215913316,1), (182068441,232824535020586,0),
  (186559081,356211656903611,0), (236890729,113427145957816,0), (287222377,445758260632921,1), (322203420,159139413747068,0), (328939380,396705663342743,0), (353637900,300942523970843,1)
])

set_option maxRecDepth 4096 in
private def orb186 : Orbit := (580103632733625, 354226116903413, [
  (12796261,23045965610176,1), (19085220,543910796813138,0), (20654881,383999337088876,0), (70986529,308800320043906,1), (121318177,228613295886211,1), (170644320,378166901746388,1),
  (188606880,44837512778813,0), (221164020,129551059146263,0), (221236801,480990209016826,0), (271568449,212423314393981,0), (305436301,39006488838826,1), (322276201,66630471349951,1),
  (353637900,354226116903413,0)
])

set_option maxRecDepth 4096 in
private def orb187 : Orbit := (580103632733625, 49968270215618, [
  (7409761,443613597879961,0), (57741409,357510568766041,0), (99916740,189929781605318,0), (150248388,353841076977233,0), (172440781,482287173395536,0), (175808761,139749790257586,0),
  (181870920,83117049228968,0), (187783801,275414237701111,0), (204623701,303038220212236,0), (251475840,24185886538568,0), (252598500,547199955415868,1), (302930148,131007618054158,1),
  (353261796,461869306303523,0), (353637900,49968270215618,1)
])

set_option maxRecDepth 4096 in
private def orb188 : Orbit := (580103632733625, 528529200437993, [
  (50331648,442514424790283,0), (56398561,36569302221961,0), (80831520,478806031917968,0), (131163168,392791256270258,1), (131242561,159342557826961,0), (137230081,517226597915536,0),
  (187561729,149096901504241,0), (202078800,114169462771118,0), (207692100,408825276223118,1), (238269481,102866860248661,0), (282910320,64446294251093,0), (299641561,435582382938211,1),
  (308731500,491697223756493,1), (308997061,450929039888836,1), (353637900,528529200437993,1)
])

set_option maxRecDepth 4096 in
private def orb189 : Orbit := (580103632733625, 398426407796926, [
  (16839900,426050390308051,0), (33436919,375997745807438,1), (56881440,27651175869826,0), (97428539,22410769665038,1), (147760187,465902972617928,1), (198091835,260073263099768,1),
  (209937420,510763936675501,1), (235515719,541741640874188,0), (268072859,46351554508013,1), (299507339,188154664731788,0), (310976820,96404199008626,1), (353637900,398426407796926,0)
])

set_option maxRecDepth 4096 in
private def orb190 : Orbit := (580103632733625, 505102689223903, [
  (1219979,510874875589964,0), (4281779,274597017273464,0), (13705319,576439676241314,1), (15751260,244830666388078,1), (19590779,253414991158214,0), (22754639,569187319304489,1),
  (24285539,274495110618614,1), (27556200,312826668662278,1), (28557360,310120249747078,1), (30088260,300839465108953,1), (30545219,134455956063314,0), (30618000,496040275989028,1),
  (31837979,140626161379589,0), (36430679,391534903713839,1), (38063639,94011145832489,0), (42899220,100428936465628,0), (45854219,415936694852564,0), (45961020,283642543792378,0),
  (47900160,478706439268828,1), (48916019,28327454083814,1), (50961960,384479178766453,1), (52492860,97757526299203,1), (56434439,265323511682114,0), (57965339,550734935729864,1),
  (61270020,39503314958878,0), (62694119,554056607408189,0), (62766900,528140872266778,0), (64740060,174842631646453,1), (66270960,493446508988203,1), (68579579,483250893078839,1),
  (71743439,370250970943739,1), (73274339,403443424237739,1), (78109920,315743140070128,1), (79077060,558736092347203,0), (84641760,356855196255328,1), (88583339,508370883499364,0),
  (90114239,541563336793364,1), (91854000,503137346594653,0), (96888960,358274610376453,1), (105666120,224354707810003,0), (107197020,290739614398003,1), (110224800,189992754334153,0),
  (110258820,45180971443378,0), (111682919,304676464896689,0), (114457979,394630231699589,1), (114506579,419704814733089,1), (120732239,448755490412114,0), (124036920,566979439509253,1),
  (125461019,98970603035189,1), (127064700,466232579445403,1), (139345920,196730725298878,0), (145124579,528672144954839,1), (146655479,233979936268964,1), (149819339,45314322907739,1),
  (151350239,204616261578614,1), (154412039,144891682789739,1), (154654920,381363746746753,1), (157716720,539355456998128,1), (160433579,53495971482839,1), (162717660,110532253389328,1),
  (163495379,372099848824589,1), (164248560,303026645354203,0), (164977679,228886336632839,1), (166508579,262078789926839,0), (172918919,446945434114064,0), (173025720,169106742787753,0),
  (174449819,127031328352814,0), (174522600,77640667362028,0), (175523760,24490454296078,1), (175980719,513330340702064,0), (176495760,203558471173828,0), (177273479,191615884038464,0),
  (177511619,117750543714689,0), (180286679,31151030989964,0), (187770960,25909868417203,1), (188300700,548995341277153,1), (189758819,4961713936064,0), (189831600,262273688809903,1),
  (189865620,445346567899003,0), (193335660,479798296285078,1), (195595679,312631769779214,1), (202112820,169325114191003,1), (206141760,91093732287328,1), (208644660,412212346979203,0),
  (209660519,209466533079689,0), (212484179,501048162443714,1), (214117139,26971125034739,0), (217178939,17690340396614,1), (218709839,176992279067489,0), (220483620,32733801458128,1),
  (221980500,521371358766028,1), (229275479,8767962156839,0), (230957039,165091037590364,1), (232487939,551390049939614,1), (234261720,403200887071753,0), (238747619,7800542178314,1),
  (240278519,419321451602939,0), (240351300,510889531410028,1), (242324460,384588364468078,0), (254129400,326474881365403,1), (257191200,207025723787653,0), (259893479,42069601152464,1),
  (262955279,285007787268089,0), (266410620,6529233068128,1), (267941520,375576904560628,1), (269472420,114077149168753,0), (272500200,189883568632528,0), (275202479,575769310695464,0),
  (276781979,104376508440089,1), (278414939,487843971593864,0), (283250520,282769058179378,1), (284217660,147433554325828,0), (287736419,540299209003439,1), (292090979,385857247229339,1),
  (293621879,242496420995714,0), (300090420,559008883290628,0), (302588460,86507932819078,0), (303118200,256486846623778,0), (306622260,272236277495953,0), (307399979,440340912340214,0),
  (316366560,356087430131203,1), (318427200,163679000242528,1), (319885319,531127610066939,1), (319958100,532726671735028,1), (321178079,234635050478714,0), (323462160,548476102607203,0),
  (324993060,34757376461578,1), (325770779,81993439606964,0), (327253079,14445618641339,0), (327403739,440239005685364,0), (330465539,153517353218114,0), (333663419,300199851130064,1),
  (333770220,531384900779503,0), (335267100,439918825353778,1), (336725219,89143889888939,1), (337240260,439727143788703,1), (341031179,161846315835089,0), (341832960,310997201572828,0),
  (344243639,578358918240989,1), (350046360,328463447620078,0), (351577260,92185589303578,1), (353637900,505102689223903,1)
])

set_option maxRecDepth 4096 in
private def orb191 : Orbit := (580103632733625, 92247703836058, [
  (7076279,253066844749604,0), (8607179,59262224365229,1), (10138079,243786060111479,1), (22385279,130997230332854,0), (23916179,391186757305229,1), (25447079,197382136920854,1),
  (30618000,7519599375058,1), (71374079,133836058575104,0), (78075900,451250290779058,1), (94915800,147386483156683,1), (105053879,410075883686354,0), (113286600,136904655800683,0),
  (118831979,380923301352479,1), (137202779,224351005222229,1), (138733679,106212076063979,1), (160744500,504969655978558,0), (169351679,215179406285729,1), (174522600,93557932255558,0),
  (186191579,353299318841354,1), (189831600,177303365401933,0), (191362500,369797757366808,0), (192893400,158741796125683,0), (199969679,122371559904479,0), (201500579,458226778102979,0),
  (223511400,149679382890808,1), (232118579,541972211249354,1), (235180379,154362970480604,1), (241882200,38309967233308,0), (254129400,518945425786558,0), (257191200,122055400379683,0),
  (264267479,154472156182229,1), (270969300,215081618164183,0), (272500200,458019804279808,1), (286278300,147495668858308,1), (289340100,154155996657433,1), (299478179,514348228738229,1),
  (318427200,129152470985308,0), (346936079,105666147555854,0), (352107000,101528488474183,0), (353637900,92247703836058,1)
])

set_option maxRecDepth 4096 in
private def orb192 : Orbit := (580103632733625, 82121576939911, [
  (6368339,466358861932718,0), (20207880,347311809046711,1), (70539528,346046070095416,1), (116382420,40992536312236,0), (126492959,158811856642193,1), (176824607,292915455470483,1),
  (227156255,357800774561348,1), (227532359,241683804175568,1), (234268319,479250053771243,0), (280290780,193845239540461,1), (284781420,317232361423486,0), (329694419,267466187852618,1),
  (353637900,82121576939911,1)
])

set_option maxRecDepth 4096 in
private def orb193 : Orbit := (580103632733625, 184704396560438, [
  (50331648,11406571033703,0), (50519700,516192186693938,1), (100851348,342894361167203,1), (108936781,56784347412301,0), (114511320,162605210551538,1), (125776681,84408329923426,0),
  (133635301,445361701402126,0), (150475201,472985683913251,1), (151559100,18960501493688,0), (165818221,266112748218826,0), (184116240,103674047861138,1), (207531720,487515861991913,1),
  (209976181,222528242479051,1), (228794101,269971336252126,1), (234635940,435161837994638,0), (250017721,404232660774451,0), (266070420,576964948218413,1), (294175681,360648155034676,1),
  (303118200,433320239160563,0), (353449848,260022413633828,0), (353637900,184704396560438,1)
])

set_option maxRecDepth 4096 in
private def orb194 : Orbit := (580103632733625, 150122431911961, [
  (20146439,466948464721493,0), (58004100,245271705005836,1), (108335748,362472452317666,0), (126799139,264372592973243,0), (177130787,15561936202658,0), (180374040,562026704466736,0),
  (221102579,109678290910943,1), (227838539,347244540506618,1), (243243000,549135512628211,1), (264573540,120042984288736,0), (271622279,441166081044443,1), (321953927,192355424273858,0),
  (353637900,150122431911961,1)
])

set_option maxRecDepth 4096 in
private def orb195 : Orbit := (580103632733625, 100259390153431, [
  (7076279,408018480543428,0), (57407927,366202076913518,0), (107739575,117593409498683,1), (158071223,426967385206298,0), (208402871,202160965979363,1), (258734519,104885592685628,0),
  (309066167,426953490711593,1), (353637900,100259390153431,1)
])

set_option maxRecDepth 4096 in
private def orb196 : Orbit := (580103632733625, 425607569170538, [
  (8019000,183568865263538,1), (27104220,373253545173263,1), (36571381,38279277403876,1), (53411281,65903259915001,1), (59291881,407037520131751,1), (74634901,200164584437326,1),
  (77623920,124637702573138,0), (101039400,508479516703913,1), (109058400,266440812796913,1), (158834401,338284496992951,1), (202078800,11247831503663,1), (221810281,342143085026251,1),
  (244530781,130797695020501,1), (294862429,197758461491281,1), (345194077,493606993730086,1), (353637900,425607569170538,0)
])

set_option maxRecDepth 4096 in
private def orb197 : Orbit := (580103632733625, 337629105486181, [
  (50331648,231574209161986,1), (100663296,49451413967191,1), (101992079,439463962611428,0), (152323727,85813195140518,1), (185238900,61389280374931,0), (203031479,522335910144803,0),
  (253363127,168685142673893,0), (303694775,573552899484683,0), (353637900,337629105486181,0)
])

set_option maxRecDepth 4096 in
private def orb198 : Orbit := (580103632733625, 158892389223076, [
  (44157960,115307883483301,1), (61979699,532089624850538,1), (81064919,141670672026638,1), (84199500,297012301778701,0), (112499399,283473782250413,0), (131584619,473158462160138,1),
  (149547179,139829073192563,0), (169895880,89525499806251,1), (205519799,28280800957163,1), (229396860,419171691105676,1), (231374880,438990802367626,0), (232624019,556030409693513,0),
  (250586579,222701020725938,0), (252598500,573252126889951,0), (254095380,227645412361876,0), (304427028,413836965007156,0), (353637900,158892389223076,1)
])

set_option maxRecDepth 4096 in
private def orb199 : Orbit := (580103632733625, 298416258883513, [
  (1530900,490910650848388,1), (2694179,106005235595144,1), (5068980,387070195905163,0), (6708539,3038266264919,1), (7042140,512987999716963,0), (18615539,219165296759294,0),
  (19534079,244125148150769,0), (19901700,556094514718513,1), (20146439,101026367601044,0), (22113000,248433471028513,1), (22351140,445402050411088,1), (23643900,37377509787388,0),
  (23882040,209124192094588,0), (32393639,38681331973169,1), (34264739,247395866501669,1), (34843079,197721224960144,0), (35795639,280588319795669,1), (38952900,524673296139763,0),
  (39191040,141538242788713,0), (45797519,406646851845119,0), (50764439,209993697822794,1), (51682979,335841137515769,1), (52295339,495405121870544,0), (52635539,418708232351294,1),
  (54057780,544079234841913,1), (55792800,220809488517388,1), (56030940,417778067899963,1), (57323700,9753527276263,0), (61106519,461130516955994,1), (62637419,544766764400744,1),
  (64542539,559169571619544,0), (66073439,314921157084419,1), (66413639,187780473414419,0), (67604339,348113610378419,0), (69475439,556828144906919,1), (72870840,113914260277588,0),
  (81137700,336194511645763,1), (82300979,545696056039019,1), (82913339,453041069640044,0), (83831879,225781950277769,1), (84675780,55800777174913,1), (86206680,223073272064413,0),
  (86410800,60415692830263,0), (87941700,691114041388,1), (94786319,157266709333619,0), (96317219,240902956778369,1), (96691439,398666590230794,0), (99508500,275268890139013,1),
  (100093439,464020298525669,1), (113531339,536786502786419,0), (115062239,393425676552794,1), (118355580,28176794663788,1), (118559700,369957156937138,1), (120090600,32791710319138,0),
  (121621500,553170764263888,1), (125404319,89680760027744,0), (131657400,4706721512263,0), (135304139,496011709101794,0), (137168640,1562173305463,0), (143775119,412324508329619,1),
  (146598779,224690093261519,1), (149177700,7788184647013,0), (157553219,559725205523369,0), (160744500,156256475367763,0), (162275400,222641381955763,1), (163806300,213360597317638,0),
  (165813480,169244721163288,0), (167786640,169053039598213,0), (169317540,462435019864588,1), (174393119,117741485345369,0), (177454919,108460700707244,0), (177829139,266224334159669,0),
  (179115300,498881207067013,1), (180646200,489600422428888,0), (182653380,445484546274538,1), (184626540,445292864709463,1), (189702119,575775503662244,0), (191233019,255861397900994,1),
  (194424300,128632492856638,0), (194900580,346016372094163,0), (196431480,8850925476163,1), (197962380,529229979420913,0), (208072919,393981310456619,1), (212795100,471257224555888,0),
  (213039839,121662465208169,1), (213271380,285090750587413,0), (213475500,374652142107013,0), (214802280,225366171798538,1), (221851019,440494419348869,0), (226205579,260830560499394,1),
  (228348839,100480439092919,1), (228580380,318392389583038,1), (229267379,49774599258269,0), (230111280,561330575698663,0), (230219939,309194973621419,0), (231750839,468496912292294,0),
  (232084440,208032335078338,1), (238690919,578614331904494,1), (242126939,247881136286669,0), (243657839,54076515902294,1), (243889380,250806440277163,1), (246951180,257466768076288,0),
  (247393440,115224488697088,1), (250217100,505019869847263,1), (257191200,101226881748763,0), (258722100,268499376638263,0), (260837939,14611950637169,1), (262464300,329886004440763,1),
  (267295140,499012229908963,0), (270839819,392889453440369,1), (273663479,154811244221519,1), (273901619,106167800973119,0), (275194379,238447491666269,0), (276725279,95086665432644,1),
  (277569180,223182457766038,0), (277773300,438853334662513,1), (279208739,539030875542044,1), (282604140,456648177678463,1), (286148819,245597941948244,0), (291347280,442318160927413,1),
  (291455939,199244972085044,0), (292034279,376567404221894,1), (294409080,499422282877288,0), (294517739,290851775748419,1), (302988719,383717854503869,1), (308874179,514687316777519,1),
  (323019900,307478672118388,0), (323496180,323087374752913,1), (325135739,475484797196294,0), (325714079,72703596599519,1), (326557980,481079085004288,1), (328531140,203446535610088,1),
  (335137619,46661593587494,1), (338199419,365265470929244,1), (338328900,214670825737138,1), (353637900,298416258883513,0)
])

set_option maxRecDepth 4096 in
private def orb200 : Orbit := (580103632733625, 415117262052001, [
  (48541799,413011698658313,1), (53994719,550079269023038,0), (81098939,497725245025763,1), (84199500,553237174607626,1), (134531148,507845854106281,1), (145678500,322598844435376,1),
  (162518400,350222826946501,0), (205553819,384335373956288,0), (211060080,413275663217926,0), (213572819,142296670049288,1), (227899980,440899645729051,0), (250620599,578755593725063,0),
  (264092519,473784460182788,0), (284781420,70124413801951,0), (335113068,411468848456356,0), (353637900,415117262052001,0)
])

set_option maxRecDepth 4096 in
private def orb201 : Orbit := (580103632733625, 313026920129678, [
  (50331648,149686830591143,1), (90901321,284237297391556,0), (141232969,175889501333236,0), (191564617,62553698162191,0), (241896265,91603651438171,0), (292227913,56238739952176,0),
  (342559561,290153686520206,1), (353637900,313026920129678,0)
])

set_option maxRecDepth 4096 in
private def orb202 : Orbit := (580103632733625, 550178842665961, [
  (11975040,105739657375861,1), (20554679,451320351295568,1), (27290639,108782968157618,0), (72197039,145614944839118,0), (77810339,440270758291118,0), (84199500,108195122487961,0),
  (91683900,120472448048461,0), (142015548,460084469570416,0), (192347196,143524959488146,0), (242678844,361437060388276,1), (243243000,369088290648586,0), (252598500,384434947599211,1),
  (274275839,311358839905868,0), (324607487,493613333150783,0), (324795539,62742997305743,1), (353637900,550178842665961,1)
])

set_option maxRecDepth 4096 in
private def orb203 : Orbit := (580103632733625, 107138089355806, [
  (50331648,46941187714111,0), (100663296,229389450245191,0), (103522979,64083520424678,1), (153854627,242385491270768,0), (204186275,351469182379433,0), (254517923,371937791587298,1),
  (304849571,112737876348488,1), (353637900,107138089355806,0)
])

set_option maxRecDepth 4096 in
private def orb204 : Orbit := (580103632733625, 546263847797176, [
  (50331648,438964234474456,0), (56881440,175488615870076,0), (85487519,180773711301938,0), (135819167,46455181255328,1), (136007219,512261501435438,1), (168564359,16871415069263,0),
  (204056820,317467116459001,1), (242499539,152097386599913,0), (269438400,408143935241551,1), (319770048,300844321918831,0), (353637900,546263847797176,1)
])

set_option maxRecDepth 4096 in
private def orb205 : Orbit := (1826252177124375, 937687255327831, [
  (10448881,1386618942204512,1), (18711000,1459473591649081,0), (26730000,378630466412206,0), (31832881,492128079939512,0), (37422000,155007750845956,0), (46872961,1494454785044237,0),
  (47870881,1647512110365137,0), (56133000,676794087167206,0), (58099561,1390097517779987,1), (64152000,1422203139054706,1), (66581881,864832605883262,0), (73745521,1441779212044187,1),
  (74844000,1198580423488456,1), (77808481,760475338619012,1), (93555000,1720366759809706,1), (96519481,1804048011261512,1), (106748161,1546633418676362,0), (111488281,447403536826262,1),
  (112266000,415900919006581,0), (114232561,868311181458737,1), (115230481,1021368506779637,1), (121716961,189988944241112,1), (129878521,919992875722937,0), (130977000,937687255327831,0)
])

set_option maxRecDepth 4096 in
private def orb206 : Orbit := (1826252177124375, 1444872806923562, [
  (4500479,1313043434025331,1), (18711000,662193302441687,0), (19031760,1233176636187512,0), (29260440,975762043602362,1), (31230479,753986645109706,1), (37422000,1705765975084187,1),
  (41922479,530363929543456,1), (47971440,193082539120487,0), (48969360,346139864441387,1), (51713640,767047509073862,0), (60633479,1052150265864706,0), (78906960,1285355269819637,1),
  (79344479,1573936602185956,0), (87363479,493093476949081,1), (98055479,269470761382831,0), (104104440,1497548379923612,0), (106074479,1014879813270331,0), (107846640,245261172752612,0),
  (116766479,791257097704081,0), (130977000,1444872806923562,1)
])

set_option maxRecDepth 4096 in
private def orb207 : Orbit := (1826252177124375, 119783000257937, [
  (320760,690766334003762,1), (2313479,263136257582206,1), (3065040,1111673978636237,1), (10549440,433351741418612,0), (13005479,39513542015956,1), (14220360,474597708956387,0),
  (19031760,1734339006646262,1), (21024479,784922593903456,1), (22773960,482051799475262,1), (29260440,1476924414061112,1), (31716479,561299878337206,1), (37422000,380676168418562,1),
  (39735479,1306708930224706,0), (47971440,694244909579237,1), (48969360,847302234900137,1), (50427479,1083086214658456,1), (56453760,168979997682512,0), (58446479,2243089421581,1),
  (66682440,1737817582221737,1), (69138479,1604872550979706,1), (70424640,485530375050737,0), (78906960,1786517640278387,0), (86391360,1108195403060762,0), (87849479,300406710176581,0),
  (93555000,1685142009221687,1), (104104440,172458573257987,0), (106560479,822193046497831,0), (112586760,1473445838485637,1), (125271479,1343979382819081,1), (126557640,1789996215853862,1),
  (130977000,119783000257937,1)
])

set_option maxRecDepth 4096 in
private def orb208 : Orbit := (1826252177124375, 1305743533215137, [
  (71280,12210358506362,0), (2187119,607703801527831,0), (4490640,168249320034812,1), (20898119,1129490137849081,0), (26266680,377460793931237,0), (39609119,1651276474170331,0),
  (44977680,1421033466573737,1), (45975600,1574090791894637,0), (47628119,570433348933456,1), (52462080,742711229356112,1), (53460000,895768554677012,0), (58320119,346810633367206,0),
  (66339119,1092219685254706,1), (72171000,113089050195137,0), (74915280,533996694827612,0), (77031119,868596969688456,0), (82399680,1681926634734362,1), (85050119,1614006021575956,1),
  (93555000,1044850365054512,1), (95742119,1390383306009706,1), (98045640,1733608328998562,1), (101110680,899247130252487,0), (102108600,1052304455573387,1), (108595080,220924893034862,1),
  (112266000,262170860572637,1), (112337280,794889862988237,0), (114453119,85917465206581,1), (122472119,831326517094081,1), (130977000,1305743533215137,1)
])

set_option maxRecDepth 4096 in
private def orb209 : Orbit := (1826252177124375, 763981412815637, [
  (5880719,366403400936581,0), (11226600,659624145551387,0), (13899600,547812787768262,1), (13899719,1111812452824081,0), (22453200,555266878287137,1), (24591719,888189737257831,1),
  (28939680,1550139492872987,1), (32610719,1633598789145331,0), (40166280,1445782225608737,1), (51321719,329132948342206,1), (51392880,1341424958344487,1), (55812240,1497463919872937,0),
  (67359600,137837809230137,1), (70103880,558745453862612,1), (80724719,627296569097206,0), (93555000,503088244655012,1), (99435719,1149082905418456,0), (107454600,286919619607637,1),
  (111945240,975677583551687,0), (115010280,141316384805612,0), (118146719,1670869241739706,1), (122494680,1289246324712362,0), (130977000,763981412815637,1)
])

set_option maxRecDepth 4096 in
private def orb210 : Orbit := (1826252177124375, 216879648433456, [
  (14894161,836137794713237,0), (18711000,738665984754706,1), (19634281,1563160089987512,0), (22378561,157815557495612,0), (37422000,1260452321075956,0), (38345281,780480585505637,0),
  (48573961,523065992920487,1), (49571881,676123318241387,1), (52316161,1097030962873862,1), (56133000,1782238657397206,1), (57056281,1824053258148137,1), (67284961,1566638665562987,1),
  (74844000,477772816594081,0), (75767281,1041373753666262,0), (79509481,1615338723619637,0), (82863000,1223181868481581,1), (94157521,1513963092562937,0), (112266000,1521345489236581,1),
  (124415881,1197909654562637,0), (130977000,216879648433456,1)
])

set_option maxRecDepth 4096 in
private def orb211 : Orbit := (1826252177124375, 965065079975012, [
  (10228680,707650487389862,0), (10497719,1020035804735956,1), (22453200,756350545446512,1), (29208719,1541822141057206,1), (39900719,1318199425490956,0), (40166280,1646865892768112,1),
  (47650680,968543655550487,1), (48648600,1121600980871387,1), (55812240,1698547587032312,0), (58611719,13733584687831,1), (66361680,185864151068612,0), (77322719,535519921009081,1),
  (77588280,81506883804362,1), (96033719,1057306257330331,0), (97297200,1278136881767762,1), (103783680,446757319229237,1), (104781600,599814644550137,0), (107454600,488003286767012,1),
  (112266000,1747744584456887,1), (114744719,1579092593651581,0), (116008200,495457377285887,0), (130977000,965065079975012,1)
])

set_option maxRecDepth 4096 in
private def orb212 : Orbit := (1826252177124375, 6669386344637, [
  (3839519,213786053554081,0), (6486480,1001542000930487,1), (14968800,476277089033762,1), (22550519,735572389875331,0), (25197480,218862496448612,1), (26195400,371919821769512,1),
  (30569519,1480981441762831,1), (33679800,1519849761676262,1), (41261519,1257358726196581,0), (43908480,1262435169091112,1), (49280519,176515600959706,1), (59972519,1779145062517831,1),
  (66290400,521001632147012,1), (66361680,1053720634562612,0), (71101800,1780742929836887,0), (78683519,474679221714706,1), (81330480,1523328337251737,1), (89492040,427080091609187,1),
  (97394519,996465558035956,0), (101039400,893706158090762,1), (103712400,781894800307637,1), (108203040,1470652764251687,1), (116105519,1518251894357206,1), (124124519,437408769120331,0),
  (130977000,6669386344637,1)
])

set_option maxRecDepth 4096 in
private def orb213 : Orbit := (1826252177124375, 1569811809013456, [
  (4688161,1752873077301362,0), (8019000,488968683776581,0), (12172561,1074550840083737,1), (18711000,265345968210331,0), (31881481,444928660922762,1), (37422000,787132304531581,1),
  (46529521,343553029866062,0), (56133000,1308918640852831,1), (57078961,657121771026737,0), (76787881,27499591865762,0), (88014481,1749394501725887,0), (102983281,392750027290637,1),
  (112266000,1048025472692206,1), (116954161,709300404658862,0), (125436481,184035492762137,1), (130977000,1569811809013456,0)
])

set_option maxRecDepth 4096 in
private def orb214 : Orbit := (1826252177124375, 1386825181863137, [
  (2744280,1807732826495612,0), (10228680,1129410589277987,0), (10983719,1383164917957831,0), (28939680,346731084796112,1), (29694719,78699077154706,1), (37422000,1647718350023762,1),
  (48405719,600485413475956,0), (67116719,1122271749797206,0), (70103880,1181589222910112,0), (74523240,1337628184438562,0), (85827719,1644058086118456,0), (86070600,1804254250920137,0),
  (88814880,398909718428237,0), (97297200,1699896983655887,0), (104538719,339592245315331,0), (112557719,1085001297202831,1), (123249719,861378581636581,0), (123492600,238895241956387,1),
  (130977000,1386825181863137,1)
])

set_option maxRecDepth 4096 in
private def orb215 : Orbit := (1826252177124375, 1325338264971737, [
  (4157039,45700731774706,0), (8482320,800073353075012,1), (12176039,791109783662206,1), (18711000,542658760489862,1), (22453200,1116623730443237,1), (22868039,567487068095956,0),
  (26872560,1272662691971687,1), (30887039,1312896119983456,0), (41164200,333944225961362,1), (41579039,1089273404417206,1), (48648600,1481874165868112,1), (64615320,278287016753762,0),
  (68357520,852251986707137,1), (78514920,62118391706387,1), (78586200,594837394121987,1), (79001039,306593899935331,1), (83005560,750876355650437,0), (97297200,1638410066764487,1),
  (116423039,1350166572577831,1), (124442039,269323447340956,0), (130977000,1325338264971737,0)
])

set_option maxRecDepth 4096 in
private def orb216 : Orbit := (2900518163668125, 292849836771214, [
  (50331648,367412841389134,0), (100663296,1830977898158404,0), (126819961,1273691539153478,0), (177151609,2210599905876443,0), (196465500,615129632734339,1), (246797148,689692637352259,0),
  (297128796,2153257694121529,1), (347460444,2432232371108899,1), (392931000,937409428697464,0), (443262648,1011972433315384,1), (493594296,2475537490084654,0), (518022421,1696586941257653,1),
  (537588781,1514531742231953,1), (545946361,1875280491617978,1), (547817461,1826171189375978,1), (576298800,464732394618214,0), (626630448,2472974175014884,1), (634885981,1861366189316078,1),
  (685217629,1122419617030793,0), (721829761,159524244538103,1), (772161409,1096432611261068,0), (800415961,997451714042228,1), (850747609,1934360080765193,0), (901079257,2487842064575858,1),
  (943034400,2419896490127839,0), (993366048,2494459494745759,1), (1043697696,1057506387846904,0), (1094029344,1336481064834274,0), (1142827261,712003894760603,0), (1165695300,1431571782507589,0),
  (1191618421,1420347116146403,1), (1221413461,1549931364264728,0), (1271745109,2486839730987693,1), (1322076757,139803551130233,0), (1362160800,1753851578470714,0), (1412492448,861575195199259,1),
  (1462824096,1358300864079154,0), (1513155744,670436153177149,0), (1563487392,1793300858018119,0), (1572574381,1283454936146828,1), (1573180261,1018937033773103,1), (1623511909,22166624717318,0),
  (1632182281,1790771567343203,1), (1682513929,2018664382947293,1), (1732845577,1863130815639083,1), (1768189500,292849836771214,1)
])

set_option maxRecDepth 4096 in
private def orb217 : Orbit := (2900518163668125, 2207421114765589, [
  (50331648,940637774920384,1), (63712861,396360163107353,0), (65583961,347250860865353,1), (115915609,722398792727693,0), (150781381,431555163047453,1), (196465500,2529700910728714,0),
  (246797148,1262917570883509,0), (288387421,2289465301081403,1), (338719069,2701445209625243,0), (389050717,2741463233927408,0), (392931000,2851980706691839,1), (443262648,1585197366846634,1),
  (493594296,2681898466155904,0), (543925944,2364719212270774,1), (576298800,2379303672612589,0), (589396500,273742338986839,0), (639728148,1907477162809759,1), (669949261,1888055218708103,1),
  (720280909,329524374791693,0), (770612557,1299549810301733,0), (820944205,2148196056011723,0), (871275853,1372946598162038,1), (913192261,1304882254584353,1), (943034400,1433949604454089,0),
  (992776381,1536514463492453,1), (1043108029,1202646844235918,1), (1078846981,2178004724028578,1), (1129178629,877297716882668,1), (1158306361,672599988218603,0), (1165695300,445624896833839,0),
  (1216026948,1112520332767384,0), (1247245981,658685685916703,0), (1297577629,2258496842438918,0), (1347909277,585827951051333,0), (1362160800,767904692796964,0), (1382980921,2565705126192653,1),
  (1402547281,2383649927166953,0), (1413773881,2088994113714953,0), (1464105529,1755126494458418,0), (1499844481,2730484374251078,0), (1511338381,357014257858703,1), (1561670029,575626288824668,0),
  (1612001677,422276435548958,1), (1662333325,147547392473198,1), (1712664973,1149440809505888,0), (1762996621,2124048441723653,0), (1768189500,2207421114765589,1)
])

set_option maxRecDepth 4096 in
private def orb218 : Orbit := (2900518163668125, 2484792282105578, [
  (50331648,2173853660190293,0), (100663296,780154236454583,0), (150994944,285416004604448,0), (201326592,2362788582643388,1), (251658240,354442846466153,1), (277530419,1742387079800089,0),
  (327862067,1205510155318009,1), (333928980,101558768719853,0), (384260628,1466475085812818,1), (409770900,431409582111953,0), (460102548,120470960196668,0), (510434196,1627289700129083,1),
  (558603540,1994663906693903,0), (586527480,2173357457054228,1), (636859128,637755610479068,0), (673596000,2208552456994328,0), (675467100,2159443154752328,1), (683559119,281385338100589,0),
  (733890767,711347801507884,1), (784222415,214483585600279,0), (830768400,983889232334453,0), (880024619,603665134063714,1), (930356267,1033627597471009,0), (940165380,1593253824320603,0),
  (990497028,57651977745443,0), (1040828676,339807493017983,1), (1076490119,925944930026839,1), (1096464600,2711922804974828,1), (1146796248,1434144795170168,0), (1183408380,1010080860196853,0),
  (1192763880,764534348986853,1), (1243095528,2129450666079818,0), (1259857919,453267895947589,1), (1272955619,1248224725989964,0), (1323287267,1678187189397259,0), (1349063100,1883203329641078,0),
  (1399394748,605425319836418,0), (1449726396,1145404671879458,0), (1500058044,2584345215808073,1), (1550389692,794360242289513,0), (1600721340,719693281891028,0), (1604405880,1562560510419353,0),
  (1613155500,1581531901583078,1), (1626593519,2408431991457214,1), (1676925167,2838394454864509,1), (1727256815,2341530238956904,0), (1768189500,2484792282105578,0)
])

set_option maxRecDepth 4096 in
private def orb219 : Orbit := (2900518163668125, 2282640212636228, [
  (50331648,938113343904818,1), (53826239,2530974743914339,0), (78586200,220049518472228,1), (128917848,1776040813408943,0), (179249496,1160143932815858,1), (229581144,2211329655040223,1),
  (237194039,2058297709835089,1), (250291739,2853254539877464,0), (300623387,2836101555130384,1), (301389660,2162263958688278,1), (351721308,854569066638368,0), (402052956,275504162726783,1),
  (420997500,2835119862858728,1), (471329148,1490592994127318,1), (489355020,460889721550703,1), (539686668,1307865465368543,0), (590018316,2883471197324708,1), (603929639,1112943641676589,0),
  (654261287,1095790656929509,1), (704592935,2410317230980654,0), (722387160,2714743608910778,1), (772718808,1407048716860868,0), (823050456,827983812949283,0), (826590539,124618934056339,1),
  (876922187,2041144725088009,0), (927253835,2388831911249779,0), (977585483,371085354555274,1), (1005778620,1409313121099328,0), (1023056039,446898730019464,0), (1073387687,2363424521051134,0),
  (1123719335,2711111707212904,1), (1143384660,366705095465153,1), (1173179700,496289343583478,0), (1223511348,2052280638520193,0), (1260248220,531484343523578,0), (1310579868,411620699452043,1),
  (1356547500,1484614051203728,1), (1406879148,1106926570361693,1), (1429084739,1886415151988089,0), (1479416387,1869262167241009,0), (1529748035,283270577624029,0), (1580079683,2132881572487024,1),
  (1630411331,611268583970494,1), (1680742979,1201291633508689,1), (1731074627,1557606035428984,0), (1768189500,2282640212636228,1)
])

set_option maxRecDepth 4096 in
private def orb220 : Orbit := (2900518163668125, 2798952474701828, [
  (50331648,2730952038902168,0), (74674019,2179142018044714,0), (75449880,570062482648103,1), (125781528,658597947744818,0), (176113176,558603507329858,0), (226444824,635306842551098,0),
  (252598500,1970232999368078,1), (253204380,1705715096994353,0), (297334919,1190817310424464,1), (312206400,2477549630564453,0), (362538048,1857069544542293,0), (412869696,1048059553008458,1),
  (463201344,415747337110823,0), (493800419,1513097106387589,1), (544132067,2283173030356759,1), (564804900,1648830155230703,1), (576031500,1354174341778703,1), (626363148,733694255756543,1),
  (674201880,2258194747216853,1), (724533528,413051436534818,0), (774865176,1279896384009233,0), (825196824,2323439107119848,0), (875528472,1502331654587663,0), (899829119,52095364688089,0),
  (926800380,1429475271883103,1), (977132028,2484850124869193,1), (996031080,2512949252597228,1), (1046362728,2601484717693943,1), (1096294619,374375160651214,1), (1146626267,2111290472509759,0),
  (1196957915,112576930750279,1), (1218834540,1554645529145153,0), (1269166188,1680012970923368,0), (1292760119,696654956614339,0), (1335698100,1719424777203578,1), (1338442380,2227501433315603,0),
  (1388774028,2316036898412318,0), (1439105676,2216042457997358,1), (1476127919,223977922535089,1), (1489225619,1018934752577464,0), (1539557267,2755850064436009,1), (1589888915,757136522676529,1),
  (1639832040,2107125179367653,0), (1659398400,1925069980341953,0), (1670625000,1630414166889953,0), (1720956648,1009934080867793,1), (1768189500,2798952474701828,1)
])

set_option maxRecDepth 4096 in
private def orb221 : Orbit := (2900518163668125, 427502351559728, [
  (50331648,1215372235564568,1), (100663296,438972373582733,0), (150994944,504211210133348,0), (174012300,1661373570389978,0), (222803460,2369716791775778,1), (234472439,2580399471516589,1),
  (242369820,2187661592750078,0), (253596420,1893005779298078,0), (303928068,1971860112184043,1), (354259716,486444699083333,1), (404591364,2743186148183198,1), (454923012,590158716761513,1),
  (457133339,1592074763896339,0), (507464987,1525242284909884,1), (557796635,462796134584779,1), (595009800,2213853220612478,0), (604365300,1968306709402478,0), (653598839,1914354559859464,1),
  (663367320,2740141242972578,0), (671724900,200371828690478,1), (673596000,151262526448478,0), (723927648,939132410453318,1), (760664520,186457526388578,1), (810996168,2198990635053293,1),
  (861327816,2647253997731333,1), (911659464,1036637895273698,1), (915965820,1911421767638828,0), (966297468,1990276100524793,0), (1016629116,504860687424083,1), (1059627539,453352818159964,0),
  (1064798460,574157928552653,1), (1115130108,1398859789238993,0), (1165461756,659291903938658,1), (1179790920,788046478853078,0), (1230122568,866900811739043,0), (1256093039,775632614123089,0),
  (1268605800,1937613395501228,0), (1277355420,1956584786664953,0), (1277961300,1692066884291228,1), (1317396960,2645956616887028,1), (1367728608,570140313905243,0), (1418060256,2731090592273033,0),
  (1434260520,2810735864945453,0), (1452558539,1097912410086214,1), (1502890187,1997919318989134,1), (1553221835,1902312556553404,1), (1589561820,1635181942527578,1), (1635926339,625235376006964,0),
  (1649024039,1420192206049339,1), (1699355687,2320199114952259,0), (1749687335,2224592352516529,0), (1768189500,427502351559728,1)
])

set_option maxRecDepth 4096 in
private def orb222 : Orbit := (2900518163668125, 2605466745890453, [
  (17957819,2532163654887589,0), (68289467,2327757191853634,1), (118621115,2492012399285404,1), (135734940,1611968022498278,0), (165529980,1741552270616603,1), (214423319,2854443450850714,1),
  (264698280,2039277415458728,1), (315029928,1317654974497943,1), (332057880,271342534746728,0), (382389528,2450238257454068,0), (432721176,1517156913640358,1), (483052824,1448643265700348,0),
  (516690900,1475075842498703,0), (567022548,2530596276420293,0), (586527480,2294031920839103,0), (636859128,605570091988943,1), (687190776,1606167523953983,0), (737522424,570814488124598,1),
  (787854072,238858978872413,0), (816917519,1715721505114339,1), (867249167,2478154429969759,1), (917580815,708730861622779,1), (937688400,2027555492721203,0), (977729940,2716927322943278,1),
  (1005653880,2895620873303603,1), (1013383019,2038001301077464,0), (1063714667,2800434225932884,0), (1092722400,30297709575578,0), (1094593500,2881706571001703,0), (1144925148,2417907966811418,1),
  (1195256796,1742650459768208,1), (1209848519,2360281097040589,0), (1260180167,222195858227884,1), (1310511815,1353290453549029,1), (1358685900,2580035142943703,0), (1359291780,2315517240569978,0),
  (1409623428,1593894799609193,0), (1426651380,547582359857978,1), (1476983028,2726478082565318,0), (1513719900,582777359798078,1), (1563486419,619970198839714,1), (1613818067,1382403123695134,1),
  (1664149715,2513497719016279,1), (1679249880,2619381048192353,1), (1681120980,2570271745950353,0), (1731452628,881809917100193,0), (1768189500,2605466745890453,0)
])

set_option maxRecDepth 4096 in
private def orb223 : Orbit := (2900518163668125, 2483700425089328, [
  (50331648,2344729283233418,0), (88814880,732749178069353,0), (137606040,1441092399455153,1), (157172400,1259037200429453,1), (167401080,1570676647573478,1), (217732728,2140721056836443,0),
  (265963500,2132919694789328,1), (316295148,2546428203155918,0), (331452119,2482569082860589,0), (381783767,1387753223074759,0), (432115415,225948084270904,0), (482447063,952038209412649,0),
  (527917619,2804848878823714,1), (578249267,1710033019037884,1), (628580915,548227880234029,0), (678912563,1274318005375774,0), (724383119,226610511118714,1), (774714767,2032312815001009,1),
  (811202040,1164852574343903,1), (861533688,1771728960288368,1), (907750919,2654451640707589,1), (920848619,548890307081839,1), (928065600,1329631822402328,1), (940165380,1592161967304353,0),
  (990497028,228527600788568,1), (999167400,2363996500874453,0), (1007524980,2724745250260478,0), (1057856628,1361110883744693,1), (1094593500,2759940250200578,1), (1144925148,2620969108344668,0),
  (1192158000,1027960394344328,1), (1192763880,763442491970603,1), (1243095528,2300326289122943,1), (1274486519,1709097572549089,1), (1324818167,614281712763259,1), (1375149815,2352994737627529,1),
  (1425481463,178566699101149,0), (1475813111,456880001872744,0), (1497147419,720772864928839,0), (1514593080,1018196997350978,0), (1564924728,1588241406613943,0), (1615256376,1545569459552108,1),
  (1665588024,2803116157847723,1), (1681120980,2448505425149228,0), (1693612919,1043052660891964,1), (1743944567,1881915576884884,1), (1768189500,2483700425089328,0)
])

set_option maxRecDepth 4096 in
private def orb224 : Orbit := (2900518163668125, 2362267245293014, [
  (1456261,2043127499247953,0), (2329441,1526047471058228,1), (6873541,2860329673936853,1), (9060660,545246517045289,1), (9983941,1767347871649478,1), (12002461,2571756139537703,0),
  (18806461,1497126200655203,1), (19656961,2056399627867703,1), (21187861,1221893310347828,0), (23859360,1198868522206414,0), (31513860,941190266371414,0), (64733461,2314381177318328,0),
  (72974401,1855811513591153,0), (80628901,2727659341066778,1), (86869141,898217554969853,1), (87601500,856535761161139,1), (96201961,1190557013981453,1), (102910500,2485040500898014,0),
  (106260541,2224132320269978,0), (106482600,2247088461823264,0), (116273761,239925636911078,1), (118219500,834698620836139,1), (121791600,1983950920907014,1), (123928261,2498977803532328,1),
  (131532660,1214554868006539,1), (133528500,1958765419065514,1), (136005361,2193100126302203,0), (142128961,494498166122078,0), (161640360,2487805729889539,0), (163073941,666210070761353,1),
  (169805160,2322243810992164,1), (171068641,2417536593081728,1), (172746961,2216356680748328,0), (174277861,2769054702374078,0), (176949360,2855215615857664,0), (186769800,1396738085823139,1),
  (194424300,1139059829988139,0), (199912860,2460509304483289,0), (200473261,1759244675022953,0), (212550361,2210023910054078,1), (221078041,294820972556228,1), (222900660,1968100854324664,1),
  (237733380,1047291731891464,1), (244163041,2017416057391853,0), (247273441,2185529108873228,0), (250262460,2049073317271039,1), (257916960,1791395061436039,1), (258477361,1387855576817828,1),
  (259572600,876807906429514,0), (263655000,2118176543438014,0), (267005041,229309551581228,0), (278964000,1855039002521764,0), (279645901,1813229089957403,0), (280880460,2027236176946039,0),
  (283216500,2664711638794264,1), (297845100,1101730451777014,0), (299931660,2733873906118414,0), (306180000,1008910473651139,0), (312932041,2812097323520603,1), (315290761,1847685093339203,0),
  (322384860,229299491776414,0), (322945261,2719532920814828,1), (330039360,1106606604333289,0), (332205300,1923559096163764,0), (333491461,221533912059578,0), (338204160,941044685435914,0),
  (339859800,152567015806264,1), (345372660,2637409205285914,1), (347949961,18751800652703,1), (360657360,1336988434762039,1), (369745441,1380284559388853,1), (377740141,1870516227940478,0),
  (379418461,2804321683998953,0), (389477041,432940885111853,1), (395697960,2575894327611664,0), (399490261,466485967782953,0), (403352460,804902247254164,1), (404907541,1283688142471853,1),
  (406132380,2566610770003339,0), (408017941,821253767068853,0), (418661460,667874191714789,0), (419221861,149689720390328,0), (420317100,2779914685753264,1), (424399500,994655673716764,0),
  (424494961,2431755806565203,0), (426315960,410195935879789,1), (432054000,736977417881764,1), (432149461,1538070838764578,1), (432735901,2603733569722403,1), (440390401,2845033970313653,1),
  (443961000,280095915304264,0), (445417261,2040397856707328,1), (457494361,95096869577828,0), (463617961,1423122558442703,1), (473676541,1952259923223728,1), (475474860,624551731658914,1),
  (475985160,2229981893119039,0), (476035261,2501161517564828,0), (482233500,2144441770551139,1), (484562941,1468724977705103,0), (492557641,445642821734228,1), (492949800,1304476167950014,1),
  (495766861,2814912697056578,1), (498948660,2213604037875289,1), (500212141,686943222325478,1), (501039961,809256280417703,0), (508258800,1671886053918139,1), (508694461,1050556681008953,0),
  (516935401,1222534444166153,1), (521401860,2609547787201414,1), (542567041,1097335879499978,1), (543913380,1837796211656464,1), (559222380,818001758478964,1), (564096960,1194695202055414,1),
  (573306541,1421808055027478,0), (581061600,269189476886389,0), (596370600,1014927818985139,0), (600453000,2256296455993639,0), (611579041,1241105718838103,0), (612360000,1799414953416139,1),
  (614689441,1661437741073228,0), (616707961,1961408067453953,0), (620014500,2802831551349889,0), (627669000,779620500238639,1), (636219360,1644892113344539,1), (644384160,848782767562789,1),
  (644434261,2639281430120453,0), (656511361,946199413744703,0), (659182860,367419404332039,1), (659693160,1216192653530914,0), (662634961,1139239734217703,0), (665039041,2435952581422478,1),
  (666837360,1244726516888914,0), (674491860,482610319546414,1), (674516160,1772112519907789,1), (677679901,362697043869278,0), (682706761,2836907550061703,1), (691234441,1426142554071353,0),
  (719966880,1460013684033964,1), (729847141,2503247368857353,0), (747804960,559234418597914,1), (753638461,2466695231085203,0), (766906261,1455708424505453,0), (772323541,2272910599194353,1),
  (773104500,297565627564264,1), (777452461,1227680152533953,0), (787511041,369613178169353,0), (788413500,1421632425793639,1), (796963860,2413013524276414,0), (804618360,263692987788289,1),
  (814046641,1122048243301103,0), (814438800,2462390533683139,0), (827581860,1886738442443914,0), (835260660,270263194055914,1), (838424401,1898939865733028,0), (850569660,1394329992285289,0),
  (852319141,1824112304749853,0), (864056041,1395412844936228,0), (865402380,1356287267490214,0), (890251441,385602817585103,1), (891324000,1544405681398639,0), (898246141,2641367281412978,0),
  (899924461,2566296854456453,0), (906728461,104462576428328,0), (908549460,2462341197921664,1), (910205100,1169425586784514,0), (914969401,2546411076369278,0), (933849000,1317906009249889,0),
  (964467000,917740412794264,1), (965873160,2006697133295914,0), (965923261,289059202642328,0), (974791141,388320328381103,1), (978000361,2883699689080328,0), (982837800,1081191408126889,1),
  (990927961,1623781614540203,1), (1003635360,1382846429444539,1), (1011314160,1910232432463414,1), (1016272861,559136101484078,0), (1017267541,788530985602478,1), (1018492380,238225682850214,0),
  (1026146880,2124408678422089,1), (1033801380,2875606305602089,0), (1045095901,2739123839737403,0), (1047885541,366528248821853,1), (1051336141,2422995878162978,0), (1056764880,1598133596589589,0),
  (1061639460,713732186397289,1), (1067472961,2271252825176453,1), (1069293960,2852134152722914,1), (1070949600,1811437512339514,0), (1088395261,492690536172953,0), (1100472361,2078455139595953,0),
  (1103654160,269006691934039,0), (1119013261,2592877506929828,0), (1126667761,1068645112244828,1), (1132085041,1885847286933728,0), (1135195441,2810617250676353,1), (1135535641,1041796752606728,0),
  (1143190141,526440240936728,0), (1143582300,2479860245943139,0), (1144868461,2216902609256453,0), (1149070860,900791556770164,1), (1151236800,2600510446238764,0), (1154927041,602178722630603,0),
  (1159913401,1818688375038653,1), (1164404160,2809922613853414,1), (1178012041,2829211748973728,1), (1185545041,180175985849978,0), (1209854880,1993385836472089,0), (1212080641,2067596419373603,1),
  (1214729460,352327514018539,0), (1216284541,504648161377478,0), (1217509380,2114036036767714,0), (1219735141,2561115790718603,1), (1221413461,594403083108953,1), (1231694100,2327339952517639,0),
  (1245347460,2600461110477289,1), (1247683500,1976841718556764,1), (1249139761,2028933358036703,0), (1251085500,26724428811139,0), (1257667441,113730420538853,1), (1258740000,2543454851267389,0),
  (1269744541,1699495023961853,0), (1278301500,1955004578231764,1), (1279707660,773990561949664,0), (1282385401,635115369423653,1), (1294506360,2184269479372039,0), (1295016660,2024166845555914,0),
  (1295939941,689684996610728,1), (1299489361,785696432355953,0), (1302671160,2144817045851539,1), (1304762461,1050010752500828,1), (1308017041,1140464231641853,1), (1311981300,1098661120386889,0),
  (1319635800,1219311320682514,1), (1334212441,130654204290728,0), (1342207141,1377542785103603,0), (1347635880,634023851240839,1), (1348112160,2048352345019039,0), (1362944880,2262528590977714,1),
  (1372484941,832718265739478,1), (1378253880,612186710915839,1), (1380479641,2205716331929228,1), (1382157961,2635083846480203,0), (1383128460,1871646552130414,0), (1384784100,326511970239514,1),
  (1397202901,849665273116778,1), (1400093100,946140826961389,1), (1404857401,82089790693028,1), (1417488660,801832915864039,0), (1418752141,2655561422624228,0), (1423056600,2064748340109514,1),
  (1442107800,2393057613151264,0), (1449762300,2639817298823764,0), (1463415660,642967719999664,0), (1468761541,406736316721853,0), (1472725800,2119001502072514,0), (1476416041,1278584144197478,0),
  (1481402401,2368984311228653,1), (1502951641,1274362297067978,1), (1506160861,743114008722203,0), (1507034041,226033980532478,1), (1508380380,1906583203680214,1), (1508856660,546503019167164,0),
  (1519674901,1053296606647403,1), (1523689380,1895664633517714,0), (1524701761,626988949171703,0), (1534302000,2346920588342389,1), (1536218460,2771336733520414,1), (1540883941,970838178295103,1),
  (1542902461,1270808504675828,0), (1544433361,57973731025328,0), (1545528600,1094633381171389,1), (1553183100,1845831008351389,0), (1557947401,1629251182719278,1), (1565601901,987785185672403,0),
  (1578233160,1191625870665289,0), (1579496641,1795724022327353,1), (1580229000,1935836421724264,1), (1583801100,1445665411895764,1), (1587978961,2159337481010828,0), (1588829461,448640171439578,1),
  (1592136000,1857283375277389,1), (1598888041,599449080089978,0), (1608901261,2146307987283578,0), (1615995360,2333307962090164,1), (1617428941,735542991293228,0), (1625423641,1730212601352353,0),
  (1631304360,2322389391927664,0), (1631328660,2224687253143414,0), (1633905961,2093826060035828,0), (1646637660,2087659197604039,0), (1647173761,73963370441078,1), (1655701441,50402713596353,0),
  (1656041641,1812647806079228,0), (1661470380,2680163899693339,1), (1680419401,2589539428511153,1), (1681653960,1910953404715414,0), (1692088380,514465507961464,0), (1696962960,638939980784164,1),
  (1699742880,2400648503533339,1), (1701628441,2254862029405103,1), (1706273100,727769423711389,1), (1710355500,1716919089966139,0), (1713705541,2579531779059353,0), (1713927600,2613952419283264,1),
  (1718105461,712626934479578,1), (1721582100,464631882795139,1), (1726346401,1767371095274903,1), (1727580960,112664898951664,1), (1729236600,963610539221389,0), (1731373261,1593282408552953,1),
  (1736891100,1084260739517014,1), (1752880500,733762505556139,1), (1754286660,939952828419664,1), (1760535000,476084249721139,0), (1761941160,556165087207789,1), (1768189500,2362267245293014,0)
])

set_option maxRecDepth 4096 in
private def orb225 : Orbit := (2900518163668125, 753507401905703, [
  (50331648,1921489108501043,1), (100663296,2568470448136583,1), (148832640,2316761726487653,1), (199164288,1330072797215243,1), (215103719,788370945979339,1), (265435367,2582608751191009,0),
  (265696200,2481540974546078,0), (316027848,2682683293252043,0), (366359496,2362825244998208,0), (398471519,315693911900089,1), (411569219,1110650741942464,1), (432224100,1011331238676203,0),
  (482555748,2179312945271543,0), (518294700,1652821499212328,1), (568626348,1853963817918293,0), (605238480,2851497718102478,0), (655570128,1827976812148568,0), (683824680,788907023938478,0),
  (734156328,2665904281652693,1), (765207119,2270858007409714,1), (815538767,1164577648953259,0), (852223680,2170106149494728,1), (902555328,1146585243540818,1), (952886976,2502582134295233,0),
  (987868019,1282533299789464,1), (1038199667,2109931717111759,1), (1088531315,325222150537279,1), (1138862963,1368496738899649,0), (1184333519,1604813095752589,0), (1234665167,2432211513074884,0),
  (1271350080,2771695101959228,1), (1321681728,2715013583894693,0), (1360289700,2757780799657328,1), (1410621348,58404954695168,1), (1460952996,2639065070109458,0), (1511284644,867945986263073,1),
  (1561616292,2563168608614513,0), (1590362219,143811354053089,0), (1640693867,1938049159264759,0), (1691025515,1120178980579654,1), (1741357163,229774793163274,0), (1768189500,753507401905703,1)
])

set_option maxRecDepth 4096 in
private def orb226 : Orbit := (2900518163668125, 2474274059515703, [
  (50331648,2369696413671668,1), (100663296,586204035134708,0), (120698219,1443121203390589,1), (171029867,1632329194714759,0), (176756580,1315703770789853,1), (227088228,2886981063954068,1),
  (263825100,1350898770729953,0), (314156748,1246321124885918,0), (361995480,2254919176168103,0), (412327128,925678305664193,0), (420997500,126235546070078,0), (431226180,437874993214103,0),
  (474336119,2603328468857839,0), (518294700,473069993154203,0), (568626348,2302171123088918,1), (618957996,2452357520330708,0), (669289644,1082495889956198,0), (696997019,1615003761237589,0),
  (747328667,837372364672384,0), (797660315,795266596032904,0), (847991963,1769754192371524,1), (893462519,1937283557200714,1), (943794167,1159652160635509,1), (994125815,1117546391996029,0),
  (1044457463,2092033988334649,0), (1075027140,32050919984528,0), (1125358788,673320801940868,1), (1175690436,2536194114872408,0), (1226022084,2879019400187648,1), (1276353732,50241661408838,1),
  (1299491219,476281815501214,0), (1347192000,1921794409293203,1), (1357420680,2233433856437228,0), (1358418600,1627138595841203,0), (1408750248,1522560949997168,1), (1459081896,2639586735128333,0),
  (1509413544,2236564492643198,0), (1515591000,402475371181328,1), (1565922648,297897725337293,1), (1616254296,1414923510468458,0), (1666585944,1011901267983323,0), (1692422219,1120841407427464,0),
  (1709187480,1702439525945603,1), (1759519128,373198655441693,1), (1768189500,2474274059515703,1)
])

set_option maxRecDepth 4096 in
private def orb227 : Orbit := (2900518163668125, 561543716725714, [
  (50331648,1824593083531759,1), (100663296,1472945850785404,0), (150994944,131604715657774,0), (170512981,2224238802794453,1), (220844629,892959799193543,0), (271176277,1104290189345333,0),
  (321507925,1767466323228323,1), (347269561,1065668514068603,1), (397601209,1410244449475943,0), (406028700,2001060138694339,1), (456360348,1330430729721634,0), (506691996,1945622884864654,0),
  (557023644,1571121137626399,1), (607355292,60972647780494,0), (657686940,307060737199939,1), (708018588,2279869451678359,0), (758350236,2792227121818129,0), (798959700,2645619730620589,0),
  (849291348,1974990321647884,0), (854337661,2259638424827228,1), (904669309,1637374972345193,0), (941406181,2294833424767328,0), (982327500,2172942696541339,1), (995425200,67381362915589,1),
  (1028349961,592991479989353,1), (1078681609,2871246191175443,1), (1096707481,1119279502349453,1), (1107934081,824623688897453,1), (1158265729,2393862848964668,0), (1208597377,2605193239116458,1),
  (1245540121,2682533826931403,1), (1275335161,2812118075049728,0), (1325666809,2189854622567693,1), (1349063100,1227588628382839,0), (1360532581,2896422377231828,0), (1410864229,1565143373630918,1),
  (1458702961,899924619001853,0), (1509034609,1244500554409193,0), (1559366257,231167719901108,1), (1571724000,239263920762589,0), (1622055648,1502313287568634,1), (1672387296,1150666054822279,0),
  (1722718944,2709843083362774,1), (1768189500,561543716725714,0)
])

set_option maxRecDepth 4096 in
private def orb228 : Orbit := (3287253918823875, 1275150658813646, [
  (612360,1907728939748246,1), (1367399,299257767949948,1), (2041200,1144600954904021,0), (4082400,728203084140146,0), (4808160,1202664293462246,1), (8346240,2300807979776921,0),
  (10818360,540360003064496,1), (12593999,2334224479602823,1), (12843479,626243872044598,0), (14469840,1480386617766671,0), (14884679,1918747812647473,0), (21167039,187764608497273,0),
  (21432600,833385310038896,1), (21779399,1790370499808698,0), (23049479,3229813322526598,0), (25090679,2807228262003973,1), (26127360,633167849445746,0), (29717399,2354367219595198,1),
  (30323160,1643192204285246,1), (30737999,928219980203323,1), (31758599,2503478492781073,1), (32393639,2222731320150148,1), (35296679,1408923376526473,1), (36317279,1554941054832973,0),
  (37943640,2480236482780671,1), (43590960,2581170171711746,0), (44906400,1118614757917271,1), (45632160,2593544551229246,0), (46523279,156636169355473,1), (47673360,747905846194121,1),
  (51211440,273884614810421,0), (51642360,930771676841621,1), (53191199,1710899484685198,1), (54211799,3286157997262948,0), (55459199,1320762797119573,1), (55838160,940327447691246,1),
  (59376240,1323850716870296,1), (61417440,1193301012960671,1), (62256600,509176566680396,0), (62376599,2167514088880948,1), (64644599,3206618235586573,0), (65023560,2996949323499746,1),
  (65052839,1321257772300273,0), (65665199,1780470996194698,1), (71033760,476631948549371,0), (72644040,1975980517442546,1), (73188360,2331826424434121,0), (75871199,1954331028415573,1),
  (76726440,714412525633421,0), (77270760,1641954766333496,1), (79182479,255631205495473,0), (82850040,2323700581884296,1), (86077199,984798393219448,1), (88367879,855169893118348,1),
  (88383960,3011523592709246,0), (90425160,1594657137955496,1), (92579760,591369945297746,1), (95035799,694344207322573,0), (95670839,2271610119244273,0), (96283199,2016202926003073,0),
  (96548760,774235775945246,0), (97076999,1415151814216948,0), (98324399,2737010532897448,0), (99594479,2890136604771223,1), (100200240,1285490140366046,0), (102241440,11547769039421,0),
  (105121800,1197810786829271,1), (106262399,2729310918975448,1), (106897439,1019322912073273,1), (107509799,763915718832073,1), (108938639,2311826852676148,1), (110821079,1637849397600223,0),
  (111857760,1009967705753621,0), (116468399,1902702367206448,0), (117488999,1477023711804448,0), (117715799,3224561085886948,1), (118124039,3054289623726148,1), (121632840,557876624737046,0),
  (122047679,385562190429223,0), (123674040,713175087681671,1), (124513200,2744608226516771,1), (125715240,725549467199171,1), (126554400,3042830772888521,1), (127921799,1540408033555198,1),
  (129350639,1802002416555148,0), (131249160,2556765145441121,0), (132253679,559422222650098,1), (136880399,1678726097939698,0), (137486160,434834044401371,1), (141024240,3248066731841546,1),
  (145945800,1588222460606396,0), (147147840,3142265786966921,0), (149354399,1748297609449198,0), (149762639,5861229590023,1), (150374999,2323087538037073,0), (150640560,244612332596246,1),
  (150783239,3153284659866148,0), (151395599,2754953383197823,1), (151645079,1046972775639598,0), (158805360,8261683811996,0), (160415640,1793458419559421,1), (160846560,163560146756621,0),
  (163001160,2018754622641371,0), (164912879,372569091935848,1), (166539240,401340723840671,1), (170786999,1384490851634698,1), (171195239,2500536140318023,0), (171460800,2886294871992146,1),
  (172186560,3217831997887121,0), (173077679,1397786434960723,0), (173502000,1469428417238396,1), (174098279,1829652280121473,1), (175118879,1403973624719473,0), (176155560,2400229244544746,0),
  (176268960,1956264006077996,1), (183442439,2823507445724773,1), (186345479,151686417548473,1), (187971840,1674664376191421,0), (190013040,972418338573296,0), (190852200,1431686559710021,0),
  (193505760,1362018803026496,0), (201178199,15609490787698,1), (201783960,1253399249483996,1), (203219399,2880278349088948,1), (211445640,244804822944296,1), (212284800,989921210935271,0),
  (214060439,2487543041824648,1), (217984079,2963145443924473,1), (219020760,802078129859621,0), (220449600,610646478723896,0), (223103160,2541915890020121,0), (224266439,231693655784398,1),
  (225287039,1235255834653648,1), (225672599,375703934746948,0), (228190079,1136068308165598,1), (235758600,1275150658813646,0)
])

set_option maxRecDepth 4096 in
private def orb229 : Orbit := (3287253918823875, 3055170627169468, [
  (1088521,915661315465511,1), (10206000,2228562075400468,0), (11226600,1802883419998468,0), (18438721,163299040801511,1), (21432600,976274868229468,1), (26603521,1213265142861386,0),
  (28644721,1082715438951761,1), (44906400,1333275717309343,0), (50077321,2213115007875386,0), (54091800,74801320379593,0), (63345121,6763139905136,0), (65386321,1877150603975261,0),
  (69468721,3188216113854386,1), (74503800,2423458552801093,0), (82736521,1839408746446886,0), (88860121,447291050728136,0), (95936400,3060120378976468,0), (96957000,3206138057282968,1),
  (97977600,1065370400755468,1), (106210321,2839258611460886,0), (112333921,1018368665460761,1), (119410200,701563642940968,0), (125601721,527105798616011,1), (133766521,290755149831761,0),
  (140842800,1338225469116343,0), (147034321,1228733117258261,1), (149075521,1241107496775761,1), (151116721,2682722710564511,0), (173502000,1437220505256343,0), (176631721,979389369980636,1),
  (181666800,175652513447218,1), (183708000,324763786633093,1), (193914000,784471985708218,1), (193981921,1084571595879386,1), (204120000,958332017929093,0), (205140600,2819438697361093,1),
  (214326000,3276053301556843,1), (215414521,214033996823261,0), (225552600,2023766094385843,1), (235758600,3055170627169468,0)
])

set_option maxRecDepth 4096 in
private def orb230 : Orbit := (3287253918823875, 3072762280794013, [
  (242881,2922153990592451,0), (1512961,2609068439489126,1), (2284081,1076515285557326,0), (3061800,2367422648296513,1), (5171040,2011741733031838,1), (6032880,2763911517347788,1),
  (8074080,2913022790533663,1), (9094680,2773192301985913,1), (11226600,1820475073623013,1), (11667121,248176284843101,1), (12247200,2824037252492263,0), (13267800,2541282680517388,0),
  (14356440,2754204504081838,0), (19831921,1298142386902976,0), (22453200,568187866452013,1), (22553640,1109335196250088,1), (26603640,1647934975217338,1), (27465480,542091674980663,1),
  (29506680,2120443782437788,0), (30527280,408448376191663,1), (36809640,249630089739838,0), (38254561,1402566436532876,1), (42336961,2570707862984876,1), (42865200,1344680181175138,1),
  (43108081,2753243710178576,1), (43885800,1776546026335888,0), (44906400,1350867370933888,0), (45006840,1892014700731963,0), (46419361,2452532538592751,0), (47258521,2483028509448101,0),
  (48460561,2321982834683126,0), (49231681,1218201931032701,0), (49918680,1324771179462538,0), (50501761,1905584963919251,1), (54532321,3080671756398851,1), (57221640,1740742821598588,0),
  (58417081,1702658889142826,1), (62499481,584014980760826,1), (64297800,1552569757069138,0), (65318400,2127359685657013,1), (67460040,2674694205213838,1), (68448240,488455614427588,0),
  (68691121,1040794576683476,0), (70330680,1529567160477163,1), (71351280,1103888505075163,0), (74814721,934993631808851,1), (75964921,1924285990488476,1), (81890881,415723419322826,1),
  (82088521,532168294769726,0), (82577880,3138855216728038,1), (83598480,855163476773413,0), (83932081,3286579467382826,1), (86170921,699841137231851,1), (87771600,2910039190138888,1),
  (88792200,54651116475763,1), (89284561,1140229590761876,1), (92164921,2326492608551726,1), (93366961,2165446933786751,0), (98288521,1648995329968601,1), (98998200,1657751982967888,1),
  (99098640,2913519729901588,0), (100329721,3090610543757351,0), (103148640,3166271342014588,1), (103323481,1546122988246451,0), (105364681,1844345534618201,1), (109204200,3117928766032888,0),
  (109447081,3012486961070201,0), (112758361,1854231288921626,0), (113597521,884258675787101,0), (115638721,2754646139857226,1), (117679921,2052400102239101,0), (120531240,2120940721805713,0),
  (121519440,935170715009338,1), (123803521,1803675073937351,1), (123984961,2636910793403501,1), (124953721,1220802514918601,1), (125443080,1410773117109163,1), (129036121,530930856817976,1),
  (130108561,2959882098810251,0), (130737240,2294800754026588,0), (132920881,2440171908385826,0), (132988921,2716904282328851,1), (135649080,2870949900174163,1), (139822200,1924419861570013,1),
  (148229881,1389587087350076,0), (149499961,2791590537372251,1), (150028200,811963142946763,0), (151149240,2356672651614088,0), (151541161,2375192666608376,0), (152312281,270943178968076,0),
  (153090000,249547593876388,0), (153582361,1530022545563126,0), (154178640,2749254752274838,1), (154421521,2275138933554101,1), (156219840,182808440345338,1), (156394681,1582008688847201,0),
  (156462721,429500228518976,1), (160545121,2598110238960851,0), (164384640,1922646200505838,1), (164417040,1825193051337463,0), (165580081,351376645831826,1), (165777721,1611214188695726,1),
  (166425840,2500529723973088,0), (166850161,2468000512989626,0), (167446440,2217775151998213,0), (170932561,634736187472001,1), (172481400,1594642647428638,0), (172581840,277776892674088,0),
  (175611240,670358993334838,1), (175786081,2128337544544826,0), (179534880,2568728017663,0), (185849640,2890627127794213,0), (186060121,1323549148658351,0), (188101321,1335923528175851,1),
  (188879040,3283209228454963,1), (189740880,1891517761364038,0), (191292721,2909286600081476,0), (196447561,2218656765712001,0), (197218681,114407278071701,0), (199085040,1027359842414713,1),
  (199946880,1207833293022163,0), (200967480,639230554193038,1), (207249840,2481349435720963,1), (208270440,3056139364308838,0), (208445281,897086782553576,0), (213797761,2323838991610751,1),
  (215346600,3010890383206513,1), (215838961,478200286575626,0), (217488240,1843135901637838,0), (218719321,2522007804928226,0), (219497040,1803852157137838,1), (220692481,1971801643648451,0),
  (222801721,2403832480536101,1), (226573200,1758603176035513,1), (227593800,332455936643638,1), (229877881,312397350351701,0), (230075521,1000538559507101,1), (230966521,1167013247761976,0),
  (232606080,878056078880788,1), (233626680,738225590333038,0), (233960281,2909779611074951,1), (235758600,3072762280794013,1)
])

set_option maxRecDepth 4096 in
private def orb231 : Orbit := (3792985290950625, 1588325845122118, [
  (17288759,2655952353943709,0), (28758240,3505749700669318,1), (37081800,1864829768981743,1), (42026040,3781698363909568,0), (60153959,2112241155451709,0), (61236000,3026847464031493,1),
  (72644040,295692872527693,0), (96283199,1993218662000309,0), (105876839,3742108756715534,1), (110746440,2407460060134693,1), (122886720,2966224034062468,0), (125533800,3044837908099243,0),
  (145884359,2838855201965834,1), (148742039,1054536306816659,1), (153504720,1953904601996218,0), (164498040,721895059370818,0), (173842200,1740800411202493,0), (184122720,611760362021218,0),
  (204460200,1553042998908118,1), (213039839,733706720941784,0), (214740720,918740161589968,0), (225734040,3149891102006443,0), (234472439,2770624777057034,1), (235078200,3674059241974993,0),
  (245358720,566070345341218,1), (278623800,2106050846627368,1), (312582240,1799297835137443,1), (338777759,1711454040386834,1), (350247240,1616753073555568,0), (352107000,2315082672938368,0),
  (381642959,1827392457712334,0), (417772199,883807944489059,0), (427365839,488836787797409,0), (444375720,2066701830674968,1), (452064359,1900068140493959,1), (462853440,2309654868179068,0),
  (467373359,3708393331907084,0), (470231039,1759162032803534,0), (488028240,524476112299318,1), (495331200,1830752631541243,0), (525949200,2137732431109993,1), (534528839,3417281294381159,0),
  (555961439,2815600887226409,1), (581742000,3298131938068993,1), (585325440,2218274834819068,0), (597465720,468265153385593,0), (610500240,1587482906619943,1), (618823800,771124994704243,0),
  (642978000,1438405477890868,1), (648421200,3200739225430618,0), (660266759,602043322875584,1), (703131959,2696930587653584,1), (704214000,2382189884937118,1), (715622040,1794896544840193,0),
  (739261199,3072645306065309,0), (748854839,39075686103659,1), (773553359,1450307038800209,1), (776858040,1749206528160193,0), (788862359,455121362988959,0), (791720039,1804138142972909,1),
  (807476040,901799500048318,1), (814960440,3366236503904068,0), (856017839,1813133365006784,0), (860365800,3650944535619868,1), (863706240,2872299320606818,0), (868712040,3164883138729568,0),
  (877450439,881628149943284,1), (890983800,1484238275872993,1), (894324240,3179279120175568,1), (921601800,2121042883350493,1), (955560240,1979202275814943,0), (981755759,2790880684451834,1),
  (1006493040,1083131753747068,0), (1024620959,3236643909686084,0), (1025703000,328280853868993,1), (1037111040,1719936361224568,1), (1060750199,3777271032052184,0), (1062784800,2583733625181118,1),
  (1067729040,3511127796382693,0), (1070343839,413876604181784,1), (1105831440,1994822096993443,1), (1110351359,5360261295209,0), (1113209039,3663150696640409,1), (1136449440,322853049109693,0),
  (1154577240,2160534529513693,0), (1159583040,3607505175317068,0), (1161624240,2330659584180568,0), (1167067440,2278956888222193,0), (1168927200,3636936103422493,1), (1177506839,2517759090993659,0),
  (1179207720,2342983650286843,1), (1190201040,2595185743250818,0), (1192242240,1977989767931818,1), (1198939439,596779452203909,0), (1240443720,153432382199968,1), (1261801800,126467415609868,1),
  (1277049240,2728804111971193,1), (1291399200,577132798883743,0), (1303244759,3495506410438709,0), (1314714240,1391872522708693,0), (1316574000,3244588949772118,0), (1346109959,2786882807992334,0),
  (1353655800,2531618449905493,0), (1366084440,3614675969601568,1), (1382239199,29261851270934,1), (1391832839,3262363581575534,0), (1411489800,106398710366743,0), (1416531359,880609643321459,1),
  (1419836040,115074525339568,1), (1431840359,380161179373334,1), (1434698039,3378301998901034,1), (1439460720,829501847761843,0), (1442107800,2557239761342368,1), (1472725800,2864219560911118,0),
  (1481072040,2707982971929568,0), (1488556440,1379434684834693,0), (1490416200,3561975919806868,1), (1498995839,2562735201163034,0), (1503343800,2511549744662368,0), (1506684240,2227641741512443,0),
  (1520428439,1466317582145159,0), (1521034200,1560182064014368,0), (1533961800,1664142716550493,1), (1561932720,738121814401843,1), (1582270200,3493440894786868,1), (1605585240,2823968983022443,1),
  (1612888200,1656559442948743,1), (1624733759,3540482520608084,0), (1638063000,1355592322658368,1), (1667598959,3161683726070459,1), (1703728199,1888274404938434,1), (1710707040,3526119833105818,1),
  (1713321839,2152952864064284,0), (1738020359,3564184216760834,1), (1753329359,3228648156767084,1), (1756187039,454854837891659,1), (1766937240,3187845998303068,1), (1781287200,211612665443743,1),
  (1820484839,628762463879909,0), (1841917439,2006030904177659,1), (1842523200,1650134284353118,1), (1843543800,2660835528328618,1), (1893875448,2052836977690783,0), (1927074240,770059951954318,0),
  (1946222759,1606509783324959,1), (1966015800,590506647516118,1), (1989087959,2217185412513584,1), (1990170000,1257787130702743,1), (2009062440,2640193582598443,1), (2025217199,1603425707199059,1),
  (2070298440,285729910557193,0), (2074818359,2119237439255834,0), (2077676039,994568159924159,0), (2082438720,514669076576218,1), (2093432040,1921257997220818,1), (2102776200,3105075753006868,1),
  (2119044240,3090040806347443,0), (2131534440,240039893877193,0), (2146321800,877417741841743,1), (2154668040,721181152860193,0), (2163406439,1556269802483909,0), (2165032800,3245524960530493,0),
  (2187327240,1565351804790568,1), (2192770440,1018911896969068,0), (2217945240,3686368047857443,0), (2219805000,756624760243993,0), (2226268800,2045448116169868,1), (2276600448,3536334706769533,1),
  (2279181240,837167163953068,0), (2310576959,1107774695002334,1), (2311659000,3161775794539618,1), (2342277000,2314368766427743,0), (2346706199,2472963837140309,1), (2356299839,1253430660676784,0),
  (2396307359,515089509881459,1), (2406574800,3651658442130493,1), (2409915240,1553713995482443,1), (2416962240,404539818514318,0), (2465163720,3692266955368093,0), (2495781720,1525560695621218,1),
  (2516119200,3456317756234368,1), (2566450848,2728382911811533,1), (2570052240,949964392631818,0), (2571912000,3132505627603993,0), (2589200759,2191199215526834,0), (2600670240,2576243423835568,1),
  (2613938040,1697805259395193,0), (2632065959,3296612056578584,1), (2663766000,3063970602583993,0), (2668195199,3012677159172809,1), (2670229800,2703669918966118,1), (2677788839,1298406770846159,0),
  (2682658440,653391763529068,0), (2697445800,2774981247082993,1), (2702487359,2709638123542709,0), (2713276440,3434057622413443,1), (2717796359,1219715235868334,1), (2720654039,919607976308534,1),
  (2725416720,2508609960751843,1), (2745754200,1965680962049368,0), (2776372200,1118273933937493,1), (2784951839,1753165218114284,0), (2806384439,986572407005159,1), (2830305240,3559292688966193,0),
  (2880636888,1152582887924983,0), (2899864800,58646297100493,1), (2910689759,2730912537559334,0), (2930482800,1684925328304243,0), (2953554959,208252491614834,1), (2989684199,2562916057479059,0),
  (2991718800,319936079989243,0), (2996663040,1082417847236443,0), (2999277839,3157419324513659,1), (3023976359,775665386259584,0), (3039285359,1264691346037709,0), (3042143039,3768094953702284,1),
  (3046905720,2598562181090593,1), (3057899040,3345501485917693,0), (3065383440,2016953198822818,0), (3067243200,3539844817977493,0), (3096001440,15159343030318,1), (3097861200,1867875770093743,0),
  (3106440839,1303404116420534,1), (3108141720,2552872164410593,0), (3110788800,2301661230538618,0), (3138759720,1705465136298718,0), (3169377720,3331744167502468,0), (3172024800,112109962451743,0),
  (3190735800,2480217181140493,1), (3232178759,2281151435865584,0), (3275043959,253228601784209,1), (3311173199,2937716975557184,1), (3320766839,2872570626774284,1), (3345465359,490816688520209,0),
  (3363632039,2658684236191034,1), (3371041800,788179428013618,0), (3379388040,2775804090438943,1), (3381429240,2158608115119943,1), (3386872440,1447255803344068,0), (3412047240,1311201087008068,1),
  (3427929839,1678205034498659,0), (3429630720,334050729388093,0), (3432277800,1731963835059868,0), (3449362439,2065999051070159,0), (3450988800,307085762797993,1), (3466236240,2909422459159318,0),
  (3473283240,3574284725689318,1), (3478726440,59421546689068,0), (3480586200,757751146071868,0), (3530917848,239704815772783,0), (3536379000,1588325845122118,1)
])

set_option maxRecDepth 4096 in
private def orb232 : Orbit := (5478756531373125, 2766865421149849, [
  (7899239,1224897058412537,1), (19874279,2278905457781462,0), (22453200,2610329520253474,0), (24199560,4972282336000999,1), (26289479,1473863681742962,0), (30352439,3886007373650912,0),
  (52390800,2401614985724974,0), (52805639,1068361157516162,0), (68950559,4886346321283937,0), (76007279,713546448817712,0), (80332560,1841564318073499,1), (108523800,4749653499170599,1),
  (108938639,4981758679925537,0), (125083559,3320987312320187,0), (153430200,4436581697377849,1), (164656800,1618935481243099,1), (165071639,3416399670961787,0), (177202080,3827334032301799,0),
  (223605360,2408075197507999,1), (233335080,696616014374299,0), (265696200,3653902192895974,1), (288564239,4355615076340037,1), (289312679,1339690052403212,1), (334802160,67490774581249,0),
  (385133808,5193727914006469,0), (389188800,53576472279349,0), (389603639,2633720166479912,0), (392931000,2766865421149849,0)
])

set_option maxRecDepth 4096 in
private def orb233 : Orbit := (5478756531373125, 3038895530876224, [
  (1250759,3466386271650812,1), (3742200,273427948373599,1), (12545280,5247294081934924,1), (27941760,2478844863224749,0), (30760679,1954696714422962,1), (52465439,2152975522225037,0),
  (64440479,3206983921593962,1), (82328400,2464930560922849,1), (97371839,1996439621328662,1), (131051639,3248726828499662,1), (140207760,1696165358742874,1), (165479879,1485089011733837,0),
  (168399000,4604254539839974,1), (170145360,1487450824214374,0), (173887560,4200739773084874,1), (176706479,76265903666462,0), (194594400,1682251056440974,1), (230020560,1070021755157374,0),
  (252473760,913485854260999,0), (265770839,2779119125810537,1), (288972479,2424304417112087,1), (308606760,3261524367706624,0), (333130439,5283693540152537,1), (345105479,858945408148337,0),
  (367558679,3520055723386712,0), (392931000,3038895530876224,1)
])

set_option maxRecDepth 4096 in
private def orb234 : Orbit := (5478756531373125, 4376981504973587, [
  (10478160,505326889469912,0), (21704760,4575260312775662,1), (33679800,150512180771462,1), (40095000,4824226936106087,0), (63520081,2540716760812249,1), (77837760,3009901303811912,1),
  (78586200,5472732811248212,1), (117906721,2526802458510349,0), (119653081,4888755274257874,1), (133970760,1444542294848162,0), (138889080,1192594035310187,1), (145945800,2498550694217087,0),
  (150659881,759189126801124,1), (174039721,4874840971955974,1), (192750721,2005016122189099,0), (202078800,933191685253337,1), (216522601,1395768457113049,0), (231919081,4106075769775999,1),
  (248883721,4353054635634724,0), (251155080,3540632548755812,0), (264627000,4041547431624212,0), (265598881,1131893652744874,0), (286305721,4092161467474099,1), (302369760,2227221799330037,0),
  (316243321,3883446932945599,1), (317989681,766643217319999,0), (321731881,3479932166190499,1), (328788601,613088952631174,1), (336798000,463583982564212,1), (375191881,4672586649210499,1),
  (392931000,4376981504973587,0)
])

set_option maxRecDepth 4096 in
private def orb235 : Orbit := (5478756531373125, 1113527642755037, [
  (34671121,4253330886034249,1), (57124321,4096794985137874,0), (90561240,3263287348398587,1), (124241040,4515574555569587,1), (130221961,1213055833069099,1), (141448561,3874166148307474,1),
  (157172400,3305030255304287,1), (169147440,4359038654673212,1), (219479088,936055957114697,1), (225523321,183397462728499,1), (229450320,78899878735187,1), (253714561,3091486643825599,1),
  (259203121,2687971877070499,0), (269438400,174312237376787,0), (279909961,169483160426599,1), (280665000,4244245660682537,1), (292640040,5298254060051462,1), (311593921,2322721441645624,1),
  (313589761,2674057574768599,0), (315093240,2480607843916712,0), (322392841,2169167176956799,1), (359251200,5339996966957162,1), (392931000,1113527642755037,1)
])

set_option maxRecDepth 4096 in
private def orb236 : Orbit := (5478756531373125, 1295761005116087, [
  (6706681,444909349864999,0), (8702521,796245482987974,1), (10448881,3158198298735499,1), (21704760,1494039812918162,0), (22453200,3956871320354462,0), (64835521,3144283996433599,1),
  (73638601,2639393598621799,1), (82756080,5155489075789562,1), (89812800,982689203323337,1), (105999721,117923245770349,0), (118972681,5140986376756249,0), (122714881,2375518794253624,1),
  (129771601,4987432112067424,0), (134719200,826153302426962,1), (138889080,3590130066825812,1), (173359321,5127072074454349,0), (178847881,4723557307699249,1), (208494000,2525685940730462,0),
  (224532000,513081500634212,1), (231238681,4358306872274374,1), (268689960,3372470623674662,1), (280665000,4426479023043587,1), (291143160,554824407539912,0), (303118200,1608832806908837,0),
  (311820721,1422389086573474,0), (313567081,3784341902320999,1), (324822960,1807111614710912,1), (344573881,5133532286237374,1), (358502760,3059398821881912,1), (392931000,1295761005116087,0)
])

set_option maxRecDepth 4096 in
private def orb237 : Orbit := (5478756531373125, 646927970143474, [
  (2456039,3313073601990662,0), (11226600,3308038285381849,0), (14431079,4367082001359587,0), (39168360,2747987617730374,0), (56133000,2994966483589099,1), (58589039,1747714593026912,1),
  (63507359,1495766333488937,0), (69105960,2539273083201874,1), (72848160,5252562032072374,0), (76979279,1996681216357337,0), (93555000,2734073315428474,0), (95301360,5096026131175999,0),
  (112266000,5343004997034724,1), (119640359,5409163855898312,1), (125238960,4887311596647499,0), (126697079,1236363983432087,1), (136037880,4733757331958674,1), (149150279,3897474298670462,1),
  (149688000,5082111828874099,0), (170855039,4095753106472537,0), (182830079,5149761505841462,0), (183367800,2107929711842974,1), (207567360,4313346626694124,0), (226988039,2530394097508787,0),
  (227736479,4993225604945087,1), (238963079,3584402496877712,0), (271894439,2373858196612412,1), (283121039,965035088545037,0), (283869479,3427866595981337,1), (288039359,713086829007062,1),
  (294707160,2531818992682999,1), (297380160,3687203023108624,0), (304436880,820359809549299,1), (317549279,4680153803152337,0), (328027439,808499187648662,1), (348024600,959999771936224,1),
  (360569880,3168398322994924,0), (361707239,2060786394819662,1), (375966360,399949104284749,1), (392931000,646927970143474,0)
])

set_option maxRecDepth 4096 in
private def orb238 : Orbit := (5478756531373125, 884931605135087, [
  (4169880,3648908369533937,1), (21704760,1083210412937162,1), (25077481,1032692376946249,1), (26146681,2590597295391124,1), (28819681,3745981325816749,0), (33679800,2137218812306087,1),
  (55384560,2335497620108162,1), (56133000,4798329127544462,1), (73774800,2584464243438587,0), (77837760,4996607935346537,1), (79464121,1018778074644349,1), (81210481,3380730890391874,0),
  (83206321,3732067023514849,0), (111517560,770138611144412,0), (133970760,3431248926382787,1), (139339321,601349005587349,1), (148142401,96458607775549,0), (156423960,613602710248037,0),
  (161792521,444813104690974,1), (172568880,4431587874015812,0), (186040800,4932502756884212,0), (190103760,1865889917419037,0), (191730121,236098570162474,1), (194545681,4155956304354874,0),
  (195472321,2949387519032974,1), (212556960,4527000232657412,0), (217925521,2792851618136599,1), (247863121,2584137083608099,0), (251605321,5297426032478599,0), (298306800,1801784738956712,1),
  (306811681,3373276799872999,0), (309484681,4528660830298624,1), (314344800,5267936830233587,1), (324822960,1396282214729912,1), (372674401,4009856130184924,1), (392931000,884931605135087,0)
])

set_option maxRecDepth 4096 in
private def orb239 : Orbit := (5478756531373125, 1548817066248962, [
  (9817081,1368627318037999,0), (12490081,2524011348463624,0), (19546801,5135924666277424,0), (34943281,2367475447567249,1), (51907921,2614454313425974,1), (62548200,4657172812619837,1),
  (64880881,2158760913038749,1), (66611160,1590559973154662,0), (89329921,2353561145265349,0), (105209280,2590898920787687,1), (121013881,4506799426484374,1), (156423960,1277488171361912,1),
  (164173921,1831774808944099,1), (179142721,1727417541679849,1), (212556960,5190885693771287,1), (213305400,2174960669834462,1), (233279881,3724119922002499,0), (257728921,3918920154229099,0),
  (280665000,4679535084176462,0), (291143160,807880468672787,1), (303118200,1861888868041712,0), (315608281,3150154952049124,1), (324822960,2060167675843787,1), (325571400,4522999183280087,0),
  (347541721,3292776550643599,0), (349288081,175972835017999,1), (359251200,296529859077962,0), (380955960,494808666880037,0), (381704400,2957640174316337,0), (392931000,1548817066248962,0)
])

set_option maxRecDepth 4096 in
private def orb240 : Orbit := (5478756531373125, 3400736137278499, [
  (28191240,830068787002474,0), (29626679,5178511314253787,1), (30375119,2162586290316962,1), (34544999,4926563054715812,1), (40736520,3038467338061174,0), (84324240,3178107300448099,1),
  (110519640,256103817049099,0), (130666079,3456616404393662,1), (153002520,2255787833579299,0), (153867719,3101801695695212,0), (185363640,5213074012100974,1), (186799079,1891257395429912,0),
  (202943999,230486027824562,1), (253275647,2909309870345297,1), (254469600,1626662593786249,1), (258211800,4339951542656749,0), (288586919,2632193993006087,1), (297629640,4430394507619099,1),
  (310291679,2830472800808162,1), (315209999,2578524541270187,0), (321401520,3821146842543049,1), (366424679,1265113791844412,0), (392931000,3400736137278499,1)
])

set_option maxRecDepth 4096 in
private def orb241 : Orbit := (5478756531373125, 4260951073031162, [
  (11226600,2852127964963787,1), (29616840,3101094588294212,0), (45512161,3258540767311849,0), (49254361,493073184809224,0), (58057441,5466939318370549,1), (71707561,336537283912849,0),
  (72277920,1034820696462062,1), (79334640,2340777355368962,0), (101787840,5001887670607337,0), (104460721,4047680483576749,1), (105387361,2841111698254849,0), (112266000,1130233055103662,1),
  (114190441,2336221300443049,0), (128410920,4948218218871437,0), (129586921,5046528613105999,0), (157920840,3436528661643587,1), (159524521,4837814078577499,0), (198015840,3883774092776087,1),
  (202078800,817161253310912,1), (202684561,2162789461037224,1), (219399721,4420385009520499,1), (235758600,2069448460481912,0), (247733640,3123456859850837,1), (258211800,4730558775720287,0),
  (275532721,1289666991592999,0), (296239561,4249934806322224,0), (297985921,1133131090696624,1), (326177161,4041220271793724,1), (328992721,2482321474612999,1), (348773040,1401561949990712,1),
  (392931000,4260951073031162,0)
])

set_option maxRecDepth 4096 in
private def orb242 : Orbit := (5478756531373125, 4331399471479099, [
  (12972960,3875706071091874,0), (52193279,4296548038109837,0), (62671439,424893422606162,0), (71101800,1096324186287349,0), (72848160,3458277002034874,0), (74646479,1478901821975087,1),
  (78816359,4242878586373937,0), (123492600,731073750862474,1), (151434360,171023083210999,0), (181371960,5441065080055624,0), (186164039,1364108827984412,1), (235758600,5427150777753724,1),
  (243045479,2261581326456962,0), (248303880,2156792797439299,1), (298635528,2247276192217894,0), (299178479,696222317493212,1), (343336439,3555611440533662,1), (349770960,1527667557646249,1),
  (366538079,3200796731835212,0), (377016239,4807898647704662,1), (392931000,4331399471479099,1)
])

set_option maxRecDepth 4096 in
private def orb243 : Orbit := (9861761756471625, 7082751294278734, [
  (7212240,8732091092234584,0), (13335840,9558080925027709,1), (18613681,7656748050922118,1), (27186721,7225377180942068,1), (44332801,3361229689012343,1), (50456401,9300931857412343,0),
  (60419520,254073701341534,1), (67359600,8021966699656984,1), (74571840,9671306497612834,0), (77633640,7726054037461834,1), (80695440,635534573934334,1), (82911481,4850238776353118,1),
  (88899120,9213625339753909,1), (91484521,2703778905247568,0), (94915800,9380673570678484,1), (97161120,3494923696974784,0), (97977600,5291559859120609,0), (108251640,279152443830334,1),
  (114754201,1777927829748218,1), (121655520,1224843774489409,1), (125533800,7079038980423484,1), (155782321,2898675382648193,0), (161458920,1662896809408909,0), (172549440,9166431813298834,0),
  (172928401,9753834147752843,0), (192076920,4077756972249034,0), (203167440,7293569473325209,0), (206229240,9636039515987959,1), (211507081,6097576231717118,1), (220080121,9096383363988068,1),
  (225756720,4547364674938159,1), (237226201,5661008122339718,0), (243349801,7312987787925968,1), (251067600,6646554416286859,0), (253312920,760804542583159,1), (254129400,8989024458949609,0),
  (254236320,9647966060818159,0), (256374720,3103274585245909,1), (257191200,1040960494859359,0), (260253000,8957469791179984,0), (267465240,8034176087447584,0), (275804881,4577383707992243,0),
  (281792520,7576494929588659,1), (284377921,5003557338574943,0), (301524001,3712043348333468,0), (312410520,6989949340459159,1), (315365400,7387161030409234,1), (321489000,66478107856234,0),
  (324550800,1980175900237609,0), (340102681,9488774938487993,1), (348675721,3054592564568693,0), (349045200,7856768733098359,0), (355168800,536085810545359,0), (365821801,905534073764468,1),
  (371945401,9417869743852718,0), (376708320,1298972200360909,1), (379663200,7270223143968859,1), (388848600,1005693513234484,0), (396060840,2226261060908959,0), (404400481,1965770910823868,0),
  (407326320,3285060112919659,1), (409464720,6602130393819034,0), (412973521,248083289999693,1), (429740640,2695868763598084,1), (430119601,2386747302009218,0), (443144520,7071738096508159,1),
  (444067920,2238187605739159,1), (447129720,8868380151215659,0), (449268120,2323688675643409,1), (466482240,9795669011763709,0), (468698281,7305934391600993,0), (477271321,1729296518244443,1),
  (479886120,6024865589327659,0), (482947920,2793296378332534,0), (494417401,2152871529128468,1), (500541001,4662395695277468,1), (508365720,4693883220987034,1), (511427520,3177403011117409,0),
  (514382400,9148653954725359,1), (521594640,2651320997335084,1), (532996081,7500830869001618,1), (538060320,5510710120375534,0), (541569121,1495420745363693,0), (541938600,4504549321807609,1),
  (547245720,6964080994705909,1), (555274440,3120928700024209,0), (558336240,6320943243249709,0), (558715201,632679005403593,0), (564838801,6143608923522218,1), (574801920,9180332366290159,0),
  (595077840,6560387486913334,0), (597293881,3836777093869868,1), (600219720,7221968956412284,1), (602358120,677277480840034,0), (605866921,9836989978110443,0), (606236400,5673928186211359,1),
  (608481720,9649940068979284,0), (609298200,5443764727185859,1), (619572240,8149257816960334,1), (623013001,5544070235899343,0), (629136601,5909733150641468,0), (639916200,6143535888900484,0),
  (642978000,5913372429874984,1), (656313840,4529751808091584,1), (661591681,9605712824928368,1), (669717720,1616492886218284,1), (670164721,4886619452134568,0), (687310801,7882827964706843,1),
  (707275800,7082751294278734,0)
])

set_option maxRecDepth 4096 in
private def orb244 : Orbit := (9861761756471625, 3237832376463833, [
  (13199879,6412197810373429,1), (63531527,9545861072779924,0), (64297800,1288867602457583,1), (71374079,9328220343672304,0), (108115679,6566258835366304,0), (128595600,8344120084360208,1),
  (141795479,7035866538055429,0), (192127127,697560998791549,1), (192893400,9825333312604958,0), (203031479,2861369607826804,1), (206093279,1344889397957179,1), (230587679,361126226315929,1),
  (257191200,9591457539724208,1), (267329279,4030748472230554,0), (270391079,3800585013205054,1), (320722727,9000150936058174,0), (321489000,8071265015999333,1), (371820648,2004981141326948,1),
  (385786800,3120894490023458,0), (392863079,4027036158375304,0), (395924879,6798278451319429,0), (429604679,7267886154008554,0), (450084600,5459652218830958,0), (457160879,6911504023904554,0),
  (487778879,5467413934212304,0), (514382400,938053943136458,1), (564714048,8904316441309073,0), (578680200,1132950420537083,0), (585756479,4533766999616929,0), (588818279,6876237042279679,0),
  (622498079,7345844744968804,0), (642978000,7330658401876958,1), (650054279,5274373613739304,1), (653116079,5472982404995179,0), (683734079,5743981316428429,1), (707275800,3237832376463833,0)
])

set_option maxRecDepth 4096 in
private def orb245 : Orbit := (9861761756471625, 4534113089405974, [
  (1014001,8524513788966323,0), (6463800,8859989929065349,1), (9593640,2812465667136199,1), (13873561,3160962730901123,0), (18160081,1658960545066973,0), (27556200,5035275459864724,1),
  (40211640,939603327162574,1), (56738761,1432880631282248,0), (58174200,3162413119891099,1), (61236000,5504883162553849,1), (62800920,8055160285247149,1), (70761600,8743052042624974,0),
  (73891440,1409211029851699,1), (76885200,136052369227849,1), (78171361,1640770207176248,0), (82457881,6999124025844098,0), (101379600,2582467199837599,1), (104509440,1680209941284949,0),
  (121036561,8488133113184873,0), (122472000,3903019734013474,0), (129609601,6341673242079323,0), (135059400,3052074902526724,0), (138189240,2149817643974074,1), (142469161,6552161437671998,1),
  (146755681,7194020503244723,1), (160778520,7550285600933149,0), (165677400,5038162815085474,1), (171801000,290113394220724,0), (171869040,2619425346663199,0), (185334361,107584584957998,1),
  (189831600,4842235139391724,0), (193907401,6536569719479948,0), (205548840,3089033049352324,0), (206766961,8890919166479498,1), (211053481,3529966728112973,0), (233037000,5977378220463724,0),
  (248005800,9473346673816099,0), (249632161,9735470568548873,0), (254129400,4725297252951349,0), (255694320,6418029875081899,0), (258205201,2872515944348198,1), (266716800,6446985923152849,1),
  (266784840,6203664373907074,1), (269846640,2972095162911949,1), (286312320,5831484285952399,1), (300464640,6673272076596199,0), (316930320,9532661199636649,0), (319992120,6301091988641524,0),
  (322503001,8641451675406698,0), (331014600,7616364787556599,0), (331082640,8659359989154949,1), (335362561,4564217368185623,0), (337206240,3911310568290199,0), (350610120,140507145854149,1),
  (367824240,7612487481974449,1), (378227761,3264907518848123,0), (384289920,610114848543274,1), (386800801,6692486901400448,1), (395380440,9828738853558699,0), (398374200,8555580192934849,1),
  (399660361,900163593053873,1), (403946881,4543428410596223,1), (417969720,1079722551232399,1), (425998440,7098332013022324,1), (442525561,5603665247655623,0), (445525920,3295973922816649,1),
  (450084600,2429231133479224,0), (451098601,3885977626831448,0), (459610200,522133010173849,1), (463958161,6669099324112373,1), (468244681,6024641638840973,1), (487166400,165750880069849,1),
  (490296240,2264899373486824,0), (506823361,1082066971961123,0), (509823720,1035174784969399,0), (515396401,5367190855076198,1), (528255961,4720134550106123,0), (530099640,1845407907843574,0),
  (532542481,5790765865960223,0), (554594040,432872485920949,0), (569494800,4600934738800474,0), (571059720,3292261608961399,0), (571121161,1276963449361748,1), (578680200,1337810860035724,0),
  (579694201,5133315082195448,1), (588205800,1574573988137224,1), (591267600,9491083284457849,0), (592553761,1913625275537123,1), (594397440,9446370526467949,1), (596840281,4270573342235348,0),
  (607801320,6533111604594649,0), (609298200,5896532274282724,0), (621953640,1372087891299199,1), (635418961,7474671430701623,0), (636854400,5540150144178724,0), (641481120,7002719307283774,1),
  (643992001,3613122558470573,0), (652503600,600091601134099,0), (661138081,9181964572731098,0), (669037320,6646337177179774,1), (683189640,2342857964447074,0), (686183400,1069699303823224,0),
  (698090400,2223197714512849,1), (699716761,3381845405288498,0), (701152200,4565667757175599,0), (707275800,4534113089405974,0)
])

set_option maxRecDepth 4096 in
private def orb246 : Orbit := (16436269594119375, 12932494378215602, [
  (5540519,8020580257971376,1), (9169319,14924315337337501,1), (18597600,3241430312532602,1), (22281480,14209856399500952,0), (26050799,8122540562092051,1), (29831760,9872919876306677,0),
  (30398760,7817054212579802,0), (31055519,4283517643686376,1), (31398959,10397372508203776,0), (39009600,3550789800470102,0), (42751800,2559395761459727,1), (45821160,9924686030621552,1),
  (46462799,9706461140332051,0), (49215600,15854016635744477,0), (49993319,226646065426876,1), (52699799,6140921175470176,0), (52851960,1868689978517552,0), (52957800,14862622596734102,1),
  (56027160,2933161603234052,1), (56913959,12377273231003776,0), (66233160,15951008855644052,1), (68023919,9629524581457876,0), (69627600,14734135289410727,1), (70405319,10386011649294376,0),
  (71879519,12453701720115751,0), (73369800,13742741250400352,0), (78214799,8120821898270176,0), (82927800,11244638832964727,0), (87059999,11951517317570926,0), (87286799,3584236874048926,0),
  (88435919,7640343074019751,0), (93133800,6396975656984102,0), (96957000,824164020341852,1), (97737959,538085627635651,0), (103987800,7775196728085977,0), (107471999,11391576644404051,1),
  (108719399,13965722570255551,0), (113545800,7420955562057227,1), (113950919,1044798791192251,1), (115554600,8998610383049477,1), (116582760,4756113945820427,1), (125760600,16299494298374477,0),
  (127355760,10715752614554177,1), (127575000,2002823669383727,1), (127883999,10117015554101551,1), (129396960,15177335149588802,0), (132986999,14800718201475301,0), (134362919,2628719369432251,1),
  (135966600,4305626951037602,0), (149543399,16418943309599926,0), (149808960,4767388380491927,0), (152984160,15121925427971552,0), (153625799,8017358336193301,0), (154774919,2783399113401001,0),
  (157406760,1801730836017302,1), (158973959,7433708613762526,1), (159862799,4451818371331426,0), (163190160,10274262251990927,0), (166584600,4769666182943852,0), (170220960,1503645782751302,1),
  (176790600,7068207178319477,0), (179884800,565549309362227,0), (183708000,3568182678347477,0), (194449799,10470579075537676,1), (195783480,14695550795562827,0), (204014160,10178360810730302,1),
  (211150800,7255472788350977,1), (214634999,7558612588858426,0), (214861799,12054499653777676,1), (216010919,5391299596714126,0), (219866519,15361680906728251,0), (219964799,11021238964066426,0),
  (220708800,1898888702372852,1), (221113919,1499557238460376,0), (223495319,4399905557703751,0), (235046999,5569431081420301,0), (236294399,8143577007271801,0), (240149999,11682374563065301,0),
  (241525919,939616565293501,0), (245724959,4875305648519401,0), (247924919,8037894568359751,0), (253335600,4655203172406977,1), (256706399,437432162748676,0), (257077800,3663809133396602,0),
  (260690519,13527179143258876,0), (265136760,4943104569640427,0), (267025799,618854315785801,1), (273747600,5679183077480102,1), (277383960,8130126014372552,1), (285548760,2393982389035427,1),
  (291651959,12726849452373151,0), (292540799,4742616289992676,1), (297253800,200505113595977,0), (297901800,3567907692135977,0), (301077000,10349342653937477,0), (301612799,10925337522805801,1),
  (321797999,10871852704669051,1), (323358480,6624361755273452,0), (330658319,4140043587836251,0), (333564480,14639866087734077,0), (341901000,3107237041320602,1), (342209999,307226191603426,0),
  (350292600,6124660740110102,1), (351320760,11886850142779802,1), (351887760,540919056289802,1), (352887959,8188545764330026,0), (367724999,15864914839980301,1), (371482319,3734782658638126,1),
  (372299760,13713446052668552,0), (374188799,3932094431596426,0), (374340960,11028824416346927,1), (377516160,4947091869707177,0), (384004800,2944523771601602,1), (391894319,6747944071149376,0),
  (410109480,11512241664685952,0), (412306319,13334207569338751,1), (413780519,3967970965990126,0), (415012799,12816898925161426,0), (417409319,2296261039728751,0), (418340160,9138912931260302,1),
  (418446000,5696575955357477,0), (419226959,12621667226474401,1), (440527799,8365215893740801,0), (441838919,3790388798977876,0), (448844760,11300442046756052,0), (450620399,5479991816129926,1),
  (477867600,10916639208261977,0), (481503960,10509100476611927,0), (481609800,9925245169251602,0), (484679160,1568886261429677,0), (491815800,15082267833169727,0), (494885160,6011288508212177,1),
  (498279600,11940619113335102,1), (499057319,6488082101281876,0), (499307760,13415086013191052,0), (499874760,15646942852277927,1), (501373800,9725683747191602,1), (506866799,11369096521613926,1),
  (515297160,12037611333234677,0), (515403000,3592931437382477,0), (517272480,273211467916577,0), (519469319,211178091030001,0), (520943519,2278868161851376,1), (525503160,6475327740118427,1),
  (525609000,174509095673102,0), (526389959,8788703170928776,0), (532639800,14271745974773477,0), (535815000,11048495096676227,0), (536123999,1776683759306551,1), (537371399,4350829685158051,1),
  (537684480,582570955854077,1), (541453799,8097791803057051,1), (547890480,12885797791128452,1), (549001919,4245147246246001,0), (556535999,1216743086139676,1), (558096480,4465032529469702,1),
  (563014919,7306234827047251,1), (565646760,842716423411052,1), (567213959,15529646413086901,0), (581636160,8040686749082177,0), (582179519,6316009479435751,0), (585808319,4644299553174376,0),
  (587625959,14969705739920026,0), (596264760,2021376072452927,1), (598330800,4048937143538477,1), (598872960,853990858082552,0), (602048160,11208527905562177,1), (602154000,14912395101015602,1),
  (602462999,14785250227078426,1), (603838919,9044835149256001,1), (611323319,8053441110245626,0), (619019399,7828030329575551,0), (622874999,4220623714012801,1), (626632319,7097520292518751,1),
  (629596800,2163415616899727,1), (642978000,11958011991212477,0), (643286999,7233785126524051,1), (644847480,10782153273153452,1), (649765919,15467138118838501,0), (651369600,11402333604323852,1),
  (654853799,7845491954005801,1), (663698999,13820048624713426,1), (665074919,11652735632569126,1), (672559319,10661341593558751,0), (674033519,6297447910159501,1), (675417960,15591876863425052,0),
  (681679919,5250565582042876,0), (685358399,14405013043126801,0), (688799160,8950203643618427,0), (689440799,3859566818313301,0), (693788760,2149588393564802,1), (703994760,10165092726025427,1),
  (705770399,6698868198603676,0), (706035960,334266918347552,1), (709625999,5235322834447801,1), (714200760,1029707047231052,1), (716241960,12637493753621927,1), (721392480,3366806347291577,0),
  (731598480,5665347342667202,0), (736759800,8789895848520977,0), (741804480,6534647503771577,0), (742915919,9287706899627251,0), (750449999,6973923156656551,1), (750676799,750503964541426,1),
  (752010480,1686984327790952,1), (756928919,10204933229021626,1), (759310319,10246799879722501,1), (759560760,13786317398716052,0), (762016799,14731834155494551,0), (762216480,6844006991709077,1),
  (770861999,697019146404676,0), (772109399,3271165072256176,0), (778944600,3331144564034477,1), (792786960,13082971416251927,1), (796603799,3599704848445801,0), (799356600,2211263217700727,1),
  (800384760,7973452620370427,1), (807054959,12702100693338151,0), (816480000,2439020547375602,0), (822020519,4917704593958251,0), (823404960,7115426893937552,1), (823510800,15107016592204727,1),
  (826580160,1033694347297802,1), (827466959,10712919185900026,1), (828555480,4276323241827827,0), (829666919,8158544768655376,0), (833716800,11688594250495352,0), (836892000,5606861703855602,0),
  (848767799,6456467853166426,0), (854128800,8424851652754727,0), (857304000,5916221191793102,0), (857839799,6207605331758926,1), (858988919,9549091114594126,0), (862844519,10229407001845126,1),
  (864091919,12803552927696626,1), (866473319,8557697075583751,0), (866723760,4691148453353552,1), (877496760,11365407539222927,0), (877716000,9798682765408727,1), (879272399,10157507273744926,0),
  (879400919,8274530024291626,0), (879585480,13625166967299077,1), (883354799,1755922300338301,0), (887135760,5715128358426677,0), (887702760,12234707700327302,1), (888359519,12209307724645126,0),
  (889591799,14626651929595801,0), (897908760,7387044524346677,0), (900055800,7691669666342852,1), (903125160,2908412844199052,1), (906519600,10981604700728852,0), (908114760,12544067188264802,0),
  (913331160,15211639679473427,1), (918320760,8411024429419802,1), (920096399,11896107595953676,1), (925327919,12552971742467251,0), (929183519,370120121277001,1), (932812319,11561577703456876,0),
  (936829919,13615646135872876,1), (949595519,9100244870873251,1), (950437800,5812286224782227,1), (950827799,2227523653060801,1), (951085800,7035827551915352,1), (955041959,8463875708594401,0),
  (960920399,11490846666755551,1), (961291800,15051331884375977,1), (972858600,13416263870796977,1), (983064600,8568600694816352,0), (986435399,10612265721013051,0), (986563919,3726945551610376,0),
  (990290999,9148720356857176,0), (990419519,7265743107403876,0), (994048319,2735551512600001,0), (1003168919,11617183843796626,1), (1010288160,13107995161498427,1), (1010929799,12370046331473926,1),
  (1013682600,1171815338230727,1), (1020494160,9689572819789052,0), (1021380959,6465413416518151,1), (1027259399,8777763957543676,1), (1034094600,12915101500338227,1), (1035122760,9387225480244802,1),
  (1036346519,11544184825579501,1), (1037836800,11923707461327852,0), (1039975319,14160197402131876,0), (1041012000,8700456583230602,1), (1051218000,10998997578606227,0), (1051526999,4610416668814051,1),
  (1062204959,8204013738726901,0), (1064404919,7078880155753501,0), (1073499480,9417877931349077,0), (1077170519,4707340142160751,1), (1077268799,7513102370855176,0), (1078012800,9175023858662852,0),
  (1082616959,1927109728475026,1), (1093911480,6868755750744077,0), (1097582519,2718158634722626,0), (1103028959,7798752809528776,0), (1105228919,15963684649318501,1), (1110331919,12071942291064751,1),
  (1111667760,11976564394281677,0), (1114275960,9379938345640052,0), (1119241919,14022429310170376,0), (1121873760,3555799132622927,0), (1122440760,13648480560201677,1), (1128543959,6920171863786276,0),
  (1134687960,12547779502120052,1), (1138504799,10121002854168301,1), (1142285760,15299085294730427,0), (1147138319,12471094597993126,1), (1148069160,13052310453669677,0), (1148955959,6360231190619401,0),
  (1160250480,5015692417998452,0), (1163921519,14297484268223251,1), (1165153799,13141726387495801,0), (1167550319,11196533507690626,1), (1168587000,8490092131433102,0), (1178793000,12932494378215602,1)
])

set_option maxRecDepth 4096 in
private def orb247 : Orbit := (49308808782358125, 1, [
  (50331648,36781947628228531,1), (100663296,8654105895611086,0), (117126119,30219697892546663,0), (143661719,16847324666960288,1), (174279719,1747488060730913,0), (203031479,9672252835958213,1),
  (203854439,36254999017374638,1), (235515719,5849594870782163,0), (237194039,28578965163010763,0), (240596039,35714857351435763,1), (261954119,38764501577464163,0), (265770839,10055137744289138,0),
  (296388839,7818468646501013,1), (346720487,15967173358300028,0), (397052135,30540931055297618,1), (438615119,44252244265391663,1), (463284479,30321998655786338,1), (469233119,33440130161976038,1),
  (500849039,7055794388905763,0), (530469119,24679069463586038,1), (531467039,13394570296745138,1), (555961439,48050876292431513,1), (561767519,7147461042509288,1), (585756479,49245518532923213,0),
  (587622719,6926165888804663,0), (616374479,10563208161218213,1), (617877839,28282598773566638,0), (623003519,41263625372256788,1), (623321039,25979314266042638,1), (673652687,9051338885627903,1),
  (723984335,3420828425427368,1), (774315983,1420120979707658,1), (816214439,4384784570053388,1), (817257719,42675748314862163,1), (818936039,9664726070512013,1), (843696119,13418678730744788,1),
  (852956039,31714839172403888,1), (878493719,33914687616472163,0), (913194119,23518971383820413,1), (913874519,44669673334448663,0), (937863479,3157142019994463,1), (939729719,23009765666675288,0),
  (943812119,1987551023370413,0), (994143767,8074684107553928,1), (1044475415,122740049870393,0), (1077510719,1153517843890913,0), (1082273519,14145172659655538,1), (1103949119,34068424550572913,1),
  (1107765839,5359060717397888,1), (1136880479,6841613521330088,1), (1143827039,47984054643037013,1), (1167498479,13180389429169463,0), (1174127519,43880806640208038,0), (1199619839,17943804686695388,1),
  (1201661039,34230963007628888,1), (1226421119,3683135645351663,0), (1228734479,2275467479372588,1), (1230600719,2833339863391538,1), (1280932367,48289561382501303,1), (1331264015,42676375053625268,0),
  (1381595663,37964441055621308,1), (1400678039,33627712006150763,0), (1403082119,17746323338906663,0), (1427751479,44549441506031963,1), (1431296039,12096291645700763,0), (1434698039,47102380102415138,0),
  (1459192439,30306016064336513,0), (1461914039,1284177542285138,1), (1464318119,32567736405992288,0), (1464998519,36567548345365538,0), (1495616519,12892266733508663,1), (1519605479,31407850458446963,1),
  (1526234519,12799458887127413,0), (1551726839,21164236956124763,0), (1552089719,10434302482015913,0), (1557170039,8141646191566388,1), (1584386039,30927003676456388,0), (1586790119,38586249364163,0),
  (1587788039,38062895864881388,0), (1638119687,41014361179330403,0), (1688451335,30706335261514868,0), (1720488719,29218610589580913,1), (1722167039,9070755853672013,1), (1725251519,12196207885649288,1),
  (1746927119,25687876022346038,1), (1750063439,46575231534969638,0), (1750743839,24848708457460388,0), (1779858479,47769873775461338,1), (1780681439,31475394928740263,0), (1786487519,29161482204141788,0),
  (1817423039,24503669508580763,0), (1844639039,10843385719553888,1), (1871712479,36772143979283213,0), (1873215839,43772228334597263,1), (1903833839,5089917962892263,0), (1904196719,28661763511293413,1),
  (1905875039,40671827546487638,0), (1956206687,27187023266817278,0), (2006538335,442727754882368,0), (2041977719,47538879465239663,0), (2068416119,48295867400818538,1), (2070729479,46888199234839463,0),
  (2071552439,19874414131084013,0), (2072232839,23874226070457263,0), (2077676039,32290247819967638,0), (2103213719,28058512509815288,0), (2133468839,106136612219138,0), (2133831719,6527092149365288,0),
  (2135510039,27112601190187013,1), (2160270119,35154276353233538,0), (2164449719,45023786828307788,1), (2169212519,38720690381410538,0), (2193201479,7927465323990713,0), (2221506119,43544105666098538,1),
  (2225322839,46992660604026638,1), (2275654487,24152825409126278,0), (2325986135,31515413442300743,1), (2367549119,14822876177897288,0), (2392218479,7324214322512588,1), (2422836479,35101602744420713,0),
  (2429465519,16493211173101163,0), (2453454479,24289488641005088,1), (2454277439,7995009794284013,0), (2460083519,5681097069685538,0), (2460401039,11835398477540138,0), (2484895439,14333785702123388,0),
  (2485575839,5470430133055388,0), (2516193839,46110986063404763,0), (2521637039,35232256550253263,0), (2571968687,15575730486229778,1), (2622300335,42492931751933618,1), (2672631983,928239393887033,1),
  (2689038119,15992255042301038,0), (2720654039,11046531783299513,0), (2745148439,45702837778985888,1), (2776809719,4578127375359038,0), (2780892119,11426109000343538,0), (2781572519,28289088448158038,0),
  (2803248119,11766699065158538,0), (2807064839,25934560260121013,1), (2809106039,3632216055730763,0), (2836179479,33848696818273838,0), (2837682839,6547001151077888,1), (2864484119,41595140892092288,0),
  (2868300839,34324389572986013,0), (2868663719,6443565087622163,1), (2873744039,10582492551393263,0), (2924075687,27176711283886028,0), (2974407335,2056553083622993,1), (3006444719,40327709801416538,0),
  (3041145119,40651299825799163,1), (3066637439,10426575369472763,1), (3067680719,31566649103026538,0), (3096432479,11621217609964463,1), (3097935839,27196746970906013,1), (3103379039,9886433703533888,0),
  (3132999119,48948321292282913,1), (3163617119,38136207188867288,0), (3189109439,37925540252237138,1), (3189789839,22630600928948513,0), (3191831039,13191424232999513,1), (3242162687,13349373371372903,1),
  (3292494335,21101754359348618,0), (3329612039,6342205170063263,0), (3332696519,35193992218923038,1), (3358551719,24253390808184038,0), (3362634119,41820678690202913,1), (3388806839,15595766173249763,0),
  (3389169719,578109196327163,0), (3390848039,31882924494183263,1), (3393252119,48159454598042288,0), (3393932519,39296099028974288,0), (3415608119,1335097131906038,0), (3417921479,49236237748285088,0),
  (3418744439,22222452644529638,1), (3423870119,45922785500254163,1), (3449362439,32848951055182763,0), (3455168519,4808703313701788,0), (3479980439,9173669443325888,0), (3480660839,2454175125664763,0),
  (3485786519,15435201724354913,1), (3486104039,150890618140763,0), (3515724119,22061888195634788,0), (3516404519,41068728894856163,1), (3536379000,1,0)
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

private def orbList_6 : List Orbit := [orb115, orb116, orb117, orb118, orb119, orb120, orb121, orb122, orb123, orb124, orb125, orb126, orb127, orb128, orb129, orb130, orb131, orb132, orb133, orb134]
private def orbList_6_ok : PLift (∀ o ∈ orbList_6, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_7 : List Orbit := [orb135, orb136, orb137, orb138, orb139, orb140, orb141, orb142, orb143, orb144, orb145, orb146, orb147, orb148, orb149]
private def orbList_7_ok : PLift (∀ o ∈ orbList_7, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_8 : List Orbit := [orb150, orb151, orb152, orb153]
private def orbList_8_ok : PLift (∀ o ∈ orbList_8, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_9 : List Orbit := [orb154]
private def orbList_9_ok : PLift (∀ o ∈ orbList_9, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_10 : List Orbit := [orb155]
private def orbList_10_ok : PLift (∀ o ∈ orbList_10, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_11 : List Orbit := [orb156]
private def orbList_11_ok : PLift (∀ o ∈ orbList_11, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_12 : List Orbit := [orb157]
private def orbList_12_ok : PLift (∀ o ∈ orbList_12, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_13 : List Orbit := [orb158]
private def orbList_13_ok : PLift (∀ o ∈ orbList_13, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_14 : List Orbit := [orb159]
private def orbList_14_ok : PLift (∀ o ∈ orbList_14, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_15 : List Orbit := [orb160]
private def orbList_15_ok : PLift (∀ o ∈ orbList_15, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_16 : List Orbit := [orb161]
private def orbList_16_ok : PLift (∀ o ∈ orbList_16, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_17 : List Orbit := [orb162]
private def orbList_17_ok : PLift (∀ o ∈ orbList_17, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_18 : List Orbit := [orb163]
private def orbList_18_ok : PLift (∀ o ∈ orbList_18, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_19 : List Orbit := [orb164]
private def orbList_19_ok : PLift (∀ o ∈ orbList_19, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_20 : List Orbit := [orb165, orb166, orb167, orb168, orb169]
private def orbList_20_ok : PLift (∀ o ∈ orbList_20, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_21 : List Orbit := [orb170, orb171, orb172, orb173, orb174]
private def orbList_21_ok : PLift (∀ o ∈ orbList_21, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_22 : List Orbit := [orb175, orb176, orb177, orb178, orb179]
private def orbList_22_ok : PLift (∀ o ∈ orbList_22, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_23 : List Orbit := [orb180, orb181, orb182, orb183, orb184]
private def orbList_23_ok : PLift (∀ o ∈ orbList_23, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_24 : List Orbit := [orb185, orb186, orb187, orb188, orb189]
private def orbList_24_ok : PLift (∀ o ∈ orbList_24, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_25 : List Orbit := [orb190, orb191, orb192, orb193, orb194]
private def orbList_25_ok : PLift (∀ o ∈ orbList_25, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_26 : List Orbit := [orb195, orb196, orb197, orb198, orb199]
private def orbList_26_ok : PLift (∀ o ∈ orbList_26, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_27 : List Orbit := [orb200, orb201, orb202, orb203, orb204]
private def orbList_27_ok : PLift (∀ o ∈ orbList_27, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_28 : List Orbit := [orb205, orb206, orb207, orb208, orb209, orb210, orb211, orb212, orb213, orb214, orb215]
private def orbList_28_ok : PLift (∀ o ∈ orbList_28, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_29 : List Orbit := [orb216]
private def orbList_29_ok : PLift (∀ o ∈ orbList_29, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_30 : List Orbit := [orb217]
private def orbList_30_ok : PLift (∀ o ∈ orbList_30, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_31 : List Orbit := [orb218]
private def orbList_31_ok : PLift (∀ o ∈ orbList_31, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_32 : List Orbit := [orb219]
private def orbList_32_ok : PLift (∀ o ∈ orbList_32, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_33 : List Orbit := [orb220]
private def orbList_33_ok : PLift (∀ o ∈ orbList_33, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_34 : List Orbit := [orb221]
private def orbList_34_ok : PLift (∀ o ∈ orbList_34, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_35 : List Orbit := [orb222]
private def orbList_35_ok : PLift (∀ o ∈ orbList_35, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_36 : List Orbit := [orb223]
private def orbList_36_ok : PLift (∀ o ∈ orbList_36, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_37 : List Orbit := [orb224]
private def orbList_37_ok : PLift (∀ o ∈ orbList_37, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_38 : List Orbit := [orb225]
private def orbList_38_ok : PLift (∀ o ∈ orbList_38, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_39 : List Orbit := [orb226]
private def orbList_39_ok : PLift (∀ o ∈ orbList_39, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_40 : List Orbit := [orb227]
private def orbList_40_ok : PLift (∀ o ∈ orbList_40, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_41 : List Orbit := [orb228, orb229, orb230]
private def orbList_41_ok : PLift (∀ o ∈ orbList_41, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_42 : List Orbit := [orb231]
private def orbList_42_ok : PLift (∀ o ∈ orbList_42, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_43 : List Orbit := [orb232, orb233, orb234, orb235]
private def orbList_43_ok : PLift (∀ o ∈ orbList_43, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_44 : List Orbit := [orb236, orb237, orb238, orb239]
private def orbList_44_ok : PLift (∀ o ∈ orbList_44, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_45 : List Orbit := [orb240, orb241, orb242]
private def orbList_45_ok : PLift (∀ o ∈ orbList_45, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_46 : List Orbit := [orb243, orb244]
private def orbList_46_ok : PLift (∀ o ∈ orbList_46, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_47 : List Orbit := [orb245]
private def orbList_47_ok : PLift (∀ o ∈ orbList_47, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_48 : List Orbit := [orb246]
private def orbList_48_ok : PLift (∀ o ∈ orbList_48, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_49 : List Orbit := [orb247]
private def orbList_49_ok : PLift (∀ o ∈ orbList_49, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49)))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok.down (forall_append orbList_1_ok.down (forall_append orbList_2_ok.down (forall_append orbList_3_ok.down (forall_append orbList_4_ok.down (forall_append orbList_5_ok.down (forall_append orbList_6_ok.down (forall_append orbList_7_ok.down (forall_append orbList_8_ok.down (forall_append orbList_9_ok.down (forall_append orbList_10_ok.down (forall_append orbList_11_ok.down (forall_append orbList_12_ok.down (forall_append orbList_13_ok.down (forall_append orbList_14_ok.down (forall_append orbList_15_ok.down (forall_append orbList_16_ok.down (forall_append orbList_17_ok.down (forall_append orbList_18_ok.down (forall_append orbList_19_ok.down (forall_append orbList_20_ok.down (forall_append orbList_21_ok.down (forall_append orbList_22_ok.down (forall_append orbList_23_ok.down (forall_append orbList_24_ok.down (forall_append orbList_25_ok.down (forall_append orbList_26_ok.down (forall_append orbList_27_ok.down (forall_append orbList_28_ok.down (forall_append orbList_29_ok.down (forall_append orbList_30_ok.down (forall_append orbList_31_ok.down (forall_append orbList_32_ok.down (forall_append orbList_33_ok.down (forall_append orbList_34_ok.down (forall_append orbList_35_ok.down (forall_append orbList_36_ok.down (forall_append orbList_37_ok.down (forall_append orbList_38_ok.down (forall_append orbList_39_ok.down (forall_append orbList_40_ok.down (forall_append orbList_41_ok.down (forall_append orbList_42_ok.down (forall_append orbList_43_ok.down (forall_append orbList_44_ok.down (forall_append orbList_45_ok.down (forall_append orbList_46_ok.down (forall_append orbList_47_ok.down (forall_append orbList_48_ok.down (orbList_49_ok.down)))))))))))))))))))))))))))))))))))))))))))))))))

private def list_0 : List ℕ := [135375, 142989, 144825, 154583, 163725, 164033, 171593, 173385, 180789, 181365, 190239, 190703, 192285, 192383, 332565, 334035, 340725, 341903, 350889, 353033, 360339, 362385, 370253, 370883, 378525, 379239, 379815, 531015, 531533, 532485]
private def rows_ok_0 : PLift (checkRows orbitTable list_0 [
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(114,1,3),(205,1,8),(236,17,19),(142,10,6),(172,8,11),(156,13,23),(217,5,16),(61,0,4),(96,12,7),(75,44,167),(224,41,130),(190,136,30),(168,81,114),(165,297,66),(246,67,179),(230,94,73),(243,54,16),(231,29,59),(247,0,16),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(115,2,7),(209,19,10),(241,5,14),(138,1,0),(183,4,7),(157,0,11),(223,19,34),(39,0,2),(97,3,1),(75,107,118),(224,167,242),(191,29,3),(169,2,14),(165,105,226),(246,156,279),(229,4,2),(244,19,7),(231,227,8),(247,0,17),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(111,11,5),(207,15,29),(237,9,18),(137,8,7),(193,8,17),(160,44,8),(221,34,49),(45,1,8),(100,4,3),(75,117,148),(224,233,4),(190,39,86),(168,79,125),(165,72,186),(246,263,79),(230,97,93),(243,75,38),(231,183,215),(247,0,18),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(115,8,4),(209,7,1),(241,26,1),(125,0,3),(181,10,15),(157,25,40),(223,32,45),(31,6,4),(79,5,10),(76,91,43),(224,146,224),(199,37,91),(173,104,23),(165,39,210),(246,192,5),(228,55,76),(245,56,28),(231,68,106),(247,0,19),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(117,0,6),(210,19,0),(233,18,25),(139,12,6),(167,11,4),(161,40,10),(226,34,3),(15,6,1),(80,6,9),(75,77,101),(224,305,97),(190,126,53),(168,76,11),(165,232,130),(246,26,170),(230,98,131),(243,5,90),(231,247,37),(247,0,20),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(117,3,6),(210,12,13),(233,17,23),(131,4,1),(187,6,0),(161,4,18),(226,9,22),(33,0,3),(95,1,8),(76,9,25),(224,17,124),(199,79,6),(173,103,37),(165,117,25),(246,86,215),(228,56,95),(245,74,50),(231,225,9),(247,0,21),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(113,12,4),(208,7,16),(238,29,2),(151,10,7),(176,4,17),(155,32,0),(222,38,6),(29,3,6),(93,10,4),(76,27,93),(224,48,152),(199,36,113),(173,49,125),(165,306,259),(246,51,193),(228,27,85),(245,71,47),(231,49,94),(247,0,22),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(120,5,2),(206,12,19),(240,15,3),(121,0,5),(182,6,1),(154,6,19),(219,35,2),(55,0,1),(82,0,3),(75,156,78),(224,197,300),(190,12,96),(168,42,119),(165,187,146),(246,140,292),(230,56,111),(243,51,27),(231,81,130),(247,0,23),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(113,0,6),(208,3,13),(238,35,20),(134,1,0),(180,0,7),(155,5,19),(222,24,41),(50,0,1),(92,1,0),(75,26,16),(224,309,112),(191,0,26),(169,1,26),(165,115,107),(246,313,159),(229,6,25),(244,9,4),(231,112,150),(247,0,24),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(110,8,1),(212,8,19),(234,18,3),(124,2,1),(170,15,11),(158,3,19),(220,10,24),(40,7,1),(86,7,6),(75,1,181),(224,260,61),(190,58,15),(168,43,134),(165,148,144),(246,268,114),(230,81,12),(243,105,84),(231,7,51),(247,0,25),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(116,5,4),(213,7,2),(242,14,7),(123,0,1),(201,2,0),(159,31,1),(225,3,20),(60,0,1),(83,2,0),(75,105,172),(224,183,296),(191,12,4),(169,0,30),(165,197,245),(246,198,56),(229,7,29),(244,17,12),(231,11,55),(247,0,26),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(112,2,8),(215,9,1),(232,16,27),(150,10,14),(175,6,2),(164,19,36),(216,15,30),(21,1,5),(89,4,9),(76,94,15),(224,143,246),(199,102,63),(173,7,107),(165,38,86),(246,52,211),(228,125,79),(245,32,18),(231,40,83),(247,0,27),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(116,6,2),(213,5,0),(242,1,13),(127,4,7),(186,11,8),(159,9,26),(225,33,5),(43,3,0),(98,1,6),(75,120,32),(224,270,75),(190,101,65),(168,40,5),(165,36,90),(246,219,85),(230,58,8),(243,95,80),(231,149,188),(247,0,28),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(113,5,4),(208,10,4),(238,27,7),(151,14,4),(176,0,15),(155,32,2),(222,36,6),(29,4,1),(93,2,9),(76,38,105),(224,282,91),(199,74,47),(173,101,70),(165,48,98),(246,43,204),(228,61,8),(245,30,17),(231,194,233),(247,0,29),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(119,8,9),(214,0,5),(235,10,4),(149,5,6),(189,1,2),(163,33,16),(227,27,10),(19,6,4),(90,4,7),(75,75,158),(224,210,110),(190,82,89),(168,34,41),(165,171,11),(246,281,258),(230,101,39),(243,92,40),(231,22,99),(247,0,46),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(114,7,3),(205,16,0),(236,11,5),(142,0,2),(172,0,2),(156,17,0),(217,27,11),(34,2,1),(96,11,13),(75,116,27),(224,30,217),(190,76,85),(168,30,38),(165,294,143),(246,44,8),(230,75,18),(243,63,11),(231,248,74),(247,0,47),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(115,3,7),(209,18,8),(241,10,2),(148,2,6),(200,7,8),(157,28,10),(223,31,13),(24,1,0),(84,4,11),(75,114,85),(224,78,264),(190,112,129),(168,104,115),(165,119,315),(246,294,274),(230,10,108),(243,6,68),(231,27,108),(247,0,48),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(117,3,6),(210,1,13),(233,13,9),(131,7,0),(187,9,10),(161,9,36),(226,33,18),(44,0,3),(95,4,9),(76,7,133),(224,98,280),(199,120,134),(173,132,15),(165,71,266),(246,66,47),(228,6,110),(245,21,78),(231,50,136),(247,0,49),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(115,6,7),(209,12,4),(241,13,7),(138,3,2),(183,6,0),(157,0,29),(223,3,34),(39,3,1),(97,2,0),(75,60,127),(224,13,209),(191,32,38),(169,39,7),(165,302,242),(246,100,91),(229,11,5),(244,19,5),(231,180,8),(247,0,50),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(111,6,5),(207,19,11),(237,11,6),(147,12,7),(166,12,15),(160,2,35),(221,39,18),(26,4,3),(78,15,9),(76,4,68),(224,122,316),(199,135,34),(173,91,123),(165,152,92),(246,254,243),(228,86,60),(245,38,102),(231,123,192),(247,0,51),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(117,2,8),(210,17,16),(233,3,1),(141,1,0),(184,0,3),(161,24,8),(226,26,13),(27,1,0),(104,1,0),(75,134,102),(224,205,113),(191,7,14),(169,38,11),(165,76,59),(246,291,289),(229,12,10),(244,26,14),(231,91,173),(247,0,52),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(117,3,6),(210,15,13),(233,14,12),(139,4,2),(167,8,13),(161,2,31),(226,14,42),(46,1,0),(80,3,0),(75,152,141),(224,294,187),(190,68,113),(168,27,70),(165,229,219),(246,317,314),(230,79,77),(243,14,87),(231,219,52),(247,0,53),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(113,5,4),(208,1,4),(238,23,26),(151,15,1),(176,2,7),(155,37,20),(222,15,1),(38,4,2),(93,7,11),(76,35,79),(224,39,248),(199,115,30),(173,128,51),(165,303,22),(246,21,29),(228,10,23),(245,76,46),(231,24,111),(247,0,54),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(112,6,8),(215,4,10),(232,21,22),(150,15,1),(175,5,13),(164,35,20),(216,29,16),(21,2,4),(89,14,1),(76,47,95),(224,108,304),(199,54,107),(173,10,69),(165,271,304),(246,104,110),(228,19,33),(245,52,20),(231,48,139),(247,0,55),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(113,2,6),(208,0,9),(238,4,9),(126,12,4),(196,3,11),(155,35,18),(222,35,20),(74,3,2),(91,3,10),(75,40,169),(224,212,135),(190,10,81),(168,103,24),(165,124,202),(246,137,154),(230,14,41),(243,89,56),(231,157,234),(247,0,56),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(120,8,3),(206,6,14),(240,9,13),(153,4,1),(177,1,6),(154,27,13),(219,32,18),(32,0,2),(81,5,3),(75,96,54),(224,276,181),(191,30,8),(169,37,17),(165,237,309),(246,65,80),(229,13,22),(244,3,29),(231,154,232),(247,0,57),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(112,4,8),(215,12,19),(232,4,10),(152,7,4),(204,9,3),(164,22,7),(216,13,0),(51,0,3),(105,1,7),(75,71,37),(224,237,150),(190,25,93),(168,31,101),(165,264,27),(246,3,24),(230,110,135),(243,81,52),(231,54,145),(247,0,58),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(117,4,6),(210,6,10),(233,4,16),(139,5,11),(167,3,0),(161,12,11),(226,32,31),(15,2,4),(80,5,10),(75,144,3),(224,185,176),(190,40,24),(168,20,141),(165,286,211),(246,23,171),(230,125,24),(243,71,8),(231,66,185),(247,0,82),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(119,7,9),(214,4,7),(235,5,16),(133,7,3),(192,10,9),(163,2,0),(227,25,23),(13,1,0),(107,2,9),(76,14,54),(224,232,222),(199,116,96),(173,4,121),(165,69,300),(246,309,138),(228,42,88),(245,61,0),(231,211,90),(247,0,83),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(110,3,1),(212,0,4),(234,26,7),(124,12,7),(170,7,3),(158,41,40),(220,35,34),(70,0,1),(86,0,4),(75,178,63),(224,2,310),(190,38,20),(168,18,140),(165,96,26),(246,101,246),(230,104,6),(243,44,91),(231,45,170),(247,0,84),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_1 : List ℕ := [539175, 540143, 540353, 549339, 549593, 551385, 560933, 569333, 577689, 578153, 587603, 587715, 588233, 730725, 738339, 747789, 749835, 757239, 757493, 759285, 759383, 766943, 767153, 776603, 778283, 927915, 938625, 946493, 946815, 955689]
private def rows_ok_1 : PLift (checkRows orbitTable list_1 [
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(111,2,8),(207,6,18),(237,31,10),(137,16,14),(193,14,12),(160,6,5),(221,38,36),(62,0,1),(100,14,7),(75,175,121),(224,44,42),(190,75,64),(168,89,75),(165,239,198),(246,38,187),(230,35,88),(243,101,37),(231,71,195),(247,0,85),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(111,3,5),(207,3,16),(237,22,38),(147,14,11),(166,5,3),(160,2,1),(221,20,18),(26,0,5),(78,3,2),(76,97,61),(224,40,37),(199,103,93),(173,26,18),(165,291,269),(246,197,37),(228,81,132),(245,79,26),(231,172,43),(247,0,86),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(115,0,4),(209,11,17),(241,28,12),(125,7,5),(181,14,12),(157,31,30),(223,40,39),(41,3,4),(79,7,3),(76,56,20),(224,60,56),(199,80,71),(173,119,113),(165,176,151),(246,120,271),(228,31,99),(245,1,53),(231,98,216),(247,0,87),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(111,4,8),(207,25,13),(237,33,14),(130,2,3),(178,10,0),(160,24,25),(221,5,6),(65,0,4),(88,3,4),(75,128,157),(224,297,299),(191,18,19),(169,35,36),(165,102,122),(246,153,312),(229,20,0),(244,13,31),(231,226,105),(247,0,88),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(115,9,4),(209,9,21),(241,4,24),(125,8,10),(181,3,4),(157,25,26),(223,44,45),(31,2,1),(79,9,12),(76,16,42),(224,230,234),(199,5,7),(173,24,31),(165,68,83),(246,89,240),(228,83,12),(245,99,48),(231,75,203),(247,0,89),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(111,6,5),(207,22,11),(237,8,29),(137,3,6),(193,10,11),(160,49,50),(221,43,44),(16,0,2),(100,0,2),(75,146,10),(224,80,86),(190,122,135),(168,16,23),(165,262,284),(246,176,25),(230,106,45),(243,83,28),(231,116,231),(247,0,90),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(111,11,5),(207,4,29),(237,19,1),(147,1,9),(166,16,0),(160,2,3),(221,17,18),(26,1,2),(78,14,4),(76,106,77),(224,271,283),(199,1,21),(173,78,97),(165,33,108),(246,191,53),(228,114,70),(245,38,98),(231,64,192),(247,0,91),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(118,3,6),(211,7,10),(239,5,23),(132,9,2),(188,5,9),(162,13,16),(218,30,33),(58,0,3),(99,4,1),(76,96,118),(224,69,84),(199,12,49),(173,1,32),(165,74,189),(246,158,16),(228,47,21),(245,34,95),(231,96,223),(247,0,92),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(119,3,1),(214,10,16),(235,21,11),(129,1,0),(203,0,3),(163,1,4),(227,31,34),(48,1,0),(87,1,0),(75,160,83),(224,249,263),(191,16,31),(169,34,5),(165,31,195),(246,115,298),(229,21,19),(244,32,20),(231,199,77),(247,0,93),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(113,9,4),(208,15,27),(238,28,18),(151,8,5),(176,5,11),(155,37,40),(222,45,1),(38,0,1),(93,6,3),(76,0,88),(224,195,216),(199,123,20),(173,117,22),(165,184,43),(246,278,149),(228,37,29),(245,76,43),(231,222,111),(247,0,94),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(116,0,2),(213,14,8),(242,8,3),(128,0,2),(185,7,10),(159,17,21),(225,22,25),(72,1,2),(85,1,3),(76,53,64),(224,92,116),(199,25,77),(173,116,36),(165,267,166),(246,160,45),(228,38,51),(245,97,64),(231,138,14),(247,0,95),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(112,5,8),(215,2,16),(232,11,2),(152,3,5),(204,0,5),(164,22,25),(216,43,0),(51,1,2),(105,0,4),(75,30,46),(224,105,125),(190,33,87),(168,17,69),(165,140,47),(246,267,142),(230,132,4),(243,81,47),(231,4,145),(247,0,96),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(110,9,1),(212,2,16),(234,15,10),(143,11,2),(202,11,3),(158,16,20),(220,36,39),(63,3,4),(102,1,2),(76,70,86),(224,142,161),(199,104,15),(173,0,55),(165,234,131),(246,237,118),(228,50,62),(245,70,37),(231,162,42),(247,0,97),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(118,0,6),(211,17,20),(239,26,27),(145,13,14),(198,8,2),(162,32,2),(218,16,34),(17,6,2),(103,1,3),(75,62,86),(224,262,66),(190,19,115),(168,45,0),(165,15,29),(246,230,235),(230,30,36),(243,108,31),(231,169,82),(247,0,118),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(110,6,4),(212,18,24),(234,17,20),(144,2,3),(197,5,3),(158,15,34),(220,32,2),(42,3,2),(106,3,0),(75,119,35),(224,89,186),(191,37,27),(169,32,22),(165,136,192),(246,4,20),(229,26,31),(244,0,15),(231,124,32),(247,0,119),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(114,0,6),(205,23,10),(236,7,15),(146,0,3),(174,1,8),(156,41,11),(217,8,24),(56,3,2),(108,1,3),(75,4,2),(224,265,79),(191,9,6),(169,31,24),(165,222,8),(246,210,224),(229,27,37),(244,6,22),(231,25,190),(247,0,120),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(114,1,3),(205,21,8),(236,20,24),(142,13,7),(172,12,10),(156,17,35),(217,40,11),(34,3,0),(96,9,1),(75,25,47),(224,45,165),(190,91,70),(168,3,121),(165,65,170),(246,231,257),(230,126,33),(243,63,2),(231,158,74),(247,0,121),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(111,10,8),(207,12,2),(237,37,7),(130,5,4),(178,3,2),(160,24,43),(221,40,6),(65,3,2),(88,2,0),(75,80,165),(224,155,266),(191,21,17),(169,29,28),(165,295,134),(246,98,122),(229,28,3),(244,13,30),(231,179,105),(247,0,122),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(115,1,4),(209,20,15),(241,11,19),(125,13,12),(181,9,7),(157,25,45),(223,27,45),(31,5,0),(79,8,4),(76,119,48),(224,93,200),(199,13,2),(173,9,2),(165,261,94),(246,17,50),(228,108,22),(245,99,45),(231,30,203),(247,0,123),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(111,11,5),(207,9,29),(237,15,25),(137,12,11),(193,16,15),(160,49,19),(221,23,44),(16,3,1),(100,13,8),(75,104,18),(224,236,47),(190,134,123),(168,1,136),(165,135,298),(246,121,143),(230,128,50),(243,83,24),(231,62,231),(247,0,124),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(114,5,3),(205,6,2),(236,25,4),(122,8,7),(179,11,10),(156,19,39),(217,18,35),(14,3,0),(109,5,1),(76,22,102),(224,244,58),(199,106,100),(173,67,60),(165,149,310),(246,252,276),(228,129,53),(245,19,69),(231,119,33),(247,0,125),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(117,7,6),(210,4,2),(233,2,10),(131,3,6),(187,5,7),(161,4,22),(226,5,22),(33,5,1),(95,3,7),(76,40,31),(224,272,102),(199,59,61),(173,8,11),(165,20,231),(246,214,255),(228,111,43),(245,16,66),(231,184,121),(247,0,126),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(119,6,9),(214,9,8),(235,6,14),(133,2,4),(192,4,5),(163,30,5),(227,20,40),(13,2,4),(107,4,7),(76,135,125),(224,293,117),(199,41,45),(173,106,110),(165,223,106),(246,132,173),(228,65,135),(245,41,93),(231,122,38),(247,0,127),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(120,4,2),(206,18,1),(240,1,12),(135,0,2),(194,6,7),(154,12,32),(219,3,24),(30,6,3),(77,2,6),(76,51,107),(224,171,306),(199,82,98),(173,105,120),(165,296,243),(246,19,68),(228,66,16),(245,58,13),(231,19,198),(247,0,128),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(115,5,4),(209,22,6),(241,6,22),(125,4,11),(181,2,6),(157,25,47),(223,24,45),(31,6,3),(79,2,10),(76,130,62),(224,8,145),(199,57,72),(173,65,83),(165,305,260),(246,7,64),(228,131,98),(245,56,12),(231,176,106),(247,0,129),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(111,12,5),(207,28,27),(237,39,26),(137,13,2),(193,6,19),(160,12,46),(221,47,30),(45,0,7),(100,1,6),(75,90,74),(224,140,38),(190,104,37),(168,132,64),(165,201,292),(246,133,310),(230,37,0),(243,29,58),(231,160,128),(247,0,150),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(118,2,6),(211,8,12),(239,2,21),(145,4,1),(198,15,5),(162,32,19),(218,0,34),(17,4,1),(103,0,13),(75,13,99),(224,132,31),(190,28,109),(168,32,113),(165,207,49),(246,175,48),(230,57,42),(243,108,26),(231,126,82),(247,0,151),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(114,2,3),(205,20,5),(236,2,27),(122,9,0),(179,5,0),(156,19,8),(217,2,35),(14,1,4),(109,7,9),(76,115,92),(224,173,107),(199,68,22),(173,134,90),(165,288,165),(246,194,77),(228,126,127),(245,62,96),(231,171,140),(247,0,152),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(117,1,6),(210,11,18),(233,11,7),(139,0,1),(167,10,5),(161,12,0),(226,0,31),(15,5,0),(80,2,4),(75,58,23),(224,198,133),(190,51,7),(168,130,88),(165,55,247),(246,216,99),(230,38,40),(243,71,0),(231,218,185),(247,0,153),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(114,4,6),(205,12,3),(236,13,8),(146,2,4),(174,3,0),(156,41,28),(217,36,24),(56,0,1),(108,0,2),(75,150,15),(224,136,43),(191,10,2),(169,25,18),(165,99,21),(246,151,34),(229,34,39),(244,6,21),(231,224,190),(247,0,154),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_2 : List ℕ := [956153, 957833, 966975, 976425, 984293, 984503, 985133, 1127625, 1135815, 1145265, 1154139, 1154393, 1164165, 1164683, 1165733, 1172325, 1173503, 1182953, 1343393, 1343715, 1344233, 1351875, 1354733, 1362615, 1373325, 1373535, 1380939, 1381515, 1382775, 1523783]
private def rows_ok_2 : PLift (checkRows orbitTable list_2 [
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(115,5,4),(209,14,6),(241,3,0),(125,6,9),(181,5,0),(157,31,19),(223,5,39),(41,0,2),(79,6,11),(76,128,34),(224,76,311),(199,92,60),(173,95,63),(165,256,178),(246,311,195),(228,90,112),(245,1,44),(231,249,216),(247,0,155),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(110,0,1),(212,17,9),(234,8,6),(143,8,10),(202,0,13),(158,43,32),(220,25,14),(53,2,1),(102,8,0),(76,72,123),(224,215,148),(199,65,39),(173,54,21),(165,265,196),(246,305,190),(228,17,41),(245,104,42),(231,159,133),(247,0,156),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(114,2,3),(205,7,5),(236,3,0),(142,5,15),(172,6,1),(156,13,2),(217,25,16),(61,6,3),(96,10,2),(75,55,21),(224,74,315),(190,21,1),(168,29,8),(165,132,118),(246,131,31),(230,59,103),(243,54,106),(231,93,59),(247,0,157),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(111,12,5),(207,23,27),(237,32,34),(137,1,17),(193,7,5),(160,44,33),(221,8,49),(45,10,4),(100,16,9),(75,126,177),(224,258,193),(190,62,52),(168,28,22),(165,217,253),(246,18,233),(230,62,120),(243,75,20),(231,240,215),(247,0,158),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(119,7,9),(214,1,7),(235,19,22),(133,8,9),(192,0,1),(163,26,17),(227,8,0),(64,3,2),(107,5,8),(76,60,17),(224,9,253),(199,109,111),(173,131,135),(165,293,63),(246,46,265),(228,130,71),(245,35,82),(231,44,23),(247,0,159),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(120,7,2),(206,10,15),(240,6,8),(135,4,5),(194,10,11),(154,12,4),(219,33,24),(30,4,2),(77,0,3),(76,18,114),(224,24,273),(199,88,89),(173,92,96),(165,177,258),(246,275,182),(228,92,24),(245,58,7),(231,220,198),(247,0,160),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(118,0,6),(211,11,20),(239,13,15),(132,5,7),(188,12,13),(162,13,5),(218,42,33),(58,1,2),(99,2,3),(76,32,132),(224,88,16),(199,28,33),(173,111,114),(165,145,224),(246,41,262),(228,103,34),(245,34,81),(231,245,223),(247,0,161),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(113,3,4),(208,11,6),(238,32,6),(126,6,5),(196,13,1),(155,22,26),(222,28,32),(54,3,2),(91,13,12),(75,5,153),(224,208,231),(190,84,128),(168,19,65),(165,249,114),(246,35,74),(230,82,13),(243,65,85),(231,2,13),(247,0,3),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(111,1,5),(207,17,20),(237,4,21),(137,0,4),(193,13,0),(160,12,15),(221,27,30),(45,9,6),(100,15,5),(75,51,81),(224,295,11),(190,111,32),(168,118,39),(165,84,312),(246,88,119),(230,64,9),(243,29,53),(231,115,128),(247,0,4),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(115,8,4),(209,16,1),(241,27,8),(148,10,5),(200,11,1),(157,34,39),(223,4,9),(66,6,5),(84,3,13),(75,122,61),(224,172,202),(190,16,88),(168,117,52),(165,161,125),(246,277,2),(230,65,26),(243,50,79),(231,16,28),(247,0,5),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(110,11,4),(212,22,11),(234,28,11),(144,1,0),(197,0,6),(158,15,22),(220,43,2),(42,0,1),(106,2,1),(75,34,53),(224,109,139),(191,39,24),(169,23,6),(165,213,227),(246,205,264),(229,1,35),(244,0,10),(231,21,32),(247,0,6),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(114,7,3),(205,9,0),(236,6,21),(122,5,3),(179,8,2),(156,19,25),(217,29,35),(14,5,2),(109,6,4),(76,87,98),(224,27,67),(199,76,16),(173,122,66),(165,167,180),(246,128,188),(228,13,133),(245,62,91),(231,129,140),(247,0,7),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(119,0,9),(214,6,3),(235,2,17),(149,4,3),(189,0,8),(163,33,39),(227,4,10),(19,2,1),(90,2,1),(75,82,7),(224,243,286),(190,106,55),(168,116,71),(165,6,77),(246,49,108),(230,67,66),(243,92,21),(231,79,99),(247,0,8),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(120,4,2),(206,4,1),(240,11,2),(135,8,9),(194,9,4),(154,28,34),(219,0,7),(30,5,0),(77,8,9),(76,108,58),(224,291,18),(199,44,129),(173,100,56),(165,95,162),(246,6,87),(228,123,124),(245,77,9),(231,229,241),(247,0,9),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(110,5,1),(212,5,1),(234,14,2),(143,0,1),(202,6,15),(158,43,1),(220,8,14),(53,3,0),(102,5,7),(76,41,131),(224,73,123),(199,73,32),(173,41,130),(165,141,212),(246,248,308),(228,45,48),(245,104,36),(231,114,133),(247,0,10),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(115,6,7),(209,3,4),(241,29,18),(148,11,0),(200,6,2),(157,28,36),(223,7,13),(24,2,3),(84,2,5),(75,123,124),(224,115,154),(190,141,102),(168,48,12),(165,270,67),(246,62,124),(230,117,129),(243,6,46),(231,85,108),(247,0,11),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(117,4,6),(210,9,10),(233,0,20),(131,2,5),(187,8,3),(161,9,16),(226,12,18),(44,2,1),(95,0,6),(76,13,23),(224,127,166),(199,3,110),(173,82,50),(165,214,10),(246,130,203),(228,118,128),(245,21,59),(231,117,136),(247,0,12),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(119,2,9),(214,13,17),(235,12,7),(133,1,5),(192,11,8),(163,30,38),(227,32,40),(13,5,3),(107,3,0),(76,67,3),(224,312,49),(199,52,29),(173,81,58),(165,290,139),(246,12,102),(228,119,11),(245,41,80),(231,17,38),(247,0,13),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(112,5,8),(215,11,16),(232,0,6),(150,8,6),(175,10,17),(164,13,37),(216,14,35),(73,2,1),(89,11,10),(76,81,5),(224,128,257),(199,132,40),(173,109,16),(165,205,255),(246,307,212),(228,39,107),(245,25,40),(231,6,67),(247,0,33),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(111,6,5),(207,1,11),(237,12,16),(137,10,9),(193,18,2),(160,12,34),(221,7,30),(45,2,5),(100,12,11),(75,0,92),(224,151,289),(190,116,23),(168,109,13),(165,276,12),(246,14,236),(230,85,15),(243,29,48),(231,61,128),(247,0,34),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(115,5,4),(209,22,6),(241,20,22),(125,2,1),(181,8,13),(157,1,21),(223,2,21),(41,5,1),(79,1,0),(76,50,117),(224,188,22),(199,53,95),(173,89,129),(165,58,101),(246,304,209),(228,5,74),(245,24,39),(231,208,20),(247,0,35),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(110,2,4),(212,21,7),(234,30,4),(124,0,3),(170,10,14),(158,46,21),(220,7,29),(57,0,2),(86,8,13),(75,43,19),(224,3,156),(190,9,63),(168,36,90),(165,225,316),(246,32,259),(230,137,80),(243,55,77),(231,69,134),(247,0,36),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(118,2,6),(211,1,12),(239,9,12),(132,0,3),(188,2,8),(162,40,15),(218,31,6),(47,2,4),(99,7,9),(76,36,39),(224,163,314),(199,127,51),(173,30,86),(165,174,281),(246,109,13),(228,73,14),(245,65,86),(231,243,56),(247,0,37),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(117,5,6),(210,14,5),(233,19,24),(139,13,8),(167,2,9),(161,12,33),(226,11,31),(15,7,10),(80,12,8),(75,151,45),(224,214,63),(190,66,139),(168,108,35),(165,120,272),(246,103,15),(230,90,54),(243,71,102),(231,132,185),(247,0,38),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(110,3,1),(212,6,4),(234,22,0),(124,9,4),(170,13,6),(158,36,11),(220,17,40),(40,0,3),(86,12,5),(75,73,66),(224,204,57),(190,127,72),(168,4,85),(165,128,18),(246,129,70),(230,113,95),(243,32,66),(231,87,152),(247,0,39),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(114,10,3),(205,14,13),(236,1,14),(142,1,14),(172,7,16),(156,17,43),(217,32,11),(34,3,4),(96,4,1),(75,79,69),(224,221,77),(190,107,49),(168,105,46),(165,14,221),(246,63,297),(230,68,51),(243,63,99),(231,10,74),(247,0,40),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(111,7,8),(207,0,8),(237,17,30),(130,1,0),(178,9,6),(160,24,51),(221,31,6),(65,3,1),(88,1,0),(75,137,6),(224,14,180),(191,28,13),(169,20,4),(165,257,181),(246,225,163),(229,9,8),(244,13,25),(231,34,105),(247,0,41),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(120,0,2),(206,3,7),(240,0,10),(121,2,1),(182,4,0),(154,15,40),(219,15,39),(22,3,0),(82,6,5),(75,115,173),(224,288,149),(190,18,110),(168,106,61),(165,282,215),(246,180,116),(230,96,91),(243,3,34),(231,187,1),(247,0,42),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(114,9,3),(205,11,15),(236,12,22),(142,3,4),(172,14,9),(156,13,37),(217,38,16),(61,0,1),(96,6,7),(75,149,41),(224,95,250),(190,35,125),(168,2,99),(165,209,150),(246,11,270),(230,114,115),(243,54,94),(231,238,59),(247,0,43),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(110,0,1),(212,17,9),(234,19,6),(143,6,3),(202,7,5),(158,16,6),(220,3,39),(63,3,2),(102,3,2),(76,126,44),(224,106,26),(199,62,58),(173,79,73),(165,4,51),(246,282,27),(228,26,18),(245,70,67),(231,191,42),(247,0,62),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_3 : List ℕ := [1524525, 1532139, 1533233, 1534283, 1541843, 1542683, 1543425, 1543635, 1553085, 1560489, 1562535, 1570403, 1570515, 1572083, 1580483, 1581225, 1581533, 1721715, 1729875, 1730589, 1730843, 1731053, 1732733, 1740615, 1749953, 1750065, 1750583, 1758225, 1759515, 1760985]
private def rows_ok_3 : PLift (checkRows orbitTable list_3 [
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(119,5,9),(214,18,11),(235,13,3),(149,8,7),(189,11,10),(163,19,9),(227,35,24),(19,0,5),(90,8,6),(75,145,38),(224,158,104),(190,4,2),(168,131,126),(165,157,200),(246,147,206),(230,130,123),(243,25,23),(231,100,197),(247,0,63),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(113,11,6),(208,21,18),(238,17,1),(134,2,3),(180,1,2),(155,5,45),(222,4,41),(50,2,3),(92,2,3),(75,17,164),(224,275,213),(191,34,36),(169,16,19),(165,280,57),(246,242,306),(229,15,17),(244,9,11),(231,46,150),(247,0,64),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(114,8,3),(205,22,19),(236,10,29),(122,2,4),(179,4,6),(156,42,31),(217,23,15),(25,3,2),(109,0,2),(76,46,26),(224,281,220),(199,108,117),(173,77,85),(165,88,173),(246,164,229),(228,28,40),(245,88,92),(231,103,202),(247,0,65),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(120,7,2),(206,16,15),(240,7,22),(135,3,6),(194,0,1),(154,8,0),(219,37,29),(18,1,0),(77,4,5),(76,110,100),(224,65,0),(199,0,9),(173,17,27),(165,127,228),(246,90,152),(228,96,106),(245,8,14),(231,228,80),(247,0,66),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(118,1,6),(211,13,14),(239,14,8),(132,1,8),(188,10,11),(162,40,31),(218,14,6),(47,5,1),(99,0,5),(76,127,29),(224,103,36),(199,97,114),(173,99,115),(165,2,137),(246,60,126),(228,67,94),(245,5,11),(231,53,161),(247,0,67),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(111,3,5),(207,10,16),(237,0,28),(147,13,2),(166,11,13),(160,26,16),(221,4,48),(35,6,5),(78,8,0),(76,101,6),(224,164,118),(199,10,35),(173,76,94),(165,164,301),(246,55,123),(228,30,58),(245,4,10),(231,3,118),(247,0,68),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(113,10,4),(208,14,20),(238,5,33),(126,2,9),(196,5,9),(155,22,14),(222,40,32),(54,0,1),(91,9,2),(75,109,168),(224,223,170),(190,99,114),(168,129,15),(165,1,147),(246,227,303),(230,133,21),(243,65,73),(231,165,13),(247,0,69),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(116,3,2),(213,15,4),(242,10,6),(127,8,3),(186,12,2),(159,9,0),(225,14,5),(43,4,2),(98,5,7),(75,112,174),(224,241,189),(190,78,97),(168,94,111),(165,199,28),(246,148,220),(230,86,121),(243,95,104),(231,88,188),(247,0,70),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(118,2,6),(211,3,12),(239,7,29),(145,7,3),(198,0,3),(162,37,29),(218,36,27),(49,4,2),(103,12,6),(75,180,154),(224,138,81),(190,118,11),(168,92,120),(165,279,158),(246,33,117),(230,89,139),(243,4,18),(231,239,102),(247,0,71),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(112,7,1),(215,17,8),(232,18,14),(140,1,0),(171,6,0),(164,34,28),(216,31,25),(68,0,2),(101,2,0),(75,59,91),(224,226,182),(191,33,5),(169,15,27),(165,206,123),(246,201,295),(229,16,33),(244,28,35),(231,18,131),(247,0,72),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(112,9,8),(215,13,6),(232,24,23),(152,1,0),(204,2,6),(164,11,5),(216,18,9),(23,0,1),(105,5,3),(75,72,132),(224,5,269),(190,27,67),(168,91,133),(165,54,287),(246,228,1),(230,92,19),(243,22,41),(231,151,5),(247,0,73),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(111,12,5),(207,30,27),(237,36,35),(147,15,0),(166,18,7),(160,9,0),(221,21,13),(35,9,4),(78,13,1),(76,113,73),(224,62,20),(199,67,125),(173,57,108),(165,126,93),(246,253,36),(228,25,113),(245,85,3),(231,201,60),(247,0,74),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(117,0,6),(210,3,0),(233,22,21),(139,7,10),(167,6,12),(161,12,6),(226,38,31),(15,5,9),(80,11,4),(75,110,56),(224,72,29),(190,79,130),(168,95,6),(165,0,283),(246,42,134),(230,119,60),(243,71,96),(231,76,185),(247,0,75),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(112,4,8),(215,0,19),(232,3,1),(150,3,7),(175,9,1),(164,13,8),(216,41,35),(73,0,3),(89,3,8),(76,55,28),(224,201,168),(199,48,99),(173,13,72),(165,133,111),(246,245,30),(228,100,44),(245,83,2),(231,113,213),(247,0,76),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(120,10,2),(206,8,11),(240,18,19),(135,7,1),(194,2,8),(154,28,22),(219,13,7),(30,1,7),(77,7,1),(76,45,71),(224,307,268),(199,55,121),(173,75,3),(165,169,190),(246,208,315),(228,36,134),(245,77,103),(231,142,241),(247,0,77),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(110,7,1),(212,20,23),(234,27,29),(124,15,8),(170,16,9),(158,36,30),(220,45,40),(40,8,2),(86,11,1),(75,33,70),(224,59,25),(190,138,59),(168,127,63),(165,9,35),(246,84,183),(230,138,105),(243,32,62),(231,39,152),(247,0,78),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(110,10,1),(212,10,12),(234,23,24),(143,9,4),(202,12,4),(158,43,39),(220,19,14),(53,2,4),(102,4,0),(76,109,8),(224,94,55),(199,84,14),(173,12,80),(165,218,248),(246,125,232),(228,102,63),(245,104,27),(231,12,133),(247,0,79),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(118,3,6),(211,19,10),(239,22,0),(145,8,12),(198,10,7),(162,0,8),(218,10,18),(17,3,0),(103,14,4),(75,171,22),(224,15,70),(190,95,56),(168,84,55),(165,30,153),(246,61,285),(230,136,87),(243,60,49),(231,92,230),(247,0,100),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(113,0,6),(208,19,13),(238,24,30),(126,3,11),(196,4,0),(155,35,44),(222,13,20),(74,0,5),(91,8,0),(75,29,140),(224,184,239),(190,121,103),(168,14,128),(165,289,142),(246,73,300),(230,47,16),(243,89,78),(231,97,234),(247,0,101),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(120,6,3),(206,0,17),(240,21,4),(153,0,3),(177,2,0),(154,27,36),(219,10,18),(32,1,4),(81,2,4),(75,84,14),(224,247,301),(191,20,15),(169,13,8),(165,82,254),(246,296,218),(229,23,14),(244,3,1),(231,95,232),(247,0,102),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(113,1,4),(208,17,12),(238,13,22),(151,6,13),(176,8,6),(155,32,41),(222,44,6),(29,3,10),(93,15,4),(76,121,74),(224,178,235),(199,11,130),(173,87,68),(165,41,208),(246,221,150),(228,91,59),(245,71,63),(231,189,94),(247,0,103),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(116,7,2),(213,1,13),(242,12,17),(128,7,3),(185,4,2),(159,17,25),(225,18,25),(72,0,4),(85,5,7),(76,85,33),(224,194,252),(199,128,112),(173,48,29),(165,240,91),(246,144,78),(228,46,15),(245,97,89),(231,127,14),(247,0,104),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(119,2,9),(214,2,17),(235,15,0),(133,0,6),(192,2,12),(163,26,34),(227,37,0),(64,1,0),(107,6,1),(76,24,122),(224,33,99),(199,105,85),(173,5,124),(165,250,104),(246,136,72),(228,121,93),(245,94,87),(231,26,174),(247,0,105),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(110,9,1),(212,15,16),(234,5,16),(124,14,11),(170,1,0),(158,3,12),(220,16,24),(40,7,6),(86,10,6),(75,142,159),(224,101,153),(190,41,36),(168,80,72),(165,188,97),(246,127,75),(230,141,127),(243,105,103),(231,155,51),(247,0,106),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(112,4,8),(215,15,19),(232,26,17),(150,4,5),(175,11,12),(164,19,29),(216,22,30),(21,1,9),(89,7,9),(76,52,134),(224,267,23),(199,81,83),(173,46,52),(165,85,40),(246,223,169),(228,49,54),(245,32,33),(231,181,83),(247,0,107),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(114,5,3),(205,18,2),(236,26,9),(142,9,12),(172,3,4),(156,27,38),(217,37,0),(61,5,2),(96,5,8),(75,24,139),(224,278,35),(190,90,94),(168,78,86),(165,273,233),(246,10,273),(230,1,11),(243,12,15),(231,58,207),(247,0,108),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(111,9,5),(207,26,5),(237,5,24),(147,3,5),(166,14,17),(160,26,36),(221,37,48),(35,0,3),(78,7,10),(76,65,12),(224,12,87),(199,18,24),(173,64,71),(165,52,3),(246,301,247),(228,57,68),(245,4,6),(231,206,118),(247,0,109),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(112,0,1),(215,14,3),(232,19,5),(152,2,6),(204,7,8),(164,16,27),(216,40,5),(71,1,0),(105,2,6),(75,67,64),(224,144,206),(190,117,137),(168,9,25),(165,220,216),(246,28,290),(230,49,72),(243,33,43),(231,65,214),(247,0,110),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(111,0,5),(207,7,24),(237,23,3),(137,5,15),(193,4,9),(160,12,22),(221,19,30),(45,9,3),(100,10,5),(75,103,111),(224,162,227),(190,133,6),(168,77,102),(165,37,44),(246,213,162),(230,3,27),(243,29,36),(231,212,128),(247,0,111),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(118,4,6),(211,15,5),(239,11,24),(145,15,5),(198,4,6),(162,37,1),(218,17,27),(49,3,1),(103,10,2),(75,143,161),(224,287,46),(190,124,3),(168,74,100),(165,160,172),(246,287,234),(230,118,7),(243,4,9),(231,196,102),(247,0,112),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_4 : List ℕ := [1768389, 1777125, 1778303, 1921425, 1931183, 1938743, 1948515, 1949775, 1949985, 1956675, 1957853, 1958483, 1966839, 1967303, 1975575, 1976753, 1976865, 1978433, 2119133, 2120085, 2128065, 2129325, 2137403, 2137515, 2138033, 2138775, 2138985, 2145675, 2146389, 2146643]
private def rows_ok_4 : PLift (checkRows orbitTable list_4 [
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(112,3,1),(215,7,20),(232,20,9),(140,3,2),(171,8,2),(164,34,0),(216,12,25),(68,3,1),(101,1,4),(75,8,106),(224,90,159),(191,35,1),(169,12,21),(165,89,138),(246,141,106),(229,24,36),(244,28,33),(231,217,131),(247,0,113),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(114,4,6),(205,4,3),(236,28,18),(142,11,8),(172,17,5),(156,22,34),(217,41,6),(20,1,0),(96,3,0),(75,28,11),(224,207,290),(190,69,108),(168,7,49),(165,70,159),(246,113,81),(230,53,112),(243,76,93),(231,137,35),(247,0,114),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(111,1,5),(207,21,20),(237,2,27),(147,6,4),(166,4,9),(160,9,21),(221,0,13),(35,7,2),(78,12,11),(76,83,80),(224,219,303),(199,75,119),(173,45,84),(165,7,109),(246,189,155),(228,52,117),(245,85,101),(231,156,60),(247,0,115),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(115,8,4),(209,13,1),(241,21,16),(148,4,1),(200,0,10),(157,18,43),(223,0,22),(66,1,0),(84,10,6),(75,93,108),(224,111,255),(190,71,14),(168,110,57),(165,79,285),(246,266,39),(230,43,99),(243,100,74),(231,186,135),(247,0,133),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(117,7,6),(210,7,2),(233,8,6),(131,8,9),(187,1,11),(161,4,28),(226,43,22),(33,2,4),(95,2,5),(76,76,11),(224,6,169),(199,64,23),(173,127,88),(165,46,308),(246,196,293),(228,1,84),(245,74,60),(231,70,9),(247,0,134),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(113,5,4),(208,5,4),(238,16,15),(151,11,16),(176,16,9),(155,32,10),(222,25,6),(29,0,9),(93,14,1),(76,90,82),(224,34,203),(199,19,126),(173,74,43),(165,238,230),(246,166,269),(228,120,69),(245,71,57),(231,148,94),(247,0,135),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(110,0,1),(212,3,9),(234,9,12),(124,5,13),(170,8,4),(158,3,31),(220,44,24),(40,4,5),(86,9,2),(75,95,166),(224,251,129),(190,48,31),(168,68,50),(165,78,112),(246,82,184),(230,25,134),(243,105,98),(231,109,51),(247,0,136),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(120,9,2),(206,9,13),(240,16,17),(121,3,6),(182,5,3),(154,1,26),(219,28,8),(22,2,1),(82,1,4),(75,131,31),(224,51,225),(190,60,46),(168,107,87),(165,314,53),(246,222,22),(230,46,17),(243,45,35),(231,163,110),(247,0,137),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(113,7,4),(208,23,2),(238,3,8),(126,13,8),(196,6,2),(155,29,8),(222,0,26),(28,3,1),(91,7,1),(75,136,39),(224,71,245),(190,42,26),(168,66,47),(165,194,251),(246,145,260),(230,2,116),(243,72,64),(231,84,31),(247,0,138),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(118,5,8),(211,18,4),(239,1,6),(145,0,10),(198,11,9),(162,43,23),(218,43,22),(37,0,1),(103,9,5),(75,135,100),(224,119,292),(190,83,74),(168,137,123),(165,16,100),(246,93,202),(230,76,61),(243,19,13),(231,120,57),(247,0,139),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(112,5,8),(215,5,16),(232,7,13),(150,12,9),(175,16,14),(164,19,1),(216,3,30),(21,10,8),(89,6,2),(76,21,1),(224,137,308),(199,86,78),(173,35,25),(165,277,60),(246,167,288),(228,78,64),(245,32,29),(231,141,83),(247,0,140),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(111,12,5),(207,14,27),(237,13,20),(147,10,8),(166,2,1),(160,26,4),(221,16,48),(35,8,1),(78,6,5),(76,37,19),(224,175,50),(199,26,17),(173,53,44),(165,246,19),(246,244,57),(228,89,75),(245,4,105),(231,167,118),(247,0,141),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(118,7,8),(211,9,2),(239,3,10),(136,0,1),(195,0,1),(162,12,42),(218,13,44),(67,1,0),(94,0,1),(75,76,138),(224,53,238),(191,22,23),(169,9,10),(165,203,24),(246,199,9),(229,30,32),(244,23,24),(231,15,210),(247,0,142),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(110,3,1),(212,14,4),(234,25,1),(143,5,7),(202,1,2),(158,0,29),(220,27,9),(63,1,0),(102,6,9),(76,78,120),(224,1,190),(199,131,133),(173,34,38),(165,45,179),(246,58,177),(228,80,87),(245,49,51),(231,41,235),(247,0,143),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(110,11,4),(212,13,11),(234,13,21),(124,6,10),(170,2,5),(158,46,27),(220,0,29),(57,0,1),(86,3,13),(75,97,49),(224,179,68),(190,34,45),(168,135,10),(165,175,50),(246,165,299),(230,78,100),(243,55,61),(231,177,134),(247,0,144),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(114,9,3),(205,17,15),(236,16,23),(122,1,6),(179,1,3),(156,24,7),(217,3,30),(25,1,0),(109,3,8),(76,129,104),(224,191,83),(199,42,56),(173,33,47),(165,121,311),(246,250,76),(228,82,104),(245,68,73),(231,200,153),(247,0,145),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(115,9,4),(209,0,21),(241,15,23),(148,7,12),(200,9,12),(157,34,15),(223,26,9),(66,2,3),(84,1,7),(75,133,94),(224,199,96),(190,43,54),(168,67,82),(165,313,185),(246,40,174),(230,32,55),(243,50,57),(231,73,28),(247,0,146),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(118,1,6),(211,16,14),(239,18,28),(132,4,10),(188,14,0),(162,40,22),(218,24,6),(47,2,3),(99,6,9),(76,75,57),(224,28,218),(199,8,31),(173,126,6),(165,129,13),(246,238,69),(228,7,35),(245,65,72),(231,107,56),(247,0,147),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(116,7,2),(213,9,13),(242,0,11),(128,4,6),(185,6,11),(159,32,27),(225,16,10),(72,5,3),(85,0,2),(76,2,116),(224,7,279),(199,87,4),(173,42,98),(165,34,17),(246,135,92),(228,109,122),(245,15,84),(231,78,63),(247,0,164),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(115,1,4),(209,5,15),(241,17,30),(148,8,13),(200,14,3),(157,23,17),(223,23,17),(36,0,1),(84,8,12),(75,163,147),(224,100,54),(190,8,73),(168,59,112),(165,75,64),(246,239,185),(230,22,44),(243,107,70),(231,164,147),(247,0,165),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(116,0,2),(213,12,8),(242,9,19),(127,6,2),(186,1,7),(159,20,15),(225,0,38),(69,1,3),(98,4,8),(75,12,68),(224,157,134),(190,57,131),(168,62,124),(165,23,62),(246,59,316),(230,48,84),(243,42,17),(231,86,72),(247,0,166),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(115,0,4),(209,2,17),(241,25,9),(148,9,3),(200,4,13),(157,18,13),(223,29,22),(66,4,7),(84,9,0),(75,52,113),(224,256,228),(190,80,5),(168,98,26),(165,268,299),(246,200,157),(230,69,109),(243,100,69),(231,144,135),(247,0,167),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(113,10,4),(208,26,20),(238,11,34),(151,0,12),(176,10,3),(155,37,33),(222,5,1),(38,0,3),(93,8,3),(76,99,63),(224,21,313),(199,101,46),(173,20,102),(165,236,307),(246,139,107),(228,101,9),(245,76,55),(231,125,111),(247,0,168),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(118,0,6),(211,0,20),(239,4,19),(145,6,2),(198,1,13),(162,0,44),(218,21,18),(17,5,7),(103,11,7),(75,87,42),(224,32,10),(190,105,47),(168,60,139),(165,103,183),(246,251,207),(230,52,107),(243,60,39),(231,237,230),(247,0,169),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(112,4,8),(215,0,19),(232,15,1),(150,0,13),(175,15,7),(164,35,31),(216,20,16),(21,0,7),(89,0,12),(76,111,84),(224,85,52),(199,43,124),(173,40,118),(165,193,275),(246,217,181),(228,115,20),(245,52,31),(231,146,139),(247,0,170),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(117,5,6),(210,8,5),(233,15,5),(139,9,3),(167,7,1),(161,40,37),(226,7,3),(15,8,3),(80,7,1),(75,125,88),(224,147,126),(190,119,61),(168,97,37),(165,32,116),(246,94,54),(230,70,124),(243,5,97),(231,47,37),(247,0,171),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(119,5,9),(214,14,11),(235,18,8),(149,0,9),(189,3,9),(163,24,21),(227,22,18),(52,0,1),(90,3,0),(75,130,98),(224,160,141),(190,100,44),(168,58,138),(165,235,317),(246,0,283),(230,23,83),(243,30,10),(231,221,209),(247,0,172),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(113,8,6),(208,25,28),(238,31,21),(126,1,0),(196,12,8),(155,35,31),(222,23,20),(74,1,4),(91,5,4),(75,129,155),(224,196,177),(190,140,92),(168,122,73),(165,56,168),(246,261,226),(230,102,28),(243,89,67),(231,246,234),(247,0,173),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(120,1,3),(206,2,5),(240,5,20),(153,6,5),(177,7,3),(154,27,24),(219,21,18),(32,5,3),(81,1,0),(75,179,36),(224,259,240),(191,25,11),(169,3,33),(165,155,278),(246,178,146),(229,38,18),(244,3,34),(231,242,232),(247,0,174),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(113,9,4),(208,22,27),(238,25,10),(151,2,3),(176,1,13),(155,32,28),(222,9,6),(29,5,7),(93,12,13),(76,59,89),(224,192,174),(199,27,122),(173,62,14),(165,113,244),(246,111,83),(228,0,77),(245,71,54),(231,101,94),(247,0,175),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_5 : List ℕ := [2148225, 2156093, 2157885, 2165543, 2165753, 2167335, 2167433, 2176575, 2176785]
private def rows_ok_5 : PLift (checkRows orbitTable list_5 [
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(119,4,9),(214,12,15),(235,1,20),(149,1,2),(189,7,4),(163,19,15),(227,28,24),(19,0,3),(90,5,6),(75,9,65),(224,19,317),(190,29,120),(168,96,51),(165,110,252),(246,284,256),(230,71,5),(243,25,7),(231,204,197),(247,0,176),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(116,0,2),(213,3,8),(242,4,20),(128,5,1),(185,3,0),(159,12,10),(225,31,29),(59,0,1),(85,4,6),(76,112,66),(224,82,64),(199,69,38),(173,61,28),(165,191,61),(246,302,280),(228,3,97),(245,90,75),(231,0,244),(247,0,177),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(113,10,4),(208,8,20),(238,12,0),(126,7,10),(196,10,7),(155,29,25),(222,29,26),(28,2,0),(91,6,11),(75,89,48),(224,229,211),(190,50,17),(168,56,21),(165,81,263),(246,95,71),(230,29,122),(243,72,59),(231,36,31),(247,0,178),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(118,0,6),(211,6,20),(239,25,20),(132,6,11),(188,6,3),(162,40,38),(218,8,6),(47,5,0),(99,8,5),(76,30,49),(224,261,254),(199,118,90),(173,59,39),(165,274,182),(246,186,172),(228,4,116),(245,5,100),(231,166,161),(247,0,179),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(112,6,8),(215,18,10),(232,12,8),(150,2,11),(175,3,0),(164,19,17),(216,32,30),(21,3,6),(89,5,13),(76,124,10),(224,285,274),(199,94,70),(173,19,133),(165,156,73),(246,112,97),(228,105,72),(245,32,23),(231,89,83),(247,0,180),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(116,1,2),(213,11,6),(242,18,16),(127,0,5),(186,9,6),(159,9,7),(225,7,5),(43,4,1),(98,2,7),(75,162,20),(224,121,114),(190,98,77),(168,54,33),(165,154,80),(246,286,272),(230,31,140),(243,95,86),(231,193,188),(247,0,181),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(113,1,4),(208,24,12),(238,19,14),(151,9,17),(176,14,12),(155,32,30),(222,7,6),(29,8,2),(93,5,0),(76,69,103),(224,131,120),(199,66,50),(173,112,93),(165,163,87),(246,105,96),(228,32,2),(245,30,22),(231,236,233),(247,0,182),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(116,0,2),(213,10,8),(242,5,2),(127,1,9),(186,3,0),(159,4,3),(225,12,11),(69,0,2),(98,3,0),(75,50,170),(224,284,277),(190,22,13),(168,93,83),(165,42,5),(246,249,241),(230,74,63),(243,88,82),(231,178,175),(247,0,183),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(118,1,6),(211,21,14),(239,17,16),(145,11,9),(198,14,12),(162,37,36),(218,28,27),(49,4,0),(103,8,6),(75,57,176),(224,302,298),(190,0,132),(168,53,44),(165,241,204),(246,168,161),(230,34,20),(243,4,1),(231,104,102),(247,0,184),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 :=
  forall_append (checkRows_sound orbitTable_ok rows_ok_0.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_1.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_2.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_3.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_4.down) (checkRows_sound orbitTable_ok rows_ok_5.down)))))

end A249609CertH3

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 :=
  A249609CertH3.all_rows
