import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/-!
# Shared-orbit binary long-division parity certificate for `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2`

Verifies all 186 column-23 residue rows in `H2` via folded `2^22`-bit
block binary long division along shared `<2>`-orbits modulo divisors of `49308808782358125`.
-/

namespace A249609CertH2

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
private def orb13 : Orbit := (550905634125, 450030805297, [
  (1088341,522867566444,0), (1219680,509493635647,1), (3610861,167839491119,1), (4365900,450030805297,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (550905634125, 277278657494, [
  (29279,140995060972,1), (1455300,93643446119,1), (1775639,251176187797,1), (2191439,146241781297,1), (2607239,41307374797,0), (2619540,56916403844,0),
  (2910600,460913868869,1), (3771479,298396670722,1), (4365900,277278657494,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (550905634125, 469767930239, [
  (947819,387338065957,0), (1363619,282403659457,1), (2910600,102497507489,0), (4365900,469767930239,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (550905634125, 359215823189, [
  (1455300,175580611814,0), (1666019,542034515557,0), (2081819,437100109057,0), (4365900,359215823189,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (550905634125, 62898577507, [
  (16081,76899871964,1), (623700,456402601882,0), (1039500,351468195382,1), (2926681,260535083339,0), (4365900,62898577507,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (550905634125, 374104496219, [
  (686999,418635739672,1), (1310699,261234129922,0), (1746360,43561115744,1), (2682839,465856222597,0), (2910600,6834073469,1), (3098639,360921816097,0),
  (4365900,374104496219,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (550905634125, 410782074464, [
  (1455300,227146863089,0), (1572779,28466543332,0), (1836119,145643297257,0), (2251919,40708890757,0), (3686760,386297379614,1), (4365900,410782074464,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (550905634125, 162903588382, [
  (113281,240396156839,1), (1568581,56760945464,0), (3950100,267837994882,0), (4365900,162903588382,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (550905634125, 425871006172, [
  (624661,117757160744,0), (831600,216002193172,1), (1012741,105514813319,0), (1427580,432866633272,1), (2079961,485027583494,0), (3535261,301392372119,0),
  (4158000,478338209422,1), (4365900,425871006172,1)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (550905634125, 486462040364, [
  (1061219,43708991707,0), (1324559,160885745632,0), (1684919,437213016082,1), (2134440,327311523839,0), (4365900,486462040364,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (550905634125, 425992263689, [
  (40619,75428953057,0), (248519,22961749807,1), (1455300,242357052314,0), (2910600,58721840939,0), (4198619,127896156307,0), (4365900,425992263689,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (550905634125, 97578809632, [
  (2494681,440725478339,1), (4365900,97578809632,1)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (550905634125, 192879295297, [
  (95461,134451270869,1), (207900,140412092047,1), (388080,462210938647,1), (483541,122208923444,1), (1011780,304809328897,1), (1550761,501721693619,1),
  (4365900,192879295297,1)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (550905634125, 289686700222, [
  (38761,157081064594,0), (329821,10172895494,1), (415800,184752293722,1), (2785860,137531810797,1), (2949361,340716275969,0), (4365900,289686700222,0)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (550905634125, 358887240704, [
  (1179479,155383058827,1), (1455300,175252029329,0), (1595279,50448652327,1), (2011079,496419879952,0), (2910600,542522452079,0), (4365900,358887240704,1)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (550905634125, 436892728807, [
  (753181,125498281439,0), (4365900,436892728807,0)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (550905634125, 290633945594, [
  (244739,237012116722,1), (291060,143725776494,1), (452639,184544913472,1), (1455300,106998734219,1), (2406899,242258837047,1), (4365900,290633945594,1)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (550905634125, 43763634757, [
  (340081,390643147964,0), (623700,437267659132,1), (4365900,43763634757,0)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (550905634125, 451639363244, [
  (1455300,268004151869,1), (1615619,131232059647,0), (1643339,307871643922,1), (1843380,255761804444,0), (2059139,202937237422,0), (2655119,419801677522,0),
  (3298680,72126593069,0), (4365900,451639363244,0)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (550905634125, 23203078972, [
  (1538460,185851409047,0), (1853161,73610513969,1), (2144221,477607978994,0), (4365900,23203078972,1)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (550905634125, 8310928079, [
  (3787679,100323602452,1), (4365900,8310928079,0)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (550905634125, 316293586297, [
  (623700,158891976547,0), (1297501,173775174719,0), (1580040,468448475722,0), (1995840,363514069222,1), (2752801,541045597469,1), (3043861,394137428369,0),
  (4365900,316293586297,0)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (550905634125, 550744486057, [
  (53881,442686373814,0), (623700,393342876307,0), (831600,340875673057,0), (2964481,75415951064,1), (4365900,550744486057,1)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (550905634125, 540890139089, [
  (56819,437889799882,0), (4365900,540890139089,1)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (550905634125, 38738372819, [
  (1236359,184169324797,1), (1832339,401033764897,0), (2456039,243632155147,1), (2522520,234615931619,0), (4365900,38738372819,0)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (550905634125, 92110061189, [
  (2138519,432952504057,0), (2554319,328018097557,0), (2762219,275550894307,0), (2910600,275745272564,0), (4365900,92110061189,1)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (550905634125, 307172597339, [
  (1379819,442244785132,1), (2211419,232375972132,0), (2910600,490807808714,1), (4365900,307172597339,1)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (550905634125, 539561676569, [
  (868439,295891978147,1), (4365900,539561676569,0)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (550905634125, 75087368579, [
  (706979,24940881577,0), (1455300,442357791329,0), (1746479,313510499452,0), (4365900,75087368579,1)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (550905634125, 69109287239, [
  (1608059,515402283007,1), (1968419,240823919332,1), (2134440,460864404839,1), (2231759,358000673257,0), (4365900,69109287239,1)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (550905634125, 457419588464, [
  (1984619,472522301632,0), (2400419,367587895132,0), (2608319,315120691882,0), (2910600,90149165714,0), (4365900,457419588464,1)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (550905634125, 506173456319, [
  (1455300,322538244944,0), (2522520,151145380994,1), (2910600,138903033569,1), (3344339,396886159897,0), (3372059,22620110047,1), (3552239,344418956647,0),
  (3760139,291951753397,1), (3787859,468591337672,1), (3977820,518415803744,1), (4365900,506173456319,1)
])

set_option maxRecDepth 4096 in
private def orb45 : Orbit := (550905634125, 141863809079, [
  (1455300,509134231829,1), (3031679,166270521952,0), (3447479,61336115452,0), (4365900,141863809079,0)
])

set_option maxRecDepth 4096 in
private def orb46 : Orbit := (550905634125, 42027730814, [
  (1174619,64334109682,1), (4365900,42027730814,1)
])

set_option maxRecDepth 4096 in
private def orb47 : Orbit := (550905634125, 435297546757, [
  (453481,373949037839,1), (4365900,435297546757,0)
])

set_option maxRecDepth 4096 in
private def orb48 : Orbit := (550905634125, 153062287297, [
  (180180,474861133897,0), (1588561,67674830369,1), (1976641,55432482944,1), (3043861,434945253119,0), (3534300,362931100297,1), (4365900,153062287297,0)
])

set_option maxRecDepth 4096 in
private def orb49 : Orbit := (550905634125, 273285841132, [
  (357541,269438608739,0), (1036681,293923303589,1), (1812841,85803397364,1), (3270960,365977900207,0), (3686760,261043493707,0), (4365900,273285841132,1)
])

set_option maxRecDepth 4096 in
private def orb50 : Orbit := (550905634125, 375909933314, [
  (1455300,192274721939,0), (2403119,64956250432,0), (2818919,510927478057,0), (3026819,458460274807,1), (4365900,375909933314,1)
])

set_option maxRecDepth 4096 in
private def orb51 : Orbit := (550905634125, 344055097994, [
  (358139,163246961797,1), (1106579,525270664222,1), (1164240,307328055719,1), (1522379,420336257722,1), (2353979,210467444722,0), (2619540,123692844344,1),
  (2910600,527690309369,1), (3892439,373115774797,1), (4100339,320648571547,1), (4365900,344055097994,1)
])

set_option maxRecDepth 4096 in
private def orb52 : Orbit := (550905634125, 91781478704, [
  (1236179,294949967077,0), (1444079,242482763827,0), (1455300,459051901454,1), (1859879,137548357327,0), (2067779,85081154077,0), (2483579,531052381702,1),
  (4365900,91781478704,0)
])

set_option maxRecDepth 4096 in
private def orb53 : Orbit := (550905634125, 509462814314, [
  (2478719,16844032432,0), (4365900,509462814314,0)
])

set_option maxRecDepth 4096 in
private def orb54 : Orbit := (550905634125, 28881106327, [
  (415800,474852333952,1), (2184721,108475588829,1), (3640021,475746011579,0), (4365900,28881106327,1)
])

set_option maxRecDepth 4096 in
private def orb55 : Orbit := (550905634125, 4306744207, [
  (207900,502745175082,1), (263340,121483498132,0), (583081,152579837864,0), (679140,16549091632,1), (831600,345343565332,1), (1262221,177064532714,1),
  (2038381,519850260614,1), (2717521,544334955464,1), (4365900,4306744207,0)
])

set_option maxRecDepth 4096 in
private def orb56 : Orbit := (550905634125, 47121548932, [
  (2737681,476074594064,0), (3742200,204523158682,0), (4365900,47121548932,1)
])

set_option maxRecDepth 4096 in
private def orb57 : Orbit := (550905634125, 327181049422, [
  (623700,169779439672,0), (2646961,544384419494,1), (4365900,327181049422,0)
])

set_option maxRecDepth 4096 in
private def orb58 : Orbit := (550905634125, 273078460882, [
  (281941,402991489739,1), (1737241,219356278364,1), (2416381,243840973214,0), (3478860,313303316707,0), (3534300,482947273882,0), (3742200,430480070632,0),
  (3871681,60205761839,1), (3894660,208368910207,0), (4102560,155901706957,1), (4158000,325545664132,1), (4365900,273078460882,1)
])

set_option maxRecDepth 4096 in
private def orb59 : Orbit := (550905634125, 272232810307, [
  (394081,25333620689,1), (623700,114831200557,0), (831600,62363997307,1), (3304681,208968832064,1), (4365900,272232810307,1)
])

set_option maxRecDepth 4096 in
private def orb60 : Orbit := (550905634125, 483769684702, [
  (653821,425663681204,0), (2109121,242028469829,1), (4158000,536236887952,0), (4365900,483769684702,1)
])

set_option maxRecDepth 4096 in
private def orb61 : Orbit := (550905634125, 323866707464, [
  (1455300,140231496089,0), (1701119,501244466257,1), (1909019,448777263007,0), (2116919,396310059757,0), (2910600,507501918839,1), (4365900,323866707464,1)
])

set_option maxRecDepth 4096 in
private def orb62 : Orbit := (550905634125, 5350152569, [
  (358139,85712094772,0), (4365900,5350152569,1)
])

set_option maxRecDepth 4096 in
private def orb63 : Orbit := (550905634125, 23528183594, [
  (301439,520293538222,1), (2879399,420605852047,0), (3201660,60255225869,0), (4365900,23528183594,1)
])

set_option maxRecDepth 4096 in
private def orb64 : Orbit := (550905634125, 352909159364, [
  (1401419,322220667457,1), (1664759,439397421382,0), (2025119,164819057707,1), (2134440,193758642839,0), (4365900,352909159364,1)
])

set_option maxRecDepth 4096 in
private def orb65 : Orbit := (550905634125, 524196028964, [
  (567119,49259211382,0), (4365900,524196028964,1)
])

set_option maxRecDepth 4096 in
private def orb66 : Orbit := (550905634125, 22044262694, [
  (707159,321351360172,1), (887339,92244572647,1), (1067220,401557032869,1), (1330859,163949750422,0), (1511039,485748597022,0), (1538759,111482547172,0),
  (1718939,433281393772,1), (2910600,205679474069,1), (3977820,34286610119,1), (4365900,22044262694,0)
])

set_option maxRecDepth 4096 in
private def orb67 : Orbit := (550905634125, 90304624094, [
  (291060,494302089119,1), (422399,403393291297,0), (838199,298458884797,1), (1046099,245991681547,1), (2626139,398146570972,1), (3201660,127031666369,0),
  (4365900,90304624094,0)
])

set_option maxRecDepth 4096 in
private def orb68 : Orbit := (550905634125, 81555689827, [
  (3923521,342193130579,1), (4365900,81555689827,0)
])

set_option maxRecDepth 4096 in
private def orb69 : Orbit := (550905634125, 210452752964, [
  (211979,151961482207,1), (419879,99494278957,1), (627779,47027075707,1), (776160,2332846739,1), (891119,164203829632,0), (2231460,369603269489,1),
  (3686760,185968058114,0), (4365900,210452752964,0)
])

set_option maxRecDepth 4096 in
private def orb70 : Orbit := (550905634125, 492440121704, [
  (1255079,107270840827,0), (2086679,448307661952,1), (2910600,125169698954,1), (4365900,492440121704,0)
])

set_option maxRecDepth 4096 in
private def orb71 : Orbit := (550905634125, 225334359704, [
  (1103879,323257371202,0), (1455300,41699148329,0), (1727579,165855761452,0), (1935479,113388558202,1), (2143379,60921354952,0), (2351279,8454151702,1),
  (2910600,408969571079,0), (4365900,225334359704,0)
])

set_option maxRecDepth 4096 in
private def orb72 : Orbit := (550905634125, 544117534957, [
  (207900,491650331707,0), (263340,110388654757,1), (623700,386715925207,1), (904381,135885727739,1), (1583521,160370422589,0), (2359681,503156150489,0),
  (3814981,319520939114,0), (4158000,45679104082,0), (4365900,544117534957,1)
])

set_option maxRecDepth 4096 in
private def orb73 : Orbit := (550905634125, 180778120057, [
  (526381,158886501689,1), (1039500,469347737932,1), (3436981,342521713064,0), (4365900,180778120057,1)
])

set_option maxRecDepth 4096 in
private def orb74 : Orbit := (550905634125, 88820703194, [
  (1455300,456091125944,1), (3031859,414776162797,1), (3419939,133202172022,1), (3627839,80734968772,0), (3977820,101063050619,0), (4251539,474238993147,1),
  (4365900,88820703194,0)
])

set_option maxRecDepth 4096 in
private def orb75 : Orbit := (550905634125, 379233492172, [
  (415800,274299085672,1), (957301,40222293719,0), (1248361,444219758744,1), (1372140,32949950722,0), (2203740,373986771847,0), (2412601,407492716469,1),
  (2703661,260584547369,1), (4365900,379233492172,1)
])

set_option maxRecDepth 4096 in
private def orb76 : Orbit := (550905634125, 311387847382, [
  (396781,106843275839,0), (623700,153986237632,1), (831600,101519034382,0), (1852081,474113698589,0), (3307381,290478487214,1), (4158000,363855050632,0),
  (4365900,311387847382,0)
])

set_option maxRecDepth 4096 in
private def orb77 : Orbit := (8263584511875, 5499491180872, [
  (264600,2917710758497,0), (409860,2326724447197,1), (567000,3200681109622,0), (738839,5618571758336,1), (1022339,3427080966461,1), (1042319,4030213835261,0),
  (1115100,547354500997,0), (1325819,7946589856511,1), (1827360,6999001479697,1), (2034900,5464996932622,1), (2188919,4604104113761,0), (2472419,1694040755636,1),
  (2532600,7016062949122,0), (2601900,4244045710747,0), (2755919,1298981379386,0), (2790000,4983583432747,0), (2835000,831880203997,1), (2875619,2721022317011,1),
  (3383100,2130702709747,1), (3528360,1539716398447,1), (3857339,5225067733961,0), (4140839,3033576942086,1), (4207500,2470134802747,0), (4424339,4794235264586,1),
  (4800600,1413685495372,1), (4869900,6905252768872,0), (4945860,6211993430947,1), (5341619,1588627399511,1), (5710619,4519009084511,1), (5720400,3457037661997,0),
  (6218100,4648817395372,0), (6975839,4831563709586,1), (7213860,6717482790322,1), (7279319,3243205786511,0), (8631360,2048316461572,0), (9112619,1934014268261,0),
  (9481860,4348681884697,0), (9810839,5192405344586,0), (10094339,4438059685211,0), (10377839,2246568893336,1), (10397819,2849701762136,0), (11011500,6860893145872,0),
  (11260919,1662933718136,1), (11380619,2007115806386,0), (11827919,513528682511,1), (11862119,3280850239511,1), (11947619,3732001035761,1), (12316860,5070365154697,0),
  (12645839,2319670431461,0), (12949319,7198465604636,1), (13022100,6524571756622,1), (13091400,3752554518247,1), (13496339,1853064868961,1), (13516319,2456197737761,0),
  (13941900,5334347375122,1), (14095919,3460920485636,1), (14413619,5114610100136,0), (14584860,905132833447,0), (14742000,2497662062122,0), (15359400,665181046372,0),
  (15435360,4283357105947,0), (16047839,4405397295836,1), (16067819,6804961580261,0), (16351319,3535611939011,1), (16707600,4875898769122,1), (16965000,2843419252747,1),
  (17010000,6236727969622,1), (17214419,3067416461261,1), (17334119,5926602531386,1), (17558100,4301973927247,0), (17617619,1220107757636,1), (17781419,2636583991886,0),
  (17815619,14611302011,0), (18270360,6801471791572,1), (18975600,6459246977872,1), (19044900,3687229739497,1), (19120860,5868260666572,1), (19278000,6742217328997,0),
  (19449839,3257547612086,0), (19800000,6798679070872,1), (20049419,3428258096261,0), (20083619,1884144255761,0), (20332919,2673912436886,0), (20367119,411226030136,1),
  (20393100,5742229763497,1), (20462400,2970212525122,1), (20616419,482421645011,0), (21243600,2294014656622,1), (21717839,5845653132086,0), (22021319,7131585474011,1),
  (22284839,3618389247086,0), (22304819,6017953531511,1), (22588319,2748603890261,1), (22730400,5272133300122,0), (23167919,3034754071886,0), (24929100,8190353614747,1),
  (25119839,745654333961,0), (25231500,2724743435872,0), (26037119,4366485848261,1), (26415900,2186315180122,1), (26604000,2925852902122,0), (26973119,39595684511,0),
  (27499500,4308091644622,1), (27909360,1135324910947,0), (29155619,3972981823886,0), (29404919,2247746023136,1), (29722619,7494298468886,0), (30289500,7385046727747,0),
  (30334500,6826206330247,1), (30809819,992611623386,1), (30882600,7765742552872,0), (31093319,6346132777136,0), (31185000,5892995205247,1), (31376819,5951073400886,0),
  (31594860,2720228471572,0), (31956419,4081505883761,1), (32239919,7638595621886,1), (32359619,1515624613886,0), (32369400,6432425798872,0), (32643119,42706388261,1),
  (33453000,6039198281497,1), (33975000,5377087457122,1), (34637400,8015774007622,1), (35074919,3688001859386,0), (35194619,4391470230761,1), (35721000,1514679677122,1),
  (35985600,1807189519747,1), (37310339,3878133010211,0), (37660500,3009841903372,0), (37909919,7641706325636,1), (38227619,3906101693261,0), (38313119,3997966206386,1),
  (38398860,7110986814697,1), (38511000,2076630778372,0), (38511119,2792469750761,1), (39173400,6511748744497,0), (39816360,2441820485947,0), (40448819,5165620704011,1),
  (40590900,1483296132622,0), (40779000,2222833854622,1), (41311919,2900993810636,0), (41346000,5672604313372,1), (41372100,3322102245997,0), (41441400,550085007622,1),
  (41629619,2398965726386,1), (41674500,6479362862122,0), (41939100,1023292174747,1), (42084360,3306596128447,0), (42696839,3917016807086,1), (42716819,8113012507136,0),
  (42858900,5222362040122,1), (42934860,1654812437197,1), (43501860,5463869179072,1), (44464619,3119093644511,1), (44550119,3210958157636,1), (45360000,4471403591497,0),
  (46544400,1058685070747,0), (46732500,1798222792747,0), (47299619,3120648996386,0), (47325600,6131067732247,1), (47394900,3359050493872,0), (47668619,2817454133261,0),
  (47892600,5269402793497,0), (48195000,6630231993997,0), (48812400,1923460713247,0), (48933839,3130008758336,1), (49045500,2104158037747,0), (49217339,8124243628961,0),
  (50100419,7540608453761,1), (50229900,4080733763872,0), (50305860,6261764690947,1), (51011100,4482394744747,1), (51156360,3172835867197,1), (51768839,3850136676461,1),
  (51788819,7686846093386,0), (51835500,4103254271497,0), (52072319,6932500434011,1), (52355819,4741009642136,0), (52497900,8179085954497,0), (52573860,6407967767197,0),
  (52935419,2152869558761,0), (52969619,3483045983261,0), (53055119,6449200761386,1), (53253000,7338386171497,0), (53622119,3144078027011,1), (54603839,3851692028336,0),
  (54887339,3456632652086,0), (55190819,6538996409636,1), (55521000,2813867567122,0), (55770419,2872997476886,1), (56088119,3089541958886,1), (56114100,320273127247,0),
  (56337419,6753600405011,1), (56371500,6551378122747,0), (56371619,4850200281386,1), (58025819,6899838044636,1), (58639500,2026859518372,1), (58684500,4701595668997,1),
  (58888919,2479493452511,0), (59490119,4456696257011,0), (60102000,3984578454622,1), (60273839,4214089015211,1), (60577319,470013393386,1), (60907500,2532348877747,0),
  (62067600,8159246577247,1), (62136900,5387229338872,1), (62212860,741820886572,0), (62325119,2302533910136,0), (62410619,5268688688261,0), (62608619,4063192232636,1),
  (62694119,2358625330136,0), (63630360,24803672197,1), (63675839,5581243313336,0), (63695819,76509369011,0), (63742500,7565467545247,1), (64335600,760437707872,1),
  (64404900,6252004981372,1), (64480860,4840173077197,1), (64842419,2087544780011,1), (65488500,5499491180872,1)
])

set_option maxRecDepth 4096 in
private def orb78 : Orbit := (8263584511875, 5551276333522, [
  (55739,1242433393661,0), (850500,3899492642272,1), (981839,7592727719036,0), (1265339,2886232945286,0), (1934100,7218890050522,0), (2235539,5518337641661,1),
  (2607239,4154052103661,1), (2859239,5439636836786,0), (2890739,1243988745536,1), (3174239,848929369286,0), (3238200,5093346178147,0), (3269700,3648251469397,1),
  (3533339,4755765899036,1), (3816839,3282847673411,0), (4100339,7199223694661,1), (4655700,3298470114397,1), (5725739,3760548079286,1), (5977739,5046132812411,1),
  (6470100,1403429389897,1), (6935339,2889343649036,0), (7774200,2511462065647,0), (8372700,6312569231272,0), (8472539,4731329592911,1), (9072000,5417516072272,0),
  (9486839,7238107491536,1), (10609200,4670290468147,0), (11024039,5127944321036,0), (11459700,144216511897,0), (11647739,5049243516161,0), (11931239,702035025536,0),
  (12058200,2508178545022,1), (12888839,3575253825911,1), (13727700,3883282419397,0), (13859039,6207358522286,1), (14175000,3051825870397,1), (14514239,3010868475536,0),
  (14691600,1843593970522,1), (15081239,2580036006161,0), (15145200,2806978921897,0), (16109100,4000867021147,0), (16562700,1371389141272,1), (16694039,819619627286,0),
  (17413200,7983189961897,0), (17601239,5735153693036,1), (17860500,1403152882897,0), (18011700,3161426332522,0), (18275339,7566286737161,1), (18558839,7171227360911,1),
  (18862200,7976795737522,0), (19227600,3213858972397,1), (19812539,426115602911,0), (20096039,5420350473536,1), (20979000,616144834147,0), (21098700,2741654143147,0),
  (22062600,5731973658022,0), (22396500,7084853282272,1), (22647539,1146243521036,1), (23271239,1067542716161,0), (23398200,4676339058772,1), (23586239,2584702061786,1),
  (23965200,2377528987522,0), (24153239,7902450122411,1), (24664500,1482475828522,0), (24784200,4326557703772,1), (25634700,1237628880022,1), (26082000,4717607728522,1),
  (26673239,7823991261161,1), (26988239,1436852378036,1), (27083700,1590520938772,0), (27449100,420447004897,1), (27914339,5990715287786,0), (28469700,1240739583772,0),
  (28601039,754294848536,1), (28866600,7607728019272,0), (29224739,675594043661,0), (29320200,8211826687522,1), (29508239,280534667411,1), (30106739,1043348353661,0),
  (30465839,638749485911,0), (30618000,698578483522,1), (31134600,4520354547397,1), (31468500,7669665587272,1), (32003039,8229315959786,1), (32374739,3631453873661,1),
  (32552100,5959055031772,0), (32886000,6593362089772,1), (33584339,245245461536,0), (33867839,5598766615286,1), (33969600,4164178968022,1), (34838039,8230871311661,0),
  (35178239,2798649353036,0), (35273700,4912925360647,0), (35305200,7419979766272,0), (35721000,7315045359772,0), (35745239,7757111130536,0), (36060239,1010685964286,1),
  (36135839,282573906536,1), (36419339,6354667626536,0), (36571500,4944689102272,1), (38580239,7758666482411,0), (38611739,2844445824911,0), (38959200,2904966090022,0),
  (40376700,391517460022,1), (41107500,2362804989772,1), (41131739,250982981786,1), (42939839,7328317900286,0), (43626539,8199764274161,1), (44093700,1249898878147,0),
  (44250239,8121063469286,1), (44533739,1618137279911,1), (44944200,3550264301272,0), (45876600,2237097994897,1), (46210500,5027122751647,0), (46361700,2114674520647,0),
  (46461539,1734166529786,0), (47085239,1655465724911,1), (47180700,4782275803147,1), (47212200,462890829397,1), (47683739,6011142242411,0), (47779200,4271947571272,1),
  (48629700,1901591313772,1), (49329000,4240114702897,0), (50487239,7334055420536,0), (50897700,3484939522522,0), (51444839,7332983955911,1), (52283700,3135158167522,0),
  (52315200,2767922308147,1), (52680600,7705715187397,0), (53014500,435724016647,0), (53038739,1622803335536,1), (53322239,868457676161,0), (54098100,5192266557397,0),
  (55250039,7092353739161,0), (55515600,1600959078022,0), (56755739,6303548394911,1), (58117500,4177900627897,1), (58634100,813951029272,1), (58652039,914496091661,0),
  (58935539,160150432286,0), (58968000,1088971804147,1), (58992239,6620148909911,0), (59087700,3933053679397,0), (59949839,4463359746536,0), (60051600,8001232043647,1),
  (61203539,2748255952286,1), (62142239,2030996794286,0), (62319600,4913858571772,1), (62394239,442291262411,1), (63351839,7986231743411,1), (64190700,4441653742522,0),
  (64889039,127488042911,0), (65488500,5551276333522,1)
])

set_option maxRecDepth 4096 in
private def orb79 : Orbit := (14874452121375, 3137929818269, [
  (2619540,6773907003494,1), (4177861,6417393001588,0), (15404461,7834007489338,0), (31620661,3269360806588,0), (34863901,2356431470038,0), (34927200,6994269257144,1),
  (39293100,13054231232519,0), (41912640,1815756296369,0), (42785820,3027748691444,1), (48460561,5394282538213,0), (61932481,13044000772063,0), (62930401,5897967689413,0),
  (73159081,14460615259813,0), (82078920,12944050105694,0), (117879300,3137929818269,1)
])

set_option maxRecDepth 4096 in
private def orb80 : Orbit := (14874452121375, 7084417451819, [
  (15880741,4154044953088,1), (19123981,3241115616538,1), (31434480,6092787310394,0), (34965961,12512070430813,1), (35800380,12152749285769,0), (35963881,5366037348163,0),
  (38419920,914274349619,1), (46192561,13928684918563,1), (78586200,12042568158944,1), (89477341,5177155416463,1), (117879300,7084417451819,1)
])

set_option maxRecDepth 4096 in
private def orb81 : Orbit := (14874452121375, 6408869673313, [
  (3385919,4940893711769,1), (6005459,8576870896994,1), (43284780,12531792292588,1), (45298559,3618720189869,0), (46171739,4830712584944,0), (54511380,13948406780338,1),
  (65114280,8675452853713,0), (73970820,8470830761038,1), (77606219,3839082443519,1), (79584120,9179138004913,1), (81972119,9899044418894,0), (84591659,13535021604119,1),
  (85197420,9887445248788,1), (117879300,6408869673313,1)
])

set_option maxRecDepth 4096 in
private def orb82 : Orbit := (14874452121375, 14381079105254, [
  (16408861,628149944683,0), (31359841,10967187110833,1), (38345281,5568311896408,1), (42586441,12383801598583,0), (45405360,3032423042279,0), (49571881,6984926384158,1),
  (55185181,7693233628033,0), (73222380,11894133671204,1), (78586200,4464777691004,1), (84698460,12948724456529,1), (117879300,14381079105254,1)
])

set_option maxRecDepth 4096 in
private def orb83 : Orbit := (14874452121375, 11198990925599, [
  (578221,10657942274548,1), (50909869,13151798078113,0), (101241517,12960849332503,1), (117879300,11198990925599,0)
])

set_option maxRecDepth 4096 in
private def orb84 : Orbit := (14874452121375, 6127511059454, [
  (5239080,13399465429904,0), (8543761,1378442801458,1), (15529201,10854019708408,1), (16045981,8747086732183,1), (25383661,3503364533083,0), (31371181,5250522401308,1),
  (32369101,12978941440033,1), (33056100,7386723937454,1), (37982401,13687248683908,1), (38419920,14831820078629,0), (77713020,9873669371504,1), (117879300,6127511059454,1)
])

set_option maxRecDepth 4096 in
private def orb85 : Orbit := (14874452121375, 32005790308, [
  (27959699,327977202029,1), (55776719,9189687830954,0), (61140539,1760331850754,0), (62013719,2972324245829,1), (67252799,10244278616279,1), (80100900,695341145683,0),
  (83825280,9617763824083,0), (85197420,3510581365783,1), (89438580,10326071067958,0), (95051880,11034378311833,0), (96424020,4927195853533,1), (100433639,11676633265004,1),
  (102037320,5635503097408,0), (106545899,5286127909154,1), (117879300,32005790308,0)
])

set_option maxRecDepth 4096 in
private def orb86 : Orbit := (14874452121375, 11764692747838, [
  (12151739,8546821498769,0), (14771279,12182798683994,1), (38669400,10033275040588,1), (41912640,9120345704038,0), (47525940,9828652947913,1), (63367920,4225155640813,0),
  (64365840,11953574679538,1), (86372039,7445010230519,1), (93357479,2266497269744,0), (94230659,3478489664819,0), (117879300,11764692747838,0)
])

set_option maxRecDepth 4096 in
private def orb87 : Orbit := (14874452121375, 12506994354808, [
  (5096520,447782453533,1), (26177580,9388193887333,0), (29767619,1076350310204,0), (32165100,11135351755558,0), (33163020,3989318672908,1), (36004619,9733438846454,0),
  (41243699,2130941095529,1), (49005000,13260273487183,0), (69060719,10992651724454,0), (74424539,3563295744254,1), (106652700,11090379867058,0), (108353819,6034501017329,0),
  (112266000,11798687110933,0), (113717639,13479597158504,1), (117879300,12506994354808,1)
])

set_option maxRecDepth 4096 in
private def orb88 : Orbit := (14874452121375, 8494545085349, [
  (42422821,12880851174298,1), (48036121,13589158418173,1), (59262721,131320784548,0), (64876021,839628028423,0), (76102621,2256242516173,0), (78586200,13452695792474,0),
  (117879300,8494545085349,0)
])

set_option maxRecDepth 4096 in
private def orb89 : Orbit := (14874452121375, 5339358271724, [
  (38850721,8001090201673,1), (89182369,5027262023863,1), (117879300,5339358271724,1)
])

set_option maxRecDepth 4096 in
private def orb90 : Orbit := (14874452121375, 12853901911019, [
  (4365900,4039411765019,1), (9564361,8643101534713,0), (15177661,9351408778588,1), (37630861,12184637754088,0), (43659000,13955713179269,0), (46278540,2717238243119,0),
  (47151720,3929230638194,1), (59460361,8328298315213,0), (70686961,9744912802963,0), (72932281,1103564427688,0), (78586200,2937600496769,1), (82952100,8997562472144,0),
  (85156801,10248597954163,0), (86444820,13845532052444,1), (95385481,3936793403188,0), (117879300,12853901911019,0)
])

set_option maxRecDepth 4096 in
private def orb91 : Orbit := (14874452121375, 11723274764308, [
  (4746719,9640428804329,1), (10983719,3423065219204,1), (16222799,10695019589654,1), (66554447,1434133752899,0), (83332919,14598579511454,1), (83825280,6434580676708,1),
  (85714200,13094917363558,0), (88696739,7169223531254,0), (89569919,8381215926329,1), (96424020,1744012706158,1), (96940800,14511531851308,0), (102554100,345386973808,0),
  (106652700,10306660276558,0), (113263920,3868934437783,0), (117879300,11723274764308,0)
])

set_option maxRecDepth 4096 in
private def orb92 : Orbit := (14874452121375, 6187609855904, [
  (753181,11443124784583,0), (2642101,3229009350058,0), (6366481,12151432028458,1), (6740701,13190282652808,1), (7738621,6044249570158,1), (12354001,13898589896683,1),
  (23580601,440752263058,1), (27817020,174868363454,1), (29193901,1149059506933,0), (67110120,10091169777704,1), (73347120,3873806192579,1), (78586200,11145760563029,1),
  (92454901,14561925252058,1), (98068201,395780374558,1), (106403220,5133019070579,1), (107405881,10026510296833,0), (111767040,12578115211754,1), (112640220,13790107606829,1),
  (114908101,2520702106183,0), (117879300,6187609855904,1)
])

set_option maxRecDepth 4096 in
private def orb93 : Orbit := (14874452121375, 13903436765849, [
  (39293100,8945286058724,0), (42933121,1598328673048,1), (54159721,3014943160798,0), (104491369,4450537548613,0), (117879300,13903436765849,0)
])

set_option maxRecDepth 4096 in
private def orb94 : Orbit := (14874452121375, 12421113453163, [
  (10228680,6109308902188,1), (10473419,10690345238819,1), (15841980,6817616146063,1), (41907899,9698715097394,0), (49766519,5732194531694,1), (88186439,14436503550869,0),
  (92182860,10500813814213,0), (117879300,12421113453163,0)
])

set_option maxRecDepth 4096 in
private def orb95 : Orbit := (14874452121375, 786434994298, [
  (23916179,9396027032099,1), (74247827,3921365371694,0), (95426100,12827658140173,0), (102502379,14354177739224,1), (117879300,786434994298,0)
])

set_option maxRecDepth 4096 in
private def orb96 : Orbit := (14874452121375, 423377945713, [
  (14419739,1585377576644,0), (18785639,7645339552019,1), (21829500,11441490628213,1), (36299340,11945175779413,1), (38669400,13566412359838,1), (40914720,4925063984563,0),
  (52141320,6341678472313,1), (58078739,2687188844894,1), (61571459,7535158425194,1), (95426100,12464601091588,1), (99991379,1365015322994,0), (100864559,2577007718069,0),
  (117879300,423377945713,0)
])

set_option maxRecDepth 4096 in
private def orb97 : Orbit := (14874452121375, 2521583272454, [
  (5239080,9793537642904,1), (33056100,3780796150454,0), (38419920,11225892291629,1), (56869981,6804141169933,0), (60594361,852111726958,1), (67579801,10327688633908,0),
  (68096581,8220755657683,1), (72349200,13697097564704,1), (77434261,2977033458583,0), (77713020,6267741584504,0), (83421781,4724191326808,0), (84419701,12452610365533,0),
  (90033001,13160917609408,0), (117879300,2521583272454,0)
])

set_option maxRecDepth 4096 in
private def orb98 : Orbit := (14874452121375, 13001954819099, [
  (13846021,13939112590048,1), (39293100,8043804111974,1), (41912521,2606196688048,0), (92244169,8921552048488,1), (117879300,13001954819099,0)
])

set_option maxRecDepth 4096 in
private def orb99 : Orbit := (14874452121375, 1620101325704, [
  (5239080,8892055696154,0), (33396181,13386079234558,1), (38419920,10324410344879,0), (42733861,8142357035458,0), (44532180,3933904989029,0), (48347161,8850664279333,0),
  (50236081,636548844808,0), (53960461,9558971523208,1), (65187061,10975586010958,0), (71174581,12722743879183,0), (72172501,5576710796533,0), (83825280,13850206403279,0),
  (111642300,7837464910829,0), (117879300,1620101325704,1)
])

set_option maxRecDepth 4096 in
private def orb100 : Orbit := (14874452121375, 6182935505069, [
  (5878861,14505409393813,0), (9246841,8980612891588,1), (17105461,1047571760188,1), (31434480,5191305363644,0), (38419920,12792402869,0), (39558661,3880800735688,1),
  (70727580,233154656519,1), (78586200,11141086212194,0), (104672941,6147383916088,1), (107916181,5234454579538,1), (110286241,6855691159963,1), (117879300,6182935505069,0)
])

set_option maxRecDepth 4096 in
private def orb101 : Orbit := (14874452121375, 1554819704083, [
  (3079739,11443392697829,0), (8443559,4014036717629,0), (9316739,5226029112704,0), (11226600,2971434191833,1), (12598740,11738703854908,1), (23825340,13155318342658,0),
  (24342120,11048385366433,0), (45280620,8260128279433,0), (47736659,13930338131879,1), (53848919,7539832776029,1), (93142019,2581682068904,0), (117879300,1554819704083,0)
])

set_option maxRecDepth 4096 in
private def orb102 : Orbit := (14874452121375, 2184171458099, [
  (35278621,12175343563798,1), (39293100,12100472872349,0), (52118521,14300265295423,1), (57731821,134120417923,1), (63345121,842427661798,0), (68958421,1550734905673,1),
  (78586200,7142322165224,0), (117879300,2184171458099,0)
])

set_option maxRecDepth 4096 in
private def orb103 : Orbit := (14874452121375, 6116339092663, [
  (2370060,7737575673088,0), (16839900,8241260824288,0), (17186699,6743857605269,1), (19209960,9862497404713,0), (22453200,8949568068163,1), (56479799,1785706898144,1),
  (59099339,5421684083369,0), (81579960,9468993380338,1), (91406999,5642046337019,0), (98392439,463533376244,1), (98419860,11593915111963,1), (104033160,12302222355838,1),
  (117879300,6116339092663,1)
])

set_option maxRecDepth 4096 in
private def orb104 : Orbit := (14874452121375, 13750031573308, [
  (2211419,10541910751079,1), (4098600,8836852754683,0), (5096520,1690819672033,0), (8448419,4324547165954,1), (20938500,10961774486308,0), (32165100,12378388974058,0),
  (41504519,5583760043954,0), (47741519,14240848580204,1), (86161439,8070705478004,1), (95426100,10916802597808,0), (117879300,13750031573308,1)
])

set_option maxRecDepth 4096 in
private def orb105 : Orbit := (14874452121375, 1830698243173, [
  (5545379,5790099245099,0), (11226600,3247312730923,0), (22453200,4663927218673,1), (44838479,831948537974,0), (84131579,10748249952224,0), (117879300,1830698243173,0)
])

set_option maxRecDepth 4096 in
private def orb106 : Orbit := (14874452121375, 5817000611129, [
  (6112260,14300947376654,0), (32890741,6437380310083,0), (38504041,7145687553958,1), (39293100,858849904004,0), (40166280,2070842299079,1), (51102781,2455119583408,0),
  (55343941,9270609285583,0), (55718161,10309459909933,1), (56716081,3163426827283,0), (62329381,3871734071158,0), (66944761,11726074397683,1), (78586200,10775151318254,1),
  (79459380,11987143713329,0), (84698460,4384645962404,0), (117879300,5817000611129,0)
])

set_option maxRecDepth 4096 in
private def orb107 : Orbit := (14874452121375, 14417849897173, [
  (50331648,12267113931613,1), (51472379,14804918712599,0), (90765479,9846768005474,0), (106652700,13001235409423,1), (117879300,14417849897173,0)
])

set_option maxRecDepth 4096 in
private def orb108 : Orbit := (14874452121375, 5281453558319, [
  (10471561,3933993769813,0), (31434480,4289823416894,0), (35800380,10349785392269,1), (38419920,13985762577494,0), (48143041,9348609145213,0), (92425741,8325498681838,0),
  (103652341,9742113169588,1), (109265641,10450420413463,0), (110020680,9247974124019,1), (112508881,9537491076913,1), (117879300,5281453558319,1)
])

set_option maxRecDepth 4096 in
private def orb109 : Orbit := (14874452121375, 7593063138599, [
  (35788921,8006689468423,0), (39293100,2634912431474,1), (41402221,8714996712298,0), (91733869,4859284021363,0), (117879300,7593063138599,0)
])

set_option maxRecDepth 4096 in
private def orb110 : Orbit := (14874452121375, 3388341470144, [
  (4365900,9448303445519,0), (4461361,3766140195463,1), (10074661,4474447439338,0), (37517461,1326415244338,0), (39293100,13304642884394,0), (43659000,4490152738394,1),
  (46374001,1121793151663,0), (48744061,2743029732088,0), (59970661,4159644219838,1), (63213901,3246714883288,0), (67829281,11101055209813,0), (78586200,8346492177269,1),
  (84669181,13225976941438,1), (85571640,3167979216494,0), (86444820,4379971611569,0), (117879300,3388341470144,0)
])

set_option maxRecDepth 4096 in
private def orb111 : Orbit := (24350029028325, 11555120692177, [
  (97319,252426118976,1), (346799,21123879571826,1), (392040,622454597827,0), (498960,21990847418602,1), (748440,15033696267652,0), (997920,8076545116702,0),
  (1140480,4101030173302,1), (1247400,1119393965752,1), (1389960,21493908050677,1), (1496880,18512271843127,0), (1639440,14536756899727,0), (1746360,11555120692177,0)
])

set_option maxRecDepth 4096 in
private def orb112 : Orbit := (24350029028325, 19969698764077, [
  (249480,13012547613127,0), (392040,9037032669727,1), (498960,6055396462177,0), (709679,12186827698076,1), (748440,23448274339552,1), (959159,8708252122601,0),
  (997920,16491123188602,0), (1247400,9533972037652,0), (1389960,5558457094252,0), (1496880,2576820886702,1), (1746360,19969698764077,1)
])

set_option maxRecDepth 4096 in
private def orb113 : Orbit := (24350029028325, 3674801545477, [
  (22799,13039284953726,1), (106920,693165337927,0), (356400,18086043215302,0), (498960,14110528271902,0), (605880,11128892064352,1), (855360,4171740913402,0),
  (997920,196225970002,0), (1104840,21564618790777,1), (1247400,17589103847377,1), (1354320,14607467639827,0), (1496880,10631952696427,0), (1519679,16517860529201,1),
  (1603800,7650316488877,0), (1746360,3674801545477,1)
])

set_option maxRecDepth 4096 in
private def orb114 : Orbit := (24350029028325, 14041781719027, [
  (106920,11060145511477,1), (249480,7084630568077,1), (356400,4102994360527,1), (476399,19790196446051,0), (498960,127479417127,1), (605880,21495872237902,1),
  (725879,16311620870576,0), (748440,17520357294502,1), (855360,14538721086952,0), (1104840,7581569936002,0), (1354320,624418785052,0), (1603800,18017296662427,0),
  (1746360,14041781719027,0)
])

set_option maxRecDepth 4096 in
private def orb115 : Orbit := (24350029028325, 23735045674402, [
  (106920,20753409466852,1), (356400,13796258315902,0), (385679,18923989879826,0), (635159,15445414304351,1), (748440,2863592221552,1), (855360,24231985042327,0),
  (997920,20256470098927,0), (1104840,17274833891377,0), (1354320,10317682740427,0), (1496880,6342167797027,0), (1603800,3360531589477,1), (1746360,23735045674402,1)
])

set_option maxRecDepth 4096 in
private def orb116 : Orbit := (24350029028325, 7994049253252, [
  (142560,4018534309852,0), (249480,1036898102302,0), (498960,18429775979677,1), (748440,11472624828727,0), (891119,12860543916251,1), (997920,4515473677777,1),
  (1140480,539958734377,1), (1140599,9381968340776,0), (1247400,21908351555152,0), (1496880,14951200404202,1), (1746360,7994049253252,0)
])

set_option maxRecDepth 4096 in
private def orb117 : Orbit := (24350029028325, 18551555587627, [
  (106920,15569919380077,1), (356400,8612768229127,0), (605880,1655617078177,1), (855360,19048494955552,1), (907319,19405215749951,0), (1156799,15926640174476,0),
  (1354320,5134192653652,0), (1496880,1158677710252,1), (1603800,22527070531027,1), (1746360,18551555587627,0)
])

set_option maxRecDepth 4096 in
private def orb118 : Orbit := (24350029028325, 1916853979102, [
  (142560,22291368064027,1), (249480,19309731856477,1), (392040,15334216913077,0), (498960,12352580705527,0), (641520,8377065762127,1), (748440,5395429554577,1),
  (1140480,18812792488552,1), (1247400,15831156281002,1), (1322039,10358169391601,1), (1496880,8874005130052,0), (1571519,6879593816126,0), (1746360,1916853979102,1)
])

set_option maxRecDepth 4096 in
private def orb119 : Orbit := (24350029028325, 17962299420127, [
  (142560,13986784476727,0), (249480,11005148269177,0), (392040,7029633325777,0), (498960,4047997118227,1), (997920,14483723844652,1), (1140480,10508208901252,1),
  (1231319,24313719625226,0), (1247400,7526572693702,0), (1389960,3551057750302,0), (1480799,20835144049751,1), (1496880,569421542752,1), (1746360,17962299420127,0)
])

set_option maxRecDepth 4096 in
private def orb120 : Orbit := (24350029028325, 9861991304227, [
  (113519,2259825462926,1), (249480,2904840153277,0), (356400,24273232974052,0), (605880,17316081823102,1), (748440,13340566879702,0), (855360,10358930672152,0),
  (997920,6383415728752,0), (1104840,3401779521202,0), (1247400,23776293606127,0), (1354320,20794657398577,1), (1496880,16819142455177,1), (1603800,13837506247627,0),
  (1610399,5738401038401,1), (1746360,9861991304227,1)
])

set_option maxRecDepth 4096 in
private def orb121 : Orbit := (24350029028325, 5037947479627, [
  (142560,1062432536227,1), (188039,15940389485051,1), (249480,22430825357002,0), (437519,12461813909576,0), (748440,8516523055102,1), (891000,4541008111702,1),
  (997920,1559371904152,1), (1247400,18952249781527,0), (1496880,11995098630577,1), (1746360,5037947479627,1)
])

set_option maxRecDepth 4096 in
private def orb122 : Orbit := (193367877577875, 22070348319707, [
  (22516499,118591475950291,1), (22667040,18036369921257,1), (30375119,92809092273241,0), (33305580,6109825091057,1), (33679800,160190260875332,1), (39677159,129377983407016,1),
  (40479059,142532260793266,0), (71850240,20228749485632,1), (73036199,173839440972541,1), (83825280,116605755135557,1), (89876099,63343510928041,1), (97734719,37561127250991,0),
  (117505080,61357790113307,0), (117879300,22070348319707,0)
])

set_option maxRecDepth 4096 in
private def orb123 : Orbit := (193367877577875, 119677024459336, [
  (1122660,60745861768936,1), (11322061,184673253824747,1), (22922881,126969823690397,0), (24698520,176766588315661,0), (33026821,33048283152572,0), (39762781,99345841179272,0),
  (47247181,87068515618772,1), (50519700,174924989481586,0), (51642360,115993826791186,0), (56602681,71721858668147,1), (75218220,38646675760036,1), (80831520,130726617463786,1),
  (95521561,46553341269122,1), (97671420,20230687419286,1), (97766881,4196568085397,1), (108898020,11022693248911,0), (117226321,88296248174822,1), (117879300,119677024459336,1)
])

set_option maxRecDepth 4096 in
private def orb124 : Orbit := (193367877577875, 131707350844757, [
  (3839519,25703560054516,1), (11975040,34716478916807,1), (19556759,167506670278291,0), (28814940,7092496405682,0), (35016300,184762936302632,1), (46029060,133548949678832,0),
  (53236559,139882687767166,1), (53557319,67797247690516,0), (61095179,114100304090116,0), (70397219,150669195223891,0), (71199119,163823472610141,1), (84199500,186955315867007,1),
  (85536000,101890988769257,0), (87237119,40173265179391,0), (102375900,74267006258132,0), (117879300,131707350844757,0)
])

set_option maxRecDepth 4096 in
private def orb125 : Orbit := (193367877577875, 181039388772586, [
  (5470621,51937409533697,0), (13471920,53969069221411,0), (17445661,148314415183622,1), (51642360,177356191104436,1), (53370781,50709676977647,0), (67965361,65442467650247,1),
  (70210681,23085694466522,1), (79566181,7739037515897,1), (84199500,15295493705836,1), (84805261,37818485139122,1), (92058120,182880987606661,1), (97671420,81593051732536,0),
  (101039400,98167441239211,0), (117879300,181039388772586,0)
])

set_option maxRecDepth 4096 in
private def orb126 : Orbit := (193367877577875, 79532110955641, [
  (753181,159986447565632,1), (17593081,132362465054507,0), (18929581,47298137956757,1), (32877900,38753851058266,1), (35769481,19674155445632,1), (40415760,85056907457866,0),
  (46782241,161828046399707,0), (49397040,343361090416,1), (49717800,121625798591641,0), (50519700,134780075977891,1), (51272881,77114500032257,1), (57255660,167928854991241,1),
  (63247921,173491505682182,1), (67359600,24284145933391,0), (69449281,157794068001257,0), (80462041,106580081377457,1), (83397600,94001816080516,1), (84952681,21866535010007,1),
  (90935460,140304872480116,1), (97301941,78956098866332,1), (100237500,176873763613891,0), (101039400,190028041000141,1), (103129081,102546102979007,0), (117879300,79532110955641,1)
])

set_option maxRecDepth 4096 in
private def orb127 : Orbit := (193367877577875, 29823500529166, [
  (7858620,4041116852116,0), (17160660,40610007985891,1), (21777541,108778353503507,1), (23114041,23714026405757,0), (33752581,11787481575557,0), (34126801,165867917359832,0),
  (41538420,169785011918866,0), (50966701,138243934848707,1), (56793841,161833938961382,0), (58378320,59289081874366,0), (67806601,110619952337582,0), (68482260,109012250394391,1),
  (75218220,142161029407741,1), (84520260,178729920541516,0), (101486401,55371987315332,1), (117879300,29823500529166,1)
])

set_option maxRecDepth 4096 in
private def orb128 : Orbit := (193367877577875, 180711831667711, [
  (1122660,121780668977311,0), (15914761,59218882657622,1), (27515581,1515452523272,1), (34999981,182606004540647,1), (47151720,26017529605411,0), (50519700,42591919112086,0),
  (66434461,169714812702122,0), (75218220,99681482968411,0), (88139221,18089842029947,0), (100114261,114466847679872,0), (101039400,97839884134336,0), (117879300,180711831667711,1)
])

set_option maxRecDepth 4096 in
private def orb129 : Orbit := (193367877577875, 109877073621002, [
  (2483579,182321402220301,1), (19323479,71825472175801,0), (33679800,54629108598752,1), (53003279,44201489664676,0), (67359600,192749021154377,1), (69843179,127073437198051,0),
  (84199500,165125038643252,1), (86683079,16577507153551,1), (101039400,137501056132127,1), (117879300,109877073621002,0)
])

set_option maxRecDepth 4096 in
private def orb130 : Orbit := (193367877577875, 67458044110801, [
  (38850721,166216895659502,1), (89182369,7575075894437,1), (117879300,67458044110801,0)
])

set_option maxRecDepth 4096 in
private def orb131 : Orbit := (193367877577875, 166000878135436, [
  (2544901,137941773529247,0), (4790221,95585000345522,1), (6735960,5781779570911,1), (30985621,52614360883772,1), (38470021,40337035323272,0), (46029060,70237738763536,1),
  (57255660,61029744593161,1), (57929461,124436715412697,1), (64665421,190734273439397,1), (66236940,169684075803586,0), (74769361,96812732901572,0), (84199500,256983068686,1),
  (96548760,125485703785786,1), (117879300,166000878135436,1)
])

set_option maxRecDepth 4096 in
private def orb132 : Orbit := (193367877577875, 156145048802086, [
  (7858620,130362665125036,1), (17962560,180085833645061,1), (23841421,4114072221947,1), (30577381,70411630248647,0), (34802460,69589903600561,0), (40681321,169857967288697,1),
  (58378320,185610630147286,1), (64257181,15163665226397,1), (69496261,45243112849622,1), (74361121,114610002266447,1), (75218220,75114700102786,1), (97936981,153283577782022,1),
  (102162060,14341938578311,0), (117879300,156145048802086,1)
])

set_option maxRecDepth 4096 in
private def orb133 : Orbit := (193367877577875, 36236505640022, [
  (6368339,24452534548786,0), (28821539,6036546208036,1), (32189519,22610935714711,0), (40048139,190196429615536,1), (41164200,162079092635147,1), (50152079,46551720557686,0),
  (60623640,52810895146697,1), (67359600,119108453173397,0), (101039400,63860488151147,0), (106278480,93939935774372,0), (107407739,134948464593286,0), (117879300,36236505640022,0)
])

set_option maxRecDepth 4096 in
private def orb134 : Orbit := (193367877577875, 34702333623301, [
  (3640021,126364114566377,0), (20479921,98740132055252,0), (70811569,125823190754312,1), (84199500,62326316134426,0), (117879300,34702333623301,1)
])

set_option maxRecDepth 4096 in
private def orb135 : Orbit := (193367877577875, 17180766820561, [
  (3429421,189205673616647,1), (6735960,50329545833911,0), (13533361,95284133078822,1), (25508401,191661138728747,0), (27753721,149304365545022,1), (29189160,31913557493161,1),
  (30373261,67660150567697,1), (33679800,182924661887311,0), (42348301,164037156217622,0), (44593621,121680383033897,1), (49397040,131359894533211,0), (62868960,4289574982036,1),
  (74095560,188449458389536,1), (83076840,103735912022086,0), (87628921,51085761061022,0), (117879300,17180766820561,0)
])

set_option maxRecDepth 4096 in
private def orb136 : Orbit := (193367877577875, 11991707685301, [
  (50331648,40051388057206,0), (60283321,116428215718502,0), (67359600,150111620240926,1), (93963121,61180250696252,1), (117879300,11991707685301,0)
])

set_option maxRecDepth 4096 in
private def orb137 : Orbit := (193367877577875, 146432862470582, [
  (16839900,118808879959457,1), (33305580,130472339241932,0), (34763699,143595001622416,0), (35886359,84663838932016,1), (50145480,102848356730807,0), (51924359,154381509079141,1),
  (59462219,7316687900866,0), (68443499,115971019111291,1), (71850240,144591263636507,1), (73186740,59526936538757,1), (93142019,173060582967616,0), (117879300,146432862470582,1)
])

set_option maxRecDepth 4096 in
private def orb138 : Orbit := (193367877577875, 36886047655801, [
  (33679800,9262065144676,1), (75592321,109003588008002,1), (92432221,81379605496877,0), (117879300,36886047655801,0)
])

set_option maxRecDepth 4096 in
private def orb139 : Orbit := (193367877577875, 106470895675832, [
  (2818919,158757256054741,1), (28640099,156915657220666,0), (33305580,90510372447182,1), (36498719,131133273543616,1), (56346840,47188952255132,1), (66985380,35262407424932,0),
  (83825280,7638424913807,0), (95999699,101667692198416,0), (101039400,134094878186957,0), (112839599,184539639731791,1), (113160359,112454199655141,0), (117879300,106470895675832,1)
])

set_option maxRecDepth 4096 in
private def orb140 : Orbit := (193367877577875, 113261830371377, [
  (4014479,156771948040051,0), (16839900,85637847860252,1), (20854379,46276017995551,0), (37694279,129147965528926,1), (50519700,30389882838002,1), (67359600,2765900326877,1),
  (84199500,168509795393627,1), (88213979,184395930551176,1), (105053879,73900000506676,1), (117879300,113261830371377,0)
])

set_option maxRecDepth 4096 in
private def orb141 : Orbit := (193367877577875, 163650647242426, [
  (33679800,136026664731301,0), (61814221,71006963842502,0), (67359600,108402682220176,1), (78654121,43382981331377,1), (95494021,15758998820252,0), (117879300,163650647242426,0)
])

set_option maxRecDepth 4096 in
private def orb142 : Orbit := (193367877577875, 53502239688241, [
  (9302040,90071130822016,0), (10103940,103225408208266,0), (21301261,164865835253807,1), (21675481,125578393460207,0), (27502621,149168397572882,0), (42661080,134532588387541,1),
  (42981840,62447148310891,0), (44342521,121544415061757,1), (54981061,109617870231557,1), (55355281,70330428437957,1), (59500980,24036658343041,0), (67359600,191622152243866,0),
  (93525721,123736794626132,1), (105500761,26745922698182,1), (110020680,79284623365291,1), (117879300,53502239688241,0)
])

set_option maxRecDepth 4096 in
private def orb143 : Orbit := (193367877577875, 25580786798911, [
  (20207880,125027123838961,1), (23229061,190188344931272,0), (28066500,99244740161911,1), (28468141,26899914976622,1), (30713461,177911019370772,0), (37047780,14531193794461,1),
  (50519700,80828751821161,0), (56908861,134940379909022,1), (62147941,165019827532247,1), (64393261,122663054348522,1), (67359600,163700699354536,1), (87567480,69779158816711,0),
  (95426100,43996775139661,0), (98073061,67415089326272,0), (112667641,82147879998872,1), (117879300,25580786798911,0)
])

set_option maxRecDepth 4096 in
private def orb144 : Orbit := (193367877577875, 174241660300051, [
  (33679800,146617677788926,1), (49567021,15213070312127,1), (66406921,180956965378877,1), (116738569,117852634535687,0), (117879300,174241660300051,1)
])

set_option maxRecDepth 4096 in
private def orb145 : Orbit := (193367877577875, 43667207631391, [
  (801900,56821485017641,1), (7678681,39554618673257,0), (9015181,147858169153382,1), (16519140,5256717663541,1), (24518581,11930636162132,1), (34481700,29197502506516,1),
  (41358481,177674531228882,0), (50519700,98915172653641,1), (53333521,80683659300932,1), (85001400,84445467528766,0), (93214681,9738256597757,0), (117879300,43667207631391,0)
])

set_option maxRecDepth 4096 in
private def orb146 : Orbit := (193367877577875, 58395630875926, [
  (35788921,172986409160252,1), (86120569,108353478494312,0), (101039400,168891560920426,0), (103148521,62490479115752,1), (117879300,58395630875926,0)
])

set_option maxRecDepth 4096 in
private def orb147 : Orbit := (193367877577875, 163170949651397, [
  (210719,128739437694211,0), (18173279,152680222537186,0), (53139240,192022664718572,1), (59875200,64952345167397,0), (64202339,56917083165286,0), (65114280,95031792790622,0),
  (67570319,73491472671961,1), (69979140,164398682207447,0), (75428939,47709088994911,1), (98794080,39783827768372,1), (102372779,180304205048311,1), (117879300,163170949651397,1)
])

set_option maxRecDepth 4096 in
private def orb148 : Orbit := (193367877577875, 140646987678541, [
  (1603681,183754961634932,0), (7858620,114864604001491,1), (16839900,30151057634041,1), (17962560,164587772521516,1), (18817801,116843537330207,0), (24698520,4368673956991,0),
  (35283481,128506996612682,0), (35657701,89219554819082,1), (41538420,87240621490366,0), (50519700,2527075122916,0), (52123381,100883014101557,1), (73828141,142625921007257,1),
  (84520260,96185530113016,1), (86177401,6347607285707,0), (108844441,2313628887257,0), (117879300,140646987678541,0)
])

set_option maxRecDepth 4096 in
private def orb149 : Orbit := (193367877577875, 74132517203432, [
  (374220,34845075409832,1), (6201360,58435079522507,0), (25952519,175586412198541,0), (26273279,103500972121891,0), (27075179,116655249508141,1), (33679800,18884552181182,0),
  (38544660,88251441598007,0), (39881160,3187114500257,1), (43113179,186372919655266,0), (50651039,39308098476991,0), (55384560,60627459086882,0), (56721060,168931009567007,0),
  (60754979,89031266997016,0), (76792979,158748937144141,1), (93312119,120338447176291,0), (117879300,74132517203432,1)
])

set_option maxRecDepth 4096 in
private def orb150 : Orbit := (193367877577875, 192270957946411, [
  (8981280,107557411578961,0), (19044601,111443616919322,1), (22453200,173854969605661,1), (33264961,165463849385522,1), (33679800,164646975435286,1), (39293100,63359039561161,0),
  (43783740,21002266377436,1), (47859541,180196640058122,1), (52724401,56195651897072,0), (66944761,110215884363272,0), (72972900,35735057050036,0), (83784661,82591901852147,1),
  (93140161,67245244901522,0), (109980061,39621262390397,0), (111143340,159122178933061,0), (117879300,192270957946411,1)
])

set_option maxRecDepth 4096 in
private def orb151 : Orbit := (193367877577875, 82802994208622, [
  (4864860,152169883625447,1), (5109599,119924512049686,0), (45280620,163219476629897,1), (72224460,41673953580947,0), (88186439,13111779673336,0), (106148999,37052564516311,1),
  (112884959,70201343529661,0), (117879300,82802994208622,0)
])

set_option maxRecDepth 4096 in
private def orb152 : Orbit := (193367877577875, 67165010484916, [
  (17962560,91105795327891,1), (23410501,176349744715832,0), (24698520,124254574341241,0), (27901141,91636198348382,1), (39876181,188013203998307,0), (41538420,13758644296741,0),
  (44741041,64012215837257,1), (51642360,63481812816766,1), (57090301,121101779693582,1), (84199500,94788992996041,1), (90395881,105141256464932,1), (92058120,69006609318991,0),
  (101039400,177660940529416,1), (107235781,77517273953807,1), (107610001,38229832160207,0), (117879300,67165010484916,1)
])

set_option maxRecDepth 4096 in
private def orb153 : Orbit := (193367877577875, 42454518438676, [
  (578221,124726329042002,0), (50909869,119708791463312,1), (101241517,149408374020047,1), (117879300,42454518438676,0)
])

set_option maxRecDepth 4096 in
private def orb154 : Orbit := (223116781820625, 130228938267014, [
  (437519,179475737429782,0), (50769167,209414340841492,1), (86508119,33800547606157,0), (97734719,179711839844407,1), (148066367,60905922042367,0), (196465500,105438184731389,1),
  (246797148,168605653857059,1), (288149400,34371357929264,1), (308295839,144752942318932,0), (350333219,115964187895657,0), (392931000,80647431195764,1), (409941119,8841149488657,1),
  (460272767,219398100088492,0), (484614900,9580604393639,1), (534946548,221492594733059,1), (585278196,21966196714454,0), (589396500,55856677660139,0), (639728148,119024146785809,1),
  (674033519,9481998899782,1), (724365167,39420602311492,1), (727422239,162932828245057,0), (729293339,38506855737682,1), (779624987,108110664806392,0), (829956635,41910843226402,1),
  (880288283,221247225661087,0), (895821239,120434393612557,0), (926632019,168851128771657,1), (976963667,198789732183367,1), (1027295315,92924704946377,0), (1060913700,40982225538764,0),
  (1074011400,158325125607389,1), (1124343048,147120334126184,1), (1174674696,170710717928204,1), (1217650439,138378177124057,1), (1227005939,185598660049057,1), (1277337587,180830208510892,0),
  (1327669235,40258126324027,0), (1378000883,145222248151837,1), (1428332531,143217753044572,0), (1470248939,74630525175307,0), (1520580587,144234334244017,1), (1531852679,102526587611857,0),
  (1582184327,60217852148317,0), (1632515975,105222267856702,0), (1648003439,79352573467807,0), (1698335087,74584121929642,1), (1748666735,157128821563402,0), (1768189500,130228938267014,0)
])

set_option maxRecDepth 4096 in
private def orb155 : Orbit := (223116781820625, 200101694142682, [
  (50331648,30714800154517,1), (67359600,183102320289682,0), (117691248,13715426301517,1), (128963340,210998382726232,1), (166527900,58912450196932,0), (216859548,38270077422517,1),
  (267191196,150798850502527,0), (301002361,51564839696264,0), (351334009,9788051760059,0), (354243780,442249363657,0), (365737680,64830750723532,0), (416069328,78895432898992,0),
  (466400976,3014479108252,0), (516732624,135630579780937,0), (522642780,181060596551782,0), (572974428,152626844094742,1), (620207280,99773908088032,1), (670538928,188210850870367,1),
  (720870576,186702157686502,0), (771202224,170573737145437,1), (821533872,43067277103672,0), (871865520,173111529379582,0), (872805780,36026256139282,0), (884032380,181937548377532,0),
  (934364028,47257709339242,0), (984695676,45749016155377,1), (1008278161,140811552424514,1), (1058609809,99034764488309,0), (1094593500,146978650852057,1), (1136630880,118189896428782,0),
  (1186962528,206626839211117,1), (1196238780,11066858021782,1), (1204743661,116020798888889,1), (1255075309,74244010952684,0), (1293803280,152896951378657,0), (1296427561,44953972086764,1),
  (1346759209,151921705364309,1), (1397090857,200204855533829,1), (1401209161,91230045353264,1), (1448837280,170435987893657,0), (1476155340,94127687486857,1), (1492893061,20163218551139,0),
  (1543224709,127130951828684,0), (1546401780,89149299429907,1), (1557628380,11943809847532,0), (1597674661,66439291817639,1), (1648006309,24662503881434,1), (1698337957,147317914657829,1),
  (1748669605,66540190963574,0), (1768189500,200101694142682,1)
])

set_option maxRecDepth 4096 in
private def orb156 : Orbit := (223116781820625, 209459810876032, [
  (50331648,202359264736492,0), (100663296,92084814933877,0), (131974920,45588994965307,0), (182306568,3781393875892,1), (232638216,81916670944027,0), (252598500,145712158927282,1),
  (302930148,138611612787742,0), (321051481,87016597123889,0), (371383129,151065950762684,1), (375217920,157737641912182,0), (425549568,190302301429642,0), (436821660,185633704348732,1),
  (474386220,33547771819432,0), (517516981,62225843588264,0), (567848629,126275197227059,1), (609200881,214275798606764,0), (659532529,203952891638684,0), (709864177,201086740046954,0),
  (713982481,37435090052639,0), (726984720,192916901691307,1), (728855820,68490929183932,0), (779187468,101055588701392,1), (796215420,51491555330932,1), (805570920,98712038255932,0),
  (805666381,189485045071139,0), (855998029,179162138103059,1), (906329677,176295986511329,0), (910447981,12644336517014,1), (960779629,76693690155809,0), (981454320,4743277235182,1),
  (1031785968,37307936752642,0), (1082117616,189815474427652,0), (1083099600,91948266225532,0), (1094593500,156336767585407,0), (1110417660,15639965818732,0), (1160749308,159408862624567,0),
  (1180664100,10661577761782,1), (1191890700,156572870000032,0), (1217212920,168362250570307,0), (1267544568,200926910087767,0), (1317876216,130317665942152,1), (1368207864,218819943524962,1),
  (1381965181,220886666216264,1), (1395062881,115112784464264,1), (1444489200,92825218051282,1), (1494820848,160096932518617,1), (1504097100,208818961464907,0), (1554428748,159219980692867,1),
  (1604760396,6447096257752,1), (1655092044,12785733551062,1), (1705423692,50611622469922,1), (1755755340,76131562690207,1), (1768189500,209459810876032,0)
])

set_option maxRecDepth 4096 in
private def orb157 : Orbit := (223116781820625, 183847516665014, [
  (13097700,78073634913014,0), (63429348,100380454930559,1), (113760996,11089621052579,0), (164092644,190173867225824,1), (194861819,140462846349157,0), (245193467,179220294892117,0),
  (248250539,70796893873807,1), (292159019,140698948763782,1), (326836739,199708812259057,0), (377168387,203759205852142,0), (427500035,21738551548402,1), (447460319,76715194400407,1),
  (497791967,115472642943367,0), (548123615,191275825410127,0), (598455263,12586692949687,1), (604365419,192945040228657,0), (654697067,189204054139117,0), (705028715,222508801973377,1),
  (707275800,49977447572639,1), (747834239,93462725677807,0), (798165887,97513119270892,1), (848497535,138609246787777,0), (868457819,193585889639782,0), (903741300,25186694037014,1),
  (921846539,123919937164432,0), (923717639,222610746477682,0), (965755019,193821992054407,1), (995425200,177236649055514,1), (1045756848,199543469073059,1), (1096088496,110252635195079,0),
  (1100206800,395940501389,0), (1122927419,5412265183657,0), (1173259067,118541974333492,0), (1191890700,152445895519889,0), (1242222348,174752715537434,0), (1243675739,141863720675932,0),
  (1294007387,220286374875892,0), (1296672300,198721968786389,1), (1347003948,72284267590184,0), (1386752519,87575905473157,0), (1437084167,200705614622992,1), (1487415815,127764275876002,0),
  (1537747463,23447404022437,0), (1557877979,106012131163732,1), (1595442539,177042980455057,1), (1645774187,181093374048142,0), (1696105835,222189501565027,0), (1726276979,63513696531232,1),
  (1768189500,183847516665014,0)
])

set_option maxRecDepth 4096 in
private def orb158 : Orbit := (223116781820625, 33391486248014, [
  (50331648,176516484563684,1), (91781219,155332632414907,1), (104781600,79667559514514,1), (155113248,74048036616434,1), (205444896,4452623531579,1), (255776544,113280070159199,1),
  (274133279,96563368523107,0), (311697839,167594217814432,0), (344379719,91584980466157,1), (355606319,14379490883782,1), (390284039,73389354379057,1), (440615687,115360782036517,0),
  (490947335,134409796725277,0), (499413719,109124016981157,0), (549745367,143304064955992,1), (576298800,64793107393139,0), (589396500,182136007461764,1), (639728148,102144223956809,0),
  (642882539,9641702430307,1), (693214187,51613130087767,0), (743545835,70662144776527,1), (763506119,109764866392282,1), (813837767,186443348999617,0), (864169415,17082636817627,0),
  (914501063,53573325559687,1), (920411219,2877930399907,1), (931905119,67266431759782,1), (982236767,143944914367117,0), (985293839,220717261105057,0), (1035625487,39571906941892,0),
  (1054524539,79291914744682,1), (1104856187,195635603009017,1), (1155187835,65940096484027,0), (1205519483,142095990883087,0), (1237892339,156969609156307,0), (1283574600,154039820121389,1),
  (1307123039,15544262795932,1), (1357454687,131887951060267,0), (1407786335,2192444535277,0), (1458117983,78348338934337,1), (1480040100,129249066585764,1), (1484877539,20266311088432,1),
  (1535209187,62237738745892,0), (1571724000,58182239783639,1), (1594007219,56000973690532,1), (1621325279,202809455104357,0), (1671656927,207240598836442,0), (1676505600,104458313050139,1),
  (1726837248,98838790152059,1), (1768189500,33391486248014,0)
])

set_option maxRecDepth 4096 in
private def orb159 : Orbit := (223116781820625, 42573665392282, [
  (50331648,215377559930242,0), (53388720,196024494737557,1), (103720368,111004552505017,1), (154052016,146809372943152,0), (190924981,141693436937639,1), (241256629,72578229094559,0),
  (291588277,122919109794704,0), (341919925,203526252002324,0), (349895700,202178897678782,1), (387390481,116902683402014,1), (409503600,95055859271782,0), (459835248,2244537356617,1),
  (479074381,45835856599889,1), (529406029,125465169970559,1), (579737677,101433790063829,1), (583855981,92111929866389,1), (634187629,22996722023309,1), (662102100,31308207323032,0),
  (675539881,21045103064264,1), (725871529,100674416434934,1), (726984720,26030756207557,1), (770893200,95932811097532,0), (780321481,67321176330764,1), (805570920,154942674592807,1),
  (855902568,69922732360267,1), (906234216,105727552798402,0), (956565864,51070577750587,1), (981454320,60973913572057,0), (1031785968,50326231946392,0), (1082117616,160503312991402,0),
  (1132449264,180218598550462,1), (1180664100,66892214098657,1), (1191890700,212803506336907,1), (1242222348,13746097840492,0), (1264936381,169789624278014,1), (1315268029,26302155828059,1),
  (1365599677,2270775921329,0), (1415931325,8505657522074,1), (1444489200,149055854388157,0), (1469811420,160845234958432,1), (1520143068,150197553332767,1), (1568979720,36655364865682,0),
  (1619311368,174752204453767,1), (1669643016,210557024891902,1), (1719974664,155900049844087,0), (1768189500,42573665392282,0)
])

set_option maxRecDepth 4096 in
private def orb160 : Orbit := (223116781820625, 59946008809889, [
  (50331648,148394167311809,1), (100663296,82914215288204,1), (104781600,106222082076389,1), (150272939,123377741500807,1), (196465500,35155255274264,0), (246797148,123603413776184,1),
  (297128796,58123461752579,1), (301247100,81431328540764,0), (316800839,205305279375682,1), (367132487,108820838472517,1), (417464135,42327055388152,1), (467795783,156110022347212,1),
  (518127431,112656955123072,0), (568459079,140676967947232,0), (569399339,141557627426932,1), (619730987,45073186523767,0), (670062635,201696185260027,1), (672915719,104336643909907,0),
  (723247367,60823324117,0), (768609119,147475927953532,0), (772764300,66556876419389,1), (785862000,183899776488014,1), (836193648,49231153169309,1), (865906319,147712030368157,0),
  (916237967,160306905021742,1), (966569615,202892437494127,0), (1016901263,202637938189312,0), (1067232911,45147404701297,0), (1117564559,182246733082207,0), (1167896207,11493497944792,0),
  (1189606619,41229841372282,0), (1205430779,123649821426232,1), (1255762427,212741878418317,1), (1286903819,41465943786907,1), (1312226039,53255324357182,0), (1321581539,100475807282182,0),
  (1371913187,3991366379017,0), (1422244835,160614365115277,1), (1444076219,76172998736782,1), (1480040100,155803589147639,1), (1497464939,6507046261432,1), (1547796587,207511647785767,1),
  (1598128235,215390125308277,0), (1648459883,180428571053587,0), (1676505600,131012835612014,0), (1726837248,70716472900184,0), (1768189500,59946008809889,1)
])

set_option maxRecDepth 4096 in
private def orb161 : Orbit := (223116781820625, 16367848905764, [
  (50331648,163314346778309,0), (91683900,168417803924264,1), (92631719,200205156149407,1), (142963367,200453647619242,1), (179557679,16773817335607,0), (196465500,214693877190764,0),
  (246797148,138523593242684,1), (288149400,143627050388639,0), (338481048,216201287654309,1), (388812696,180705409076954,1), (392931000,189903123655139,1), (416332019,93722967153532,0),
  (466663667,19599198016492,0), (469720739,24057014678182,0), (513629219,93959069568157,0), (538951439,105748450138432,0), (589283087,71289886658392,0), (639614735,3326296052152,1),
  (668930519,29975315204782,1), (719262167,178968327888367,1), (769593815,71339531625127,1), (791549939,42000798189682,0), (800905439,89221281114682,1), (851237087,203507238848392,0),
  (864448200,175028671533764,1), (877545900,69254789781764,0), (927877548,141829027047434,0), (976788839,218369301914557,0), (1027120487,183910738434517,1), (1077452135,115947147828277,1),
  (1078434119,82457509084282,1), (1089928019,146846010444157,0), (1105752179,6149208677482,0), (1156083827,82894882485817,1), (1206415475,126135529167952,1), (1256747123,23355656037262,0),
  (1307078771,181353007944622,1), (1357410419,141848663397157,1), (1397786339,112123215333307,0), (1448117987,77664651853267,1), (1498449635,9701061247027,1), (1526749679,123019903916857,0),
  (1577081327,199765577725192,1), (1627412975,19889442586702,1), (1642900439,99845889772807,1), (1693232087,214131847506517,0), (1743563735,71795996293402,1), (1768189500,16367848905764,1)
])

set_option maxRecDepth 4096 in
private def orb162 : Orbit := (223116781820625, 179506800028657, [
  (50331648,61120827232867,0), (100663296,187023448945252,1), (150953220,28554159089557,0), (201284868,215448608403892,0), (251616516,200398088585152,0), (279916560,39450847673107,0),
  (330248208,114432752455192,1), (380579856,210586469924827,1), (386711820,192173132424682,1), (390719581,33927149433764,0), (441051229,92685195993809,0), (491382877,99813735550829,1),
  (541714525,138090421128449,0), (570079620,46734045015682,1), (620411268,159256233723142,0), (639310320,128425480475932,0), (689641968,92203147969642,1), (739973616,77152628150902,1),
  (771160500,151343154855532,0), (821492148,149827877299117,1), (871823796,169484412430252,0), (922155444,187749487901062,0), (926194500,168882191370532,1), (976526148,50496218574742,0),
  (992948220,39178767747682,0), (1023759000,87595502906782,0), (1074090648,86080225350367,0), (1097995381,123173862162014,0), (1121911560,50075456331232,1), (1172243208,125057361113317,0),
  (1192158000,45097068274282,0), (1242489648,43581790717867,1), (1292821296,63238325849002,0), (1294460881,98383108626389,0), (1312906320,181548523766557,1), (1363237968,145326191260267,1),
  (1386144781,27316281824264,0), (1436476429,11702067777434,1), (1486808077,167575128548204,0), (1490926381,73592355090764,0), (1498145220,134800245670807,0), (1548476868,98577913164517,1),
  (1582610281,2525528288639,1), (1611284400,63276954200407,0), (1661616048,210506197857742,0), (1711947696,155790472382002,1), (1762279344,99683287245937,1), (1768189500,179506800028657,0)
])

set_option maxRecDepth 4096 in
private def orb163 : Orbit := (223116781820625, 104263586810407, [
  (50331648,43368085370242,0), (97297200,104499689225032,1), (147628848,117976448391742,0), (164899681,137107637469389,1), (177997381,31333755717389,0), (184223160,144185132231857,0),
  (221787720,215215981523182,1), (254469600,139206744174907,1), (304801248,152683503341617,0), (355132896,168812500420252,0), (405464544,69786935645437,1), (436821660,80437480283107,1),
  (487153308,170411421788317,0), (537484956,39920819384827,0), (577902600,114247346057407,1), (628234248,10853409984742,0), (678565896,133228493644627,0), (728897544,140449015451062,0),
  (779229192,151818368976172,1), (829560840,78567243726457,1), (830501100,50499694108657,1), (872175481,3237568377014,0), (922507129,210152213142059,1), (964614420,126913678453432,1),
  (1014946068,105683382670267,0), (1065277716,87105324799027,1), (1068640981,201563596662014,0), (1118972629,185361459606434,1), (1149853320,80165400357682,0), (1160324881,130496769859889,0),
  (1210656529,39922372197434,0), (1217212920,63166026504682,0), (1226568420,110386509429682,0), (1251498600,167370389348032,0), (1265106481,176772843126389,1), (1278816660,91062088941232,0),
  (1329148308,181036030446442,0), (1356790381,105706016324264,0), (1407122029,15131618661809,1), (1457453677,188642369695079,1), (1461571981,151982089590764,1), (1511903629,135779952535184,0),
  (1515591000,168011238759157,1), (1531415160,27314436992482,1), (1581746808,117288378497692,1), (1601661600,22336048935532,0), (1638210420,180036721744057,1), (1688542068,158806425960892,0),
  (1699814160,207932784180607,0), (1750145808,74789943865192,1), (1768189500,104263586810407,1)
])

set_option maxRecDepth 4096 in
private def orb164 : Orbit := (223116781820625, 172405436651857, [
  (50331648,56900286598942,0), (81473040,90221559012532,1), (131804688,121336008441742,1), (182136336,54567861286627,1), (232467984,211288805318062,0), (236774340,26237804649157,1),
  (252598500,108657784703107,0), (292034160,55262661487057,1), (334071540,26473907063782,1), (359393760,38263287634057,0), (366463321,65851368808889,0), (368749260,85483770559057,0),
  (419080908,7518904431517,1), (420997500,66159350070607,1), (458562060,137190199361932,1), (508893708,59225333234392,1), (559225356,106494652343152,1), (562928821,41060615273264,1),
  (613260469,91881701215184,1), (654612721,193110570291764,0), (657771840,143108499888532,1), (708103488,99850688710867,0), (743842440,220550091885532,0), (780391260,155133982873432,0),
  (830722908,151541377352767,1), (851078221,168319816756139,0), (901409869,144768642091184,0), (951741517,92516957764454,1), (955859821,214595890022639,0), (1006191469,42300194143934,0),
  (1007667540,79596950354407,0), (1042345260,138606813849682,1), (1092676908,60641947722142,0), (1094593500,119282393361232,0), (1144925148,3777243308317,1), (1164839940,114304005304282,1),
  (1210744260,96108379217182,1), (1218228660,44638052828932,1), (1268560308,41045447308267,0), (1318891956,162687027023902,0), (1331367840,196231543179157,1), (1381699488,152973732001492,0),
  (1427377021,199721437901264,1), (1440474721,93947556149264,1), (1490806369,70396381484309,1), (1515591000,13036306779982,1), (1565922648,120647938547692,1), (1616254296,130376973731077,1),
  (1666585944,140478318280387,1), (1716917592,35674085276497,0), (1767249240,71129924344657,0), (1768189500,172405436651857,1)
])

set_option maxRecDepth 4096 in
private def orb165 : Orbit := (322279795963125, 203933820958583, [
  (12060,10912808574383,1), (923159,115574588650879,0), (1435439,309988890182329,0), (1702260,226835139949133,0), (1773659,161371924610254,1), (2479979,113891280199054,0),
  (2552760,178308161449133,0), (3402000,37850237042333,0), (4180979,79376466740929,1), (4264679,170892378603304,0), (4518360,7928591964008,0), (4955879,108959052023179,1),
  (5413680,12723943249733,1), (5806379,182780718066304,0), (5991300,57947145999458,0), (6009239,163002020277454,0), (6656879,172529393858179,1), (6859739,236823686320579,0),
  (7639679,47029191655804,1), (7710239,226572362112454,0), (7805700,107622596323958,0), (9356760,84347799328508,0), (9393300,45997377543833,0), (9583560,125587643223758,0),
  (9695700,124337444473958,0), (9940439,207475648101079,0), (10206000,210121010717333,0), (10278659,269041158157129,1), (10450739,103239698283079,1), (11068560,10609514958758,0),
  (11301239,121012704158704,0), (11835479,267357849705304,0), (12795300,314290909925708,0), (13948200,203982347937083,0), (14311379,262425621529429,1), (14443679,91128083367679,0),
  (14458500,275753749138583,0), (14470679,61888653147679,1), (15619680,299154433845983,0), (16144679,140686260160804,1), (16197300,134195160967583,1), (16470180,250627455345983,0),
  (17933159,316900890702754,1), (18976860,79748520144008,0), (19163639,139899134596579,0), (19562760,216644474464133,1), (19806239,256706267789329,1), (20146439,294642233231704,0),
  (21190979,98544623248429,1), (21274679,105987544859554,0), (21413700,312042493255208,1), (22378860,221932567149008,0), (22975679,155545721652679,0), (23799179,244594652873929,1),
  (24720239,147655363326829,0), (25666200,125456260922708,0), (25780860,308067953986508,1), (26403300,196431010893833,1), (26676180,74656499560358,1), (27668639,317629193352829,0),
  (28519139,293365704102829,0), (30078180,132767556314108,1), (30630179,259454114365804,1), (31321379,253569447953179,0), (32171879,313378948954429,0), (34021260,274452237602258,0),
  (34057800,11907175147583,1), (34330680,268461119944733,0), (35210700,307951399373333,1), (36644159,301554233752129,1), (36837360,97582184742758,1), (37024139,148815966895954,1),
  (37156439,285786059655454,1), (37459800,322237202655083,0), (37732680,270523516530983,0), (38345159,84881274749629,1), (38500560,59045023955633,0), (38517239,241359610838704,1),
  (38612700,113843485373333,1), (39051479,9376300254679,1), (39135060,286849340070008,0), (39274200,203766672477083,0), (40676879,84756221496304,0), (40861800,268250939073833,0),
  (41134680,258573748075358,1), (41675760,314123042526008,1), (42377879,78265738121929,0), (42510179,229247995923304,0), (43387560,268409088240008,1), (43641360,87694812873383,1),
  (44678639,238712194567204,1), (45114300,165737696992583,1), (45416700,272102094006458,0), (45927000,49618029328583,0), (45999659,132741007295254,0), (46171739,177122023049329,0),
  (46789560,256459319784383,1), (46928700,243437477400833,1), (47022239,152858533799329,1), (47362439,176782334199829,0), (47893860,195364046420258,1), (49181879,66315969666304,0),
  (49669200,43479366548333,1), (50191679,121758812872054,0), (51015179,14637433507054,0), (51340680,110627122373483,0), (51865679,60434769466429,1), (51918300,127825995039458,1),
  (53071200,129614753385833,0), (53581500,89288834252333,1), (53593560,22377307245008,1), (54742680,28616528708483,0), (54884639,143720634153454,0), (56205659,303980582677129,1),
  (56995679,263942859877054,1), (57134700,81478686657083,0), (58537379,219782539172554,1), (58696679,75294230958304,0), (58995180,108261432171608,1), (59520179,80270171928304,1),
  (60385500,247547442885458,0), (61248060,62048112168758,1), (62397180,222421149092858,0), (62974800,57461876214458,0), (63165060,221125132145633,0), (64240139,297187203659704,1),
  (64710659,117394350344629,1), (65090639,286935879451579,1), (65222939,101626176247954,0), (65416979,153986696184679,0), (65754360,3015235390883,0), (66073439,161435677249204,1),
  (67117979,147496212810304,0), (68052179,228760800464554,0), (68191200,235309208502083,1), (68743379,222876134051929,0), (68946239,105012280969954,1), (69156360,145199282395883,1),
  (69726179,321570572519554,1), (69796739,276919102306204,1), (72877439,205534568961079,0), (73453680,320203010770358,0), (73595639,128373977202829,1), (73727939,83185924417954,1),
  (74066159,270860919850879,1), (74238239,315241935604954,1), (74333700,177535144654583,1), (75960360,149324075568383,0), (76397879,4504730801929,0), (76582800,275893938187583,1),
  (77248379,204435882221929,0), (78246000,237356777400458,1), (78258060,156433085351258,0), (79152239,108105875849329,0), (79247700,38835604300208,1), (79984800,81786024187583,1),
  (80870159,216874656269629,0), (81137700,83574782533958,0), (81720659,206623332061504,1), (81876060,190431818244383,0), (81892739,82858367313079,1), (82232939,36721342504204,0),
  (83277479,289013013860929,0), (84211679,62009970593929,1), (84902879,112173964348804,1), (85278060,304591535165633,1), (85900500,206966757114833,0), (86051700,127033387723958,1),
  (88680060,306653931751883,0), (88792200,81209092332083,1), (89314560,16008141316883,0), (89453700,213168774561458,1), (90463680,176381178240983,0), (90737939,144390576051079,1),
  (91456139,39205654209079,0), (91782479,242548431947179,0), (92194200,195368809253333,0), (92438939,67839267467329,0), (92716560,60107033028758,1), (93483479,292106608740304,1),
  (93567179,215476540100179,1), (94258379,265640533855054,0), (95257260,73368570442883,1), (95311739,319683502109329,0), (95484060,240717899715008,0), (96091679,31803852151429,0),
  (97222860,99159311544008,1), (98073360,176741818420883,0), (98118180,33893837620358,0), (98886060,60622150756883,1), (98998200,185481437383958,1), (99110639,199162707089704,1),
  (99736560,138204657633758,0), (99753239,133811694738079,0), (100431659,191276675110879,1), (101137979,73735205490304,0), (101454239,141333376405579,1), (101520180,274163039918483,0),
  (101988479,273666356910304,1), (103138560,294400869680633,0), (103613879,96827307398179,0), (103746179,289846060325179,0), (103761000,56654441211083,0), (106368239,74318967068704,1),
  (106540560,100292955680633,0), (106652700,28981931721458,0), (107175060,272048611627508,0), (107235659,25193091194629,1), (108086159,281172902782129,0), (108279360,182929008179633,0),
  (108865260,151678981997258,1), (108901800,211413715505708,1), (109642979,181404439037179,1), (109715760,229261488874133,0), (109942560,144391847392508,0), (109959239,220978279868704,0),
  (111427679,280442032567054,1), (111566700,100464866995208,1), (111681360,297088725100883,0), (112278179,200129883149554,1), (113952179,96769344618304,1), (113967000,160926786262958,1),
  (113979060,164076084465008,0), (114802679,16457195200804,1), (115083360,299151121687133,1), (115978680,135800492470358,1), (116519760,191349786921008,1), (116746560,260613960900008,0),
  (116858700,35169121480208,1), (117613739,58655536786204,1), (117953939,194676657521704,0), (118231560,145635832635008,0), (118672139,243625551140329,1), (119848979,58388548539679,1),
  (121474379,315926615325679,0), (121606679,284750727582679,1), (122782680,223998275894108,0), (124401060,34053630028133,1), (125476139,287724442852204,1), (126139860,130701847569008,1),
  (126326639,165375798309079,1), (126725760,29390996177258,0), (127177139,15002823682204,1), (127647659,17368115911504,1), (127819739,271931607293704,0), (128159939,113697262149829,1),
  (128576700,278922830428958,0), (129541860,286898059615883,1), (129979379,129340382993179,0), (131205060,248360898828758,1), (131317200,247110700078958,1), (131812679,105686176917679,1),
  (132690060,133382770563758,0), (132733739,288990188208079,1), (132943860,92790145615883,0), (133566300,163311348067583,1), (133794360,268457807785883,1), (133981139,73113880435954,1),
  (134719200,305221756832708,0), (135474239,193681854462454,1), (135814439,161556994695454,0), (136324739,43308879835579,1), (136664939,179330000571079,1), (137175239,103118380836829,0),
  (137196360,256508039330258,1), (137241180,99647893487858,0), (137709479,319524351592804,0), (137782260,183221518022258,1), (137818800,256968416572583,1), (138484379,40839305953804,0),
  (138859560,217970878543133,0), (139494179,96282149159554,1), (140185379,300579958375054,1), (141184260,17137934106008,0), (141220800,20824007446958,1), (141493680,193304961992858,0),
  (142089239,120176961751204,1), (142373700,120697921086458,1), (142884000,304566642622958,0), (144586260,145309816069133,1), (144622800,261093209745083,0), (144657659,316779573256504,1),
  (144895680,279440348830358,1), (145775700,108748152630833,0), (146286000,222556048957958,1), (147064979,150711125135929,1), (147148679,284263532123929,0), (147287700,248229516527708,0),
  (147402360,108561413628383,0), (147999179,274012207915804,1), (148838760,309027709783508,0), (148875300,18458317245083,1), (149688000,280667105711708,1), (150538500,302200952421083,0),
  (150550560,277325920539383,0), (150594239,185809700172454,0), (150689700,250291913113958,0), (152240760,255041446202258,1), (152312159,238529820425254,0), (153162659,88156845798379,1),
  (153940500,94080873379208,0), (153952560,195315326874383,1), (154091700,238342144658333,1), (155035739,27962222884954,1), (155101680,89457228002858,0), (155569979,216343863557179,0),
  (155642760,74945697244133,1), (156344879,49756138253179,1), (157327679,246535732013929,1), (157354560,253426383628133,0), (157354679,105198981458929,0), (158045879,267460295548804,1),
  (159044760,161081084081633,1), (161197139,123399961906579,0), (161905680,261728001677858,1), (162518159,241623415304629,1), (163030439,57709260705454,0), (163224479,110069780642179,0),
  (163540739,9521971054954,1), (164146500,30207237928583,1), (165009060,68902547881883,0), (165262860,210468068478383,1), (166710179,258665550965179,1), (166753739,257265676013704,0),
  (170101260,272875110801008,1), (170440200,74657950234583,0), (170684939,245690643669829,1), (171023159,223183163474629,0), (171178560,279600141238133,1), (171195239,239539849144954,1),
  (173514179,92581967048929,1), (173539800,250599250644458,1), (174205379,44660805510679,0), (174280979,200997206606554,0), (174364679,26281982673304,1), (176038679,231189075063304,1),
  (176109239,88452449556829,1), (176905260,262987738931633,1), (176959739,64188960306829,0), (177810239,306156606852454,0), (177982560,171627614075633,0), (178094700,170377415325833,1),
  (178677659,130921245601504,0), (178756200,204251942262083,0), (179528159,176718581560879,0), (181084979,118986612941554,1), (181157760,48377176515383,1), (181401239,116523958647454,1),
  (181935479,94723123691554,1), (182019060,149275356022508,0), (183008700,59702205055208,1), (183560879,198127375016929,1), (184614239,252170343271204,0), (186244679,318355660193929,1),
  (186271560,228920259485633,1), (186525360,174315469495883,1), (187420680,24977005320983,0), (187562639,1779222040954,1), (187961760,262684445316008,0), (188033159,284387815107754,0),
  (188413139,243746868586579,0), (189263639,261519874462204,1), (189661500,227833357869833,0), (189734159,207836506524004,0), (189906239,224193192194329,0), (191290979,248189693197804,0),
  (191363760,68576531316008,0), (192141479,167877543780304,1), (192553200,32014867877708,0), (194179860,31828128875258,0), (195075180,120696470412233,0), (196465500,203933820958583,0)
])

set_option maxRecDepth 4096 in
private def orb166 : Orbit := (580103632733625, 159044786138993, [
  (5613300,453700599590993,1), (30101101,30838266061111,1), (49397040,547622140128818,1), (80831520,109321617618968,1), (98957581,375831114311161,1), (102325561,33293731173211,1),
  (131140501,196582161127861,0), (177169561,156066986778211,1), (181870920,192193565152343,0), (232202568,289610768234633,1), (251475840,133262402461943,0), (284196481,99591289199911,0),
  (334528129,247364032966741,0), (353637900,159044786138993,1)
])

set_option maxRecDepth 4096 in
private def orb167 : Orbit := (580103632733625, 411856249096801, [
  (1696259,408957269604638,1), (1978020,431675360358751,0), (40041540,13457034658576,0), (90373188,288307377023356,1), (120698219,158499828170438,0), (141080940,179200929725326,0),
  (168399000,107992441474426,0), (176670839,46951555935038,1), (203775059,574701164671388,0), (221737619,241371775703813,0), (225280440,317320842280951,0), (254294759,326085322071263,0),
  (304626407,219281588834153,1), (353637900,411856249096801,1)
])

set_option maxRecDepth 4096 in
private def orb168 : Orbit := (580103632733625, 555552801151603, [
  (4242899,171783813437864,0), (7304699,285336943127864,1), (9039719,453934224530414,1), (10094339,190944690898589,0), (11698020,65984565720328,1), (12101519,390934074692789,1),
  (12854700,450519622401103,0), (13228920,305647180787203,0), (14759820,469644104627953,1), (15163319,504487204382789,0), (15202080,96656042481253,1), (16490099,272889773142614,1),
  (16732980,210209172171253,0), (20509200,286850255665228,1), (21602819,397809307682414,0), (22856580,210427543574503,0), (35065019,107597178975914,0), (41188619,132928261752914,0),
  (45003600,514720814956603,1), (45305039,109601343187964,1), (45377820,369848373342703,1), (45577199,191437239730364,0), (50374019,498809547898289,1), (50689919,392022465496289,0),
  (51127200,111388833153853,1), (61236000,532514618108728,0), (62144939,330593203276964,1), (64297800,53407759378228,0), (67213919,139697775253664,0), (70275719,51475728340664,1),
  (70591619,297795204993914,0), (71330339,116370856688714,0), (71403120,307721709118078,1), (71602499,475647621060239,1), (74392139,28148809775714,0), (77453939,494808498520964,0),
  (77526720,408827668822828,0), (80214300,478143604912228,1), (80787899,311869068622739,0), (82561680,124280024992378,1), (82838819,575454444226289,1), (87154380,565827002363878,0),
  (88962419,121569482571164,1), (91854000,331831298521978,0), (99508500,193383828861478,1), (103479239,425912320795589,0), (105486419,171907557233039,0), (105802319,342561342660164,1),
  (106541039,388134068033339,0), (106813199,217750993821989,1), (108144720,485585217065203,1), (109602839,148580638668089,1), (110832300,277460285325478,0), (111648780,491034796750753,1),
  (114987719,355336069750289,1), (116955900,302900553804103,1), (117772380,541696962304753,1), (119303280,327365430014878,0), (124002900,169035417399103,0), (125533800,55591473410728,0),
  (127064700,320475985552978,0), (128595600,560138600619853,0), (131511719,77789482432289,1), (132566339,218350302006464,1), (135628139,54462563867339,0), (135900299,262407945786614,1),
  (137231820,549677223919078,0), (137951219,21555379882664,1), (140293620,297567438866953,1), (141450300,354217833567853,1), (141751739,332012617398089,1), (143355420,549895595322328,0),
  (143758919,481558207041539,1), (143797680,555235989306253,1), (144074819,21664565584289,1), (144512100,1220460214228,0), (146859480,378791895480253,1), (148390380,315791745642628,0),
  (156151800,132349021653103,0), (161925599,496174532965739,1), (162275400,283898775508603,0), (164987399,256621103600489,0), (167777039,36119365994339,1), (169380720,159884269117828,0),
  (169784219,135221161487039,1), (170100119,406762535215664,1), (171110999,105398906849864,0), (173161919,66321517548914,1), (173973420,21327613755703,1), (176661000,418528211824978,0),
  (178969619,324549168104789,1), (182070180,39551920531378,1), (182347319,79096244639039,1), (186769800,562213128950728,0), (197136299,440053082330489,1), (200198099,326609138342114,1),
  (202249019,60534675362789,0), (202987739,358326371489714,0), (205310819,325419187505039,1), (207279000,470063862991978,0), (207653220,325191421378078,0), (211118519,205318381930289,0),
  (211871700,28844442725353,0), (214219080,406415877991378,0), (214496219,111196840916789,1), (215749980,343415728153753,1), (220449600,285973303839478,1), (225042300,500523207532603,1),
  (225951239,276764652375839,0), (226223399,257712960616739,0), (226573200,387079263544228,1), (229013039,163320708387464,1), (231020219,363310092181664,1), (232346999,560484911222864,1),
  (235136639,339983173616714,1), (235209420,351395989768078,0), (236740320,187508251628953,1), (238271220,301061381318953,0), (238470599,409262714472239,0), (239802120,86729849029078,1),
  (241775280,155179578552253,1), (242489700,105601990967728,0), (243267419,464416051886414,1), (243306180,41735634563878,0), (244837080,306620146706128,0), (245551500,332708250347728,1),
  (254129400,9733478728228,0), (258100139,56646277899839,1), (258372299,466366836422114,1), (260253000,110839438432978,1), (264296520,314600408320453,0), (265827420,554263023387328,1),
  (267285539,245974284517589,1), (267358320,138156314494453,1), (269292719,471185565387164,0), (270619499,290031928297739,0), (271576800,169693997821603,0), (271951020,24821556207703,1),
  (273107700,535466098265353,0), (273681299,227031778460114,0), (274638600,497687845503103,1), (275455080,459043386174628,1), (275732219,213176286234539,1), (286278300,527928818640478,0),
  (287187239,303078406467464,0), (290871000,187596986675353,1), (295318019,150070416908039,0), (298695719,55948875894539,1), (299434439,126743498343089,0), (299706599,284245086111614,0),
  (301757519,547830461715164,1), (302496239,63743348505464,0), (302569020,379019972279203,0), (305830199,133022889360989,0), (306073080,510579037341628,1), (309134880,182803561063378,0),
  (309849300,133225973478853,1), (310665780,69359617075003,1), (314004719,144498479912414,0), (322397939,398288338284464,1), (333906419,327712087239164,0), (334645139,549838092139964,1),
  (334717920,165780297005578,1), (334917299,354233120853239,0), (336248820,102780147167953,1), (337979099,13792103186489,0), (339752880,234339212230378,0), (344345580,373223424697378,1),
  (349045200,88783926704728,1), (353637900,555552801151603,1)
])

set_option maxRecDepth 4096 in
private def orb169 : Orbit := (580103632733625, 69646827463468, [
  (16261679,360599791108184,1), (19323479,20158773441434,0), (22385279,537262256337434,0), (30618000,474289037685718,1), (35210700,335732382323593,1), (45348779,253925360620559,1),
  (57595979,279365629099184,0), (62766900,361936950713593,1), (65828700,311602342264468,0), (67359600,97270809974593,1), (68890500,59492557212343,1), (89744879,261022431226184,1),
  (95868479,336797308153934,0), (99508500,35362517153218,0), (102570300,363356364834718,1), (104101200,275134317921718,0), (109646579,15463788271559,1), (112708379,557789168242934,1),
  (118831979,3016618286309,0), (127064700,288564159221593,0), (128017379,368897904431684,1), (128595600,452561083062343,0), (136250100,87116539723468,0), (147919079,501667717607684,1),
  (150980879,388223773619309,1), (154042679,47782755952559,1), (157104479,564886238848559,1), (160744500,12324334110343,1), (173944379,205774466203934,1), (189253379,470877349749434,1),
  (195955200,480185065573468,1), (206093279,111765577104809,0), (212216879,313649939409434,0), (215278679,225427892496434,0), (224464079,288646413737309,0), (228104100,39948316621468,1),
  (231165900,140945090624593,1), (247427579,5309518020434,0), (258722100,419368629768343,1), (261783900,343812124243843,1), (263314800,507809048084593,0), (285700079,415847756130434,0),
  (287809200,4244592190093,0), (293932800,408013316799343,0), (314787179,309173325642809,0), (323019900,219886352899468,0), (326081700,446992612279468,1), (329143500,371436106754968,0),
  (337750679,555496268508809,0), (353637900,69646827463468,1)
])

set_option maxRecDepth 4096 in
private def orb170 : Orbit := (580103632733625, 120022279444576, [
  (1496880,354519197650126,0), (14157299,556957968225413,0), (22176299,314919264318413,0), (60997860,104061756215926,1), (62975880,123880867477876,0), (64676999,308342125625288,0),
  (91781219,255988101628013,1), (115196699,59726283025163,1), (147175380,262000780033501,0), (197507028,465334487833906,1), (224255099,480663159385163,1), (231374880,400120692589126,0),
  (254095380,188775302583376,0), (286278300,9526349400076,1), (311822579,88402607727188,0), (344379719,173116154094638,1), (353637900,120022279444576,0)
])

set_option maxRecDepth 4096 in
private def orb171 : Orbit := (580103632733625, 200347276052678, [
  (12825421,33983669267056,0), (63157069,473638909664611,0), (113488717,163113729358816,0), (113864821,199727564333806,0), (151559100,34603380985928,0), (198064321,337847476889431,0),
  (202078800,366091171119428,1), (252410448,546686041699643,0), (252598500,117475328519303,0), (265423921,448343406933931,0), (282263821,475967389445056,0), (303118200,448963118652803,1),
  (353449848,49454356499393,0), (353637900,200347276052678,1)
])

set_option maxRecDepth 4096 in
private def orb172 : Orbit := (580103632733625, 106245470248426, [
  (18817920,153688564021501,1), (28844219,291488012749688,0), (34297139,428555583114413,0), (84628787,342715504589303,1), (92835839,518004669340913,1), (101039400,271989365315176,1),
  (111921059,127585716517013,1), (162252707,538977323192153,0), (162440759,459073506650513,0), (180403319,125744117682938,1), (204056820,457552371643876,1), (225280440,11710063432576,1),
  (242120340,39334045943701,0), (286895639,345683635581038,0), (294136920,356702911682626,1), (313999859,293329611583763,0), (326319840,177453958499326,1), (353637900,106245470248426,0)
])

set_option maxRecDepth 4096 in
private def orb173 : Orbit := (580103632733625, 542118582156779, [
  (129481,257302825482958,0), (4722181,471852729176083,1), (9491580,16411265972729,1), (11968441,12231878662258,0), (12553380,533514748868729,0), (14832720,462233470150079,1),
  (15370441,385076786222383,1), (18092041,264669220819258,0), (18432241,334742177773258,0), (18676980,29185993062854,1), (19622941,226890968057008,0), (19901700,69562865523779,1),
  (21494041,82632392721133,0), (27079920,285898562025704,0), (29087100,359778460443029,1), (29216581,245729141110708,0), (30141720,222898412188079,0), (30747481,81841402971583,1),
  (31774680,7700673331979,0), (33809281,561166633105333,1), (34965961,88157189223358,1), (36496861,580038775043983,1), (38027761,340485345678733,0), (39558661,227041401690358,0),
  (40960080,197028679949729,0), (41089561,491925913832608,1), (41640480,275508935928854,0), (44117341,152098762443883,0), (50043420,557443401967079,1), (50581141,525052855705633,1),
  (50825880,61286589340604,1), (51771841,568533028441633,1), (53642941,424274453105758,1), (62896381,549592948733083,0), (65958181,499258340283958,1), (66985380,531682855430354,0),
  (69019981,247148555231833,1), (70727580,194056402516604,1), (73238461,530905209312733,0), (73789380,80612458528229,0), (76068720,185884459337204,0), (79130520,349881383177954,1),
  (80858941,556959344069383,1), (81137700,575092664047529,1), (81199141,475700918571133,1), (85791841,362366160284383,1), (88315920,463543698569579,0), (96576181,273353123621833,0),
  (102196080,72011051589104,1), (111381480,337004749432979,0), (113348041,35464169619133,0), (115123680,579481929252854,0), (120464820,243425324093579,0), (125663281,236557542174208,1),
  (128595600,292192511137154,0), (128725081,60113448348208,0), (131657400,77860978847279,0), (131786881,413329193105083,0), (132943561,91651131675358,0), (134344980,255443030319104,0),
  (135025380,6038624318354,1), (143530380,318661551559979,0), (145496941,99665362174633,1), (146490120,73641558066704,1), (146687641,67479843684508,0), (147272580,561138731379854,1),
  (148218541,4479693846883,0), (151559100,210630792023279,0), (154620900,97186848034904,0), (157682700,336849463101779,0), (160370280,539653411648979,0), (160744500,273849313264154,1),
  (163432080,73102908605354,1), (165092461,281961809607733,0), (169685161,143405154245608,0), (170236080,277801835662979,1), (171216061,55183107332608,0), (172617480,60655738620104,0),
  (173297880,38248406297729,1), (175679280,224652662460854,1), (177305641,547787745132883,1), (177645841,138644657654758,1), (180707641,63088152130258,0), (182238541,227085075971008,1),
  (186769800,331062620915654,0), (188430181,352294385896708,1), (190886220,307735702350704,1), (194553781,503844139752208,1), (195710461,232609872473233,1), (202384980,309902431940729,1),
  (204766380,445862893953104,1), (204861841,447882828146008,1), (205446780,221680385027729,0), (207923641,120107351867758,0), (208263841,215402205897133,0), (213849720,377505365689079,1),
  (214387441,366951959752633,0), (215856900,22613013825029,0), (223640881,416604764153833,0), (225042300,60609637990529,0), (227729880,263413586537729,1), (232452061,309585792118858,0),
  (233982961,423138921808858,0), (236813220,220277955349079,0), (238541641,171643003034758,1), (239875020,132055908436079,1), (239977080,364519546242479,0), (241943641,519266013519508,1),
  (243474541,279712584154258,1), (243719280,26893093328729,0), (244665241,575411727644008,1), (244944000,218601348241904,0), (246536341,431153152308133,0), (248005800,332154477931904,0),
  (252122220,308827559366954,0), (252727981,505918668083083,1), (257320681,140364939042583,1), (260253000,483704231787404,1), (263070061,260233854984358,1), (263620980,411881877258479,1),
  (266682780,247994139119354,0), (270690541,513285063419383,0), (275085720,252487737328454,0), (275868180,412100248661729,1), (278147520,517372249470704,0), (288965880,390614928930854,0),
  (292531381,330784802676583,0), (294062281,15565682085208,1), (301893480,343204070936354,0), (302839441,451376770598008,0), (304710541,307118195262133,1), (304955280,305425818174104,1),
  (306241441,92786662972258,1), (307772341,55008410210008,1), (310296420,322475772070079,1), (318427200,18136400058404,0), (318556681,167770550150458,0), (322775161,552414792532858,1),
  (324176580,309271581220229,0), (327367861,464301931321483,0), (328898761,123860913654733,1), (330300180,309380766921854,1), (331960561,224857687657858,0), (334988341,61583815796758,0),
  (336519241,175136945486758,0), (340165980,249304367538854,1), (342445320,556351544950829,0), (342983041,270650170919383,1), (345507120,241132424359454,0), (347514300,264568528626029,0),
  (351630720,241241610061079,0), (353637900,542118582156779,0)
])

set_option maxRecDepth 4096 in
private def orb174 : Orbit := (580103632733625, 256940871985306, [
  (31570679,145317682433678,0), (81902327,291519057002018,0), (82090379,476805472567178,1), (132422027,42903214401893,0), (182753675,534901161109433,1), (233085323,89911124289923,0),
  (269438400,118820959429681,1), (319770048,248934735720361,0), (353637900,256940871985306,0)
])

set_option maxRecDepth 4096 in
private def orb175 : Orbit := (580103632733625, 35410176665618, [
  (44491561,507426574607461,0), (70686961,550397214069211,0), (101039400,118282124198993,0), (144823140,212203664736818,1), (176257620,354006774960593,0), (183701401,271701923845861,0),
  (196465500,486601891013993,1), (239085961,246533406446836,1), (289417609,165016176801166,1), (297504900,569473838547368,1), (303118200,284026019265743,0), (313929961,369306662051836,0),
  (319917481,147087069406786,0), (327816720,188262879893843,1), (330769861,396930644562961,1), (336757381,174711051917911,1), (353637900,35410176665618,0)
])

set_option maxRecDepth 4096 in
private def orb176 : Orbit := (580103632733625, 572617717524361, [
  (50331648,471992990094316,1), (55384560,547449200125336,0), (68856480,337506933040786,1), (88186439,71354109640568,1), (138518087,347617491984608,0), (153055980,475626845596411,0),
  (203387628,568369995744241,1), (220660319,296029167397718,1), (240868199,428624283451118,0), (271180019,47413324797593,0), (321511667,323676707141633,0), (353637900,572617717524361,0)
])

set_option maxRecDepth 4096 in
private def orb177 : Orbit := (580103632733625, 407180397421306, [
  (50331648,78714226886986,0), (100663296,187789697926066,1), (117301079,180693849760178,1), (167632727,556185197741018,0), (217964375,550623902143433,1), (268296023,529820316137048,1),
  (318627671,348578991858488,0), (353637900,407180397421306,1)
])

set_option maxRecDepth 4096 in
private def orb178 : Orbit := (580103632733625, 235103731660306, [
  (50331648,323945312736736,0), (79028579,204277961311178,0), (129360227,345893536411268,0), (179691875,395361834432683,1), (230023523,463981338057173,0), (280355171,500565488520488,1),
  (330686819,102920250056378,1), (353637900,235103731660306,0)
])

set_option maxRecDepth 4096 in
private def orb179 : Orbit := (580103632733625, 27506888987086, [
  (16839900,55130871498211,1), (18615539,514444244928368,0), (24228839,228996425646743,1), (48927359,133233286274843,0), (99259007,235236288825383,0), (118532279,74302123584443,1),
  (119654939,17212559728118,1), (169986587,119215562278658,1), (175883400,316024039658836,1), (181870920,93804447013786,0), (185238900,331370696609461,1), (197213940,467035144052986,0),
  (200486459,547593023941718,0), (250818107,69492393758633,0), (260082900,454143952214461,1), (271214039,431572297394993,0), (282910320,259548342080536,1), (298253340,52675406386111,1),
  (320611079,240046018651193,1), (327347039,477612268246868,1), (353637900,27506888987086,0)
])

set_option maxRecDepth 4096 in
private def orb180 : Orbit := (580103632733625, 58659637834306, [
  (50331648,92471625291736,1), (100663296,355171378517191,0), (150994944,125123661837046,1), (168399000,334899462945556,1), (181598879,556729406156678,0), (231930527,297087527784893,0),
  (282262175,202103142556433,1), (282638279,59497720956428,0), (332969927,379959475318268,1), (353637900,58659637834306,0)
])

set_option maxRecDepth 4096 in
private def orb181 : Orbit := (580103632733625, 540182285094961, [
  (21330540,111089756755486,0), (35319359,503372814783593,1), (54404579,112953861959693,0), (104736227,508448030478233,0), (104924279,444441652093193,1), (105530040,249209669311111,1),
  (107026920,483706587516661,1), (155443979,195825809493068,0), (156566639,138736245636743,1), (185238900,263942459983711,1), (212699639,184776216488618,1), (261954000,389785046978836,0),
  (290768940,553073476933486,1), (313739039,267648164021993,0), (353637900,540182285094961,1)
])

set_option maxRecDepth 4096 in
private def orb182 : Orbit := (580103632733625, 577321621510388, [
  (4427341,256484995684426,1), (17962560,243992232542813,1), (68294208,304570179896828,1), (107444761,442048002013126,1), (124454880,463931750440913,1), (128668381,576309326535451,1),
  (145508281,23829676312951,0), (151559100,411577726443638,0), (197524861,341198542051876,0), (220041360,409736127609563,0), (229707781,161949588868576,1), (257025841,90741100617676,0),
  (284032980,56149151467163,0), (303118200,245833831376888,1), (353449848,306411778730903,0), (353637900,577321621510388,0)
])

set_option maxRecDepth 4096 in
private def orb183 : Orbit := (580103632733625, 183969420808928, [
  (41912521,204859292310181,0), (92244169,126319192795486,1), (109272121,315355222354681,1), (159603769,236815122839986,1), (209935417,389455688827441,0), (252598500,101097473275553,1),
  (302930148,540790013811893,0), (353261796,349503839750183,0), (353637900,183969420808928,0)
])

set_option maxRecDepth 4096 in
private def orb184 : Orbit := (580103632733625, 534927668322556, [
  (16839900,562551650833681,1), (39225179,509561183054678,0), (89556827,137567217710768,0), (139888475,512627277977933,1), (140264579,12329497854428,1), (185238900,258687843211306,0),
  (235570548,113653651406986,0), (241303979,95201445387803,1), (291635627,303311112777518,1), (341967275,98267540311058,0), (353637900,534927668322556,1)
])

set_option maxRecDepth 4096 in
private def orb185 : Orbit := (580103632733625, 300942523970843, [
  (50331648,93404062414508,0), (69604920,242011361280443,1), (119936568,34472899724108,1), (136039381,273339709370236,0), (177380280,562449558409493,0), (204895861,38228924886661,1),
  (220238881,411459621925861,0), (221164020,76267466213693,1), (222286680,19177902357368,0), (237078781,439083604436986,1), (271683720,407755256347193,0), (283107841,398568430087336,1),
  (292463341,413915087037961,1), (342794989,364498453670041,0), (353637900,300942523970843,1)
])

set_option maxRecDepth 4096 in
private def orb186 : Orbit := (580103632733625, 459197250445688, [
  (15790021,121878436372201,1), (43108081,50669948121301,0), (50519700,210581407845563,1), (100851348,312431550413828,0), (127307581,188789860676926,0), (144147481,216413843188051,0),
  (157012020,430520925743663,1), (202078800,44837512778813,1), (230325001,374352867005626,1), (266070420,271354169370038,1), (303118200,127709460312188,1), (308571120,264777030676913,0),
  (312546481,492653668299301,0), (331364401,540096762072376,1), (335675340,212423006679638,0), (337245001,301127389555501,1), (353637900,459197250445688,0)
])

set_option maxRecDepth 4096 in
private def orb187 : Orbit := (580103632733625, 95551418239786, [
  (12798119,298584112815743,1), (63129767,462495408187658,0), (112714859,438545624205443,0), (163046507,22353286843733,0), (164357219,132840217748993,1), (168399000,371791243351036,1),
  (169970519,427496031200993,0), (171766980,29253860213086,1), (222098628,523254463832791,1), (245188739,83117049228968,0), (246610980,152027115818086,0), (263450880,179651098329211,0),
  (272806380,194997755279836,0), (284781420,330662202723361,1), (321529619,261752136134243,1), (346228139,165988996762343,1), (353637900,95551418239786,1)
])

set_option maxRecDepth 4096 in
private def orb188 : Orbit := (580103632733625, 506177004911086, [
  (10961039,528529200437993,1), (11975040,61737819620986,1), (60358079,337002921694193,1), (80831520,406730667871036,1), (84199500,64193284733086,0), (91792559,478806031917968,1),
  (101039400,91817267244211,1), (151371048,303791203566541,1), (162520139,362785305371243,0), (192831959,561677979451343,1), (243163607,475663203803633,0), (243351659,313062136851218,0),
  (266070420,130490842759786,0), (282910320,158114825270911,0), (314079239,197041410304493,0), (353637900,506177004911086,1)
])

set_option maxRecDepth 4096 in
private def orb189 : Orbit := (580103632733625, 362997554036626, [
  (14618999,44509955673938,1), (20071919,181577526038663,1), (70403567,127838043791303,1), (70591619,513065316172163,1), (84199500,501117466592251,0), (90080100,262148094075376,0),
  (97695839,460711292174888,0), (105423120,55275158380951,0), (155754768,414962790908356,0), (171631019,15833630971913,1), (179650019,353898559798538,0), (206462520,221019053447701,1),
  (252598500,197253658969876,0), (258479100,538387919186626,1), (280689419,436770507331913,1), (299774639,46351554508013,1), (317980080,287930477752426,0), (353637900,362997554036626,0)
])

set_option maxRecDepth 4096 in
private def orb190 : Orbit := (580103632733625, 548694474010453, [
  (6901319,358233264718214,1), (8213400,162610366851703,1), (8432219,214872438484589,0), (9963119,550727656683089,1), (11445419,533623629868214,0), (13126979,109843072568114,0),
  (14657879,496142084917364,1), (20917559,532656209889689,0), (22210319,412716929829089,1), (22448459,364073486580689,1), (22555260,3362847721003,0), (23522400,271577697073453,0),
  (23741219,496353177273839,0), (24052140,492000405028903,0), (26584200,152128539495703,1), (26754419,8003662245464,0), (28285319,91639909690214,1), (28435979,567877090884989,1),
  (32148900,202466614157578,1), (36226559,208811418869939,1), (37757459,90672489711689,0), (37864260,187995869168878,1), (40362300,547817522184703,1), (40892040,188136597406528,0),
  (41893200,134986384340578,0), (42112019,491112263595839,0), (43594319,146123574801089,0), (43744979,294476094015989,1), (45275879,125893370706989,0), (51535559,61519907377814,1),
  (55671300,505453469954203,1), (55890119,108853122206714,1), (56201040,372769618854403,0), (56235060,555842497943503,1), (57372419,520521345673214,1), (57421019,192489369651464,1),
  (58903319,124941548685839,0), (62115779,264013283262614,0), (63646679,524202810234989,1), (66844559,166447366639439,0), (69906359,485051243981189,0), (70980300,412645623572953,1),
  (71544060,160371886657753,0), (74042100,520193539673578,0), (74260919,330609282207089,0), (74571840,160512614895403,1), (76102740,226897521483403,1), (76545000,286430418707203,1),
  (78075900,529368604822828,0), (85215359,337759732489064,0), (86746259,43067523803189,1), (86853060,143229731502628,0), (88349940,51763656076903,1), (88383960,436611711769003,1),
  (91052219,216657538050839,1), (94264679,128732198949239,0), (95795579,540253108373864,1), (96446700,165780218411578,1), (103348019,179387085456464,0), (104830319,288392544018464,1),
  (105189840,328003481188153,1), (105223860,132747904146628,1), (108042779,99579616615364,0), (108693900,495084294512578,1), (109573679,384991040663114,1), (111755700,501744622311703,1),
  (123030900,450205504931953,1), (125533800,191220486890203,0), (135496919,69327898218464,0), (137338740,133107003787528,0), (137372760,391845574102753,1), (138558719,60047113580339,1),
  (140842800,476741096639578,0), (141722579,375819441726614,1), (143253479,81127233040739,1), (149513159,521191711219064,1), (151044059,276943296683939,1), (153648900,441143091697078,1),
  (155350019,122648648951714,0), (155709540,576619323788278,0), (159213600,163596504379078,1), (169128119,547490213974589,0), (169176719,345567723329714,0), (170659019,429351284816339,0),
  (176053500,439836329490328,0), (180131159,277052482385564,1), (182954819,392080832221964,0), (184485719,223498108912964,0), (186327540,63118969045903,1), (186361560,473188921813378,0),
  (187858440,381722846387653,1), (191362500,145253306506078,0), (198501959,498808642385939,0), (199575900,162719552553328,1), (201106800,506545326970453,1), (216415800,438959377664578,0),
  (216586019,63142441566089,0), (216979560,338017023201628,0), (218476440,246550947775903,0), (224391179,453122918477114,1), (229119959,532110281381564,0), (230650859,111308587318814,1),
  (230757660,481487035136878,0), (232288560,421762456348003,0), (233425919,201262354121714,0), (233785440,330296380922278,0), (236638379,315112191623114,1), (238169279,398748439067864,0),
  (244428959,485706358190939,1), (249094440,86157152088778,1), (250265819,339382266677339,1), (250625340,26432573299903,1), (250659360,310393040690503,0), (252156240,218926965264778,0),
  (255660300,512117263966078,1), (262799759,228246473759189,0), (262906560,210924866510128,0), (265574819,141646961034464,0), (265934340,362396977200028,0), (266935500,107471587531078,0),
  (271849079,94884631445489,0), (279639659,366366386314814,1), (279746460,487164691621378,1), (281243340,395698616195653,1), (281277360,149999245003378,0), (282774240,58533169577653,0),
  (282808260,90274666214503,0), (283775400,383711412642328,0), (285476519,68710912348964,1), (288688979,233004544001114,1), (294948659,319962463124189,1), (295055460,419578742315503,0),
  (296586360,183300883999003,1), (297723719,561247612379339,0), (298083240,91834808573278,1), (298117260,426239070114628,0), (299084400,89128389658078,1), (301145040,275048415900028,0),
  (301587300,561578386802203,1), (304649100,467351126299828,1), (310257659,71783363330564,0), (311550419,380616333551339,1), (311788559,458082375679814,0), (311895360,115714934693128,1),
  (313081319,136367919016214,1), (314563619,119263892201339,1), (314612219,169560372310214,0), (315924300,365368214769328,1), (317776079,81782347250489,0), (319306979,266306182996739,0),
  (319958100,576318456521578,0), (324035759,118296472222814,0), (327097559,209903275886189,0), (327204360,401235544442503,1), (329702400,483616329629203,0), (330232140,300488684378653,1),
  (331763040,64210826062153,0), (332764200,61504407146953,1), (332934419,114022978523339,0), (335267100,533954404291078,0), (336146879,404426095552364,1), (343937459,348023188441814,0),
  (345541140,5905661394403,1), (345575160,88090952182003,0), (346712519,311867469867839,0), (348073200,271359325670203,0), (349924979,551826792746114,0), (350576100,441146557909828,0),
  (352986779,542546008107989,0), (353637900,548694474010453,1)
])

set_option maxRecDepth 4096 in
private def orb191 : Orbit := (580103632733625, 20621883570058, [
  (1530900,339225760911808,0), (3061800,506498255801308,1), (4014479,403087998782354,1), (18370800,35361953289433,1), (19323479,381905972667104,0), (22385279,44740526049104,0),
  (23916179,481483332549104,0), (37694279,99224191159979,0), (52050600,7737970778308,0), (54534179,237344103715604,1), (67359600,545477551281433,0), (68890500,283977795889558,0),
  (83621279,363562774794104,1), (85152179,169758154409729,1), (88213979,513583928826854,1), (96446700,16036084101808,1), (97977600,536415138046558,1), (101992079,307878066965354,1),
  (103522979,492401902711604,0), (113286600,292275909213058,1), (130126500,568515734324308,0), (133188300,121181914766683,1), (134140979,197818879727354,1), (145435500,21713740586308,1),
  (146966400,264651926701933,1), (150980879,335938792282979,1), (167820779,474058704838604,0), (184660679,32074984660604,0), (194424300,506607441502933,0), (196907879,196727022711104,1),
  (197486100,513267769302058,0), (212216879,49435511218979,1), (215278679,216708006108479,0), (228104100,478983458991808,0), (229635000,242705600675308,0), (230587679,472966847822354,0),
  (241882200,118015529419558,1), (243413100,184400436007558,1), (261205679,430602795591854,0), (264267479,169103040199979,1), (275562000,90391546908433,0), (277092900,156776453496433,0),
  (294885479,126738987969479,0), (309241800,62767564397308,0), (310194479,509107315060229,0), (321489000,366849743422933,1), (339859800,230258430690058,1), (340812479,264968086226729,0),
  (342343379,348604333671479,0), (353637900,20621883570058,1)
])

set_option maxRecDepth 4096 in
private def orb192 : Orbit := (580103632733625, 18850345252493, [
  (49397040,407427699242318,1), (50519700,350338135385993,1), (94671061,513055704113461,0), (123486001,96240501334486,1), (151559100,433210082919368,0), (157172400,147762263637743,0),
  (169515061,55725326984836,1), (181870920,51999124265843,0), (192342481,441233349584536,0), (195710461,98695966446586,1), (246042109,97430227495291,1), (279909961,236815879002211,1),
  (330241609,235550140050916,0), (353637900,18850345252493,1)
])

set_option maxRecDepth 4096 in
private def orb193 : Orbit := (580103632733625, 518033785528013, [
  (10998061,463339213830001,1), (16878661,224369841313126,0), (32221681,17496905618701,0), (59539741,526392050101426,1), (109871389,68278777457581,0), (160203037,453550399327261,0),
  (169521660,18960501493688,0), (200620681,293736730729951,1), (225494280,487515861991913,1), (244778641,250152224990176,0), (252598500,435161837994638,0), (270561060,101832449027063,0),
  (320892708,508638256233953,0), (334552680,328349105618288,1), (353637900,518033785528013,1)
])

set_option maxRecDepth 4096 in
private def orb194 : Orbit := (580103632733625, 524038028577818, [
  (9791161,313410861866611,1), (51642360,218332622121368,1), (57255660,512988435573368,0), (82015621,315866326978711,1), (89500021,328143652539211,0), (95487541,105924059894161,0),
  (145819189,416492684783866,0), (182993580,500097243734843,0), (183055021,481610222045461,1), (203201460,52588727054618,1), (252598500,441166081044443,1), (257899021,24279844916836,1),
  (263886541,382163885005411,1), (284032980,2865558534593,1), (296069461,202914931822111,1), (309854160,430116488039993,1), (353637900,524038028577818,1)
])

set_option maxRecDepth 4096 in
private def orb195 : Orbit := (580103632733625, 408018480543428, [
  (50331648,366202076913518,0), (100663296,117593409498683,1), (110803021,293627267731306,0), (127642921,321251250242431,0), (151559100,242274585476678,1), (201890748,200458181846768,1),
  (252222396,531953147165558,0), (302554044,261223490139548,1), (352885692,36417070912613,1), (353637900,408018480543428,1)
])

set_option maxRecDepth 4096 in
private def orb196 : Orbit := (580103632733625, 41765755039763, [
  (15347761,296541590087251,1), (23415480,425607569170538,0), (73747128,514027870438928,1), (73935180,176991726570413,1), (74848741,46084148653051,0), (81954180,515056655397038,1),
  (99547261,434661502642876,1), (116387161,462285485154001,1), (131730181,255412549459576,1), (132473880,266440812796913,1), (169521660,122796103739063,1), (175888141,211828043719801,0),
  (177866161,231647154981751,1), (194706061,259271137492876,0), (200586661,20301764976001,0), (220041360,454283893872563,1), (225494280,11247831503663,1), (233513280,349312760330288,1),
  (260087641,349947956275426,0), (262065661,369767067537376,0), (276013980,342735621637163,0), (278905561,397391050048501,1), (284032980,100696917730163,1), (321080760,537155841405938,0),
  (353637900,41765755039763,0)
])

set_option maxRecDepth 4096 in
private def orb197 : Orbit := (580103632733625, 273720067544678, [
  (50331648,500172932807393,0), (100663296,324937056884558,0), (101039400,356592015078053,1), (116926621,365253087997306,1), (167258269,259198191673111,1), (217589917,77075396478316,0),
  (267921565,429424212265921,0), (302165521,89013262886056,1), (352497169,563061999295486,0), (353637900,273720067544678,0)
])

set_option maxRecDepth 4096 in
private def orb198 : Orbit := (580103632733625, 111152748490538, [
  (50331648,417398524500803,1), (58538700,200601834717038,1), (65415481,421013289939751,0), (115747129,27101209851406,1), (128143620,141670672026638,0), (132775081,531509219984251,1),
  (151559100,525512486157413,0), (159578100,283473782250413,1), (164958001,352260266800951,0), (211093981,328494872323126,0), (227933881,356118854834251,1), (233814481,117149482317376,1),
  (260617500,366345729783788,0), (310949148,9615925527053,1), (353637900,111152748490538,1)
])

set_option maxRecDepth 4096 in
private def orb199 : Orbit := (580103632733625, 307364633718913, [
  (8579639,476853257989994,1), (10824959,263227793237294,0), (13886759,253947008599169,1), (15309000,391110066865288,0), (20105820,452829104470513,1), (21636720,115663657852513,0),
  (21874860,388297928461213,0), (25793759,192633171264419,1), (27324659,578932183613669,1), (30141720,333137312000263,1), (33203520,87578669045638,1), (38476620,391903482963763,0),
  (40728539,492903556128869,1), (47457900,423210663143038,1), (48512520,19992719739763,1), (50519700,555980476319038,0), (50723820,90660132180388,1), (52050600,344924515077913,0),
  (52492860,555788794753963,1), (54023760,269067142286713,0), (54506639,337641488418119,1), (55554660,360673945950088,0), (57942659,208683469403294,1), (58861199,183199526644019,0),
  (59473559,468872996375669,1), (59813759,417398003931794,1), (60392099,39838700410394,1), (62290620,239128422901138,0), (67563720,366899957291638,0), (68284739,157157523631994,1),
  (69815639,190349976925994,0), (72877439,357622471815494,0), (73251659,515386105267919,0), (75701099,321319439199644,0), (78184559,235603810726169,1), (80661420,1649521866763,1),
  (90431759,400255848776669,0), (91010099,375803104310519,1), (99508500,31998294220663,1), (99712620,272891068192513,1), (99950760,318528265122838,0), (100433639,97542130544744,0),
  (101481660,57028509730963,0), (103012560,224301004620463,1), (105400559,329661226803794,1), (108802559,420236832174044,1), (112810320,487744265501263,0), (118083420,35412167158138,0),
  (118804439,571517261298869,0), (120335339,24606081859244,1), (121628099,308217155004644,1), (123771359,349642210201169,0), (126588420,378995306682763,0), (128119320,92273654215513,1),
  (128595600,57438562699288,0), (130126500,401264337116413,0), (135644339,129533541120869,0), (136937099,60038055211019,0), (139420559,529204162395794,0), (142482359,116373024551669,0),
  (146966400,97400529494038,0), (154389359,458609540422919,0), (155920259,163917331737044,1), (156838799,188877183128519,0), (157791359,372631866265544,1), (158737320,184098829282138,1),
  (160268220,351371324171638,1), (163806300,373640354605288,0), (165541320,126036299506888,0), (165779460,474336261341713,1), (167072220,217643103170263,1), (167310360,263280300100588,1),
  (169698359,563536999684544,0), (171569459,192147901479419,0), (172147799,142473259937894,1), (175577220,460338654393388,1), (177584400,315335189937538,0), (181088460,558081694488088,0),
  (185007359,365801694041669,0), (190886220,417974602162888,1), (193948020,323747341660513,0), (194424300,11471382315163,0), (197690220,385133969463013,0), (199459260,446712278830588,1),
  (200990160,235656317589463,0), (201847259,503921606597294,1), (202765799,352328178461144,0), (204296699,32414072699894,1), (208202400,129719497175038,1), (209257020,432714671882263,0),
  (213237360,10078658032213,0), (213720239,384700525818494,0), (214530120,81270161840638,0), (214768260,530457711976963,0), (216782039,47535079200494,1), (220218059,397793104617794,0),
  (222089159,26404006412669,0), (226573200,497566125949663,1), (228546360,43380297027838,0), (230560139,522820438374119,0), (232091039,102018744311369,0), (233383799,335186023306019,0),
  (233996159,343418625208544,0), (234914699,217047094147769,0), (238929059,164523918968294,0), (241405920,86486812029388,1), (244944000,260087224915288,0), (245869139,476416515183494,0),
  (247400039,80836718196119,1), (251176259,26513192114294,1), (252366959,338177711530544,1), (255184020,381288206416888,1), (256714920,573782598381763,0), (258245820,362726637140638,1),
  (258722100,378335339775163,1), (263518920,162613509551263,1), (266145059,536022202875044,1), (267063599,31322215683644,0), (268594499,493286919259019,1), (274031100,361193184620038,0),
  (275562000,74471532152788,0), (275766120,138811026597013,0), (277535160,528273997944463,0), (280596960,534934325743588,1), (281454059,514840176759794,0), (282372599,464134336925144,0),
  (287332920,413388802694638,1), (294375060,224410190322088,1), (296388839,310672620116744,0), (299824859,232158395252669,1), (305703720,49800416283388,0), (306180000,166296707219413,0),
  (307915020,170911622874763,1), (309445920,111187044085888,1), (310976820,303681436050763,0), (312990599,371326490543894,1), (313602959,26452533391169,0), (316052399,160270529302769,0),
  (316664759,370278307808294,0), (321012720,385764820183513,1), (324550800,29705394486538,0), (327006839,520527538639994,0), (332313959,373286980475294,1), (333844859,557810816221544,1),
  (340063920,480453086981638,0), (342315839,247126541770994,0), (343846739,78543818461994,1), (346670399,67462682921519,0), (347282759,302692358502419,0), (347622959,125107880681669,1),
  (349153859,511406893030919,1), (353637900,307364633718913,0)
])

set_option maxRecDepth 4096 in
private def orb200 : Orbit := (580103632733625, 467207321489663, [
  (39186061,54163890573301,1), (45066780,81523908524813,0), (79227601,235868308868701,1), (95586480,413011698658313,0), (123385561,192283803128926,0), (142203481,239726896902001,1),
  (146106180,164395856058188,0), (178663320,249109402425638,0), (180267001,401612203935451,0), (229183020,493559825513,1), (249123481,166501419451876,1), (264466501,539732116491076,1),
  (308624461,496147610751301,0), (311137200,473784460182788,1), (330222420,83365507358888,1), (353637900,467207321489663,0)
])

set_option maxRecDepth 4096 in
private def orb201 : Orbit := (580103632733625, 394230787439243, [
  (2646961,9976518003961,0), (12002461,25323174954586,1), (23977501,160987622398111,0), (74309149,500599643920066,0), (99916740,534192298828943,0), (106652700,191654915690993,0),
  (156984348,373909408935908,0), (157172400,523142705824493,1), (202078800,559974682505993,1), (251475840,368448403762193,0), (255245461,424336255670836,1), (264600961,439682912621461,1),
  (272085361,451960238181961,0), (276576001,575347360064986,0), (293415901,22867709842486,0), (301995540,119832561162068,0), (308731500,357398810757743,0), (353637900,394230787439243,1)
])

set_option maxRecDepth 4096 in
private def orb202 : Orbit := (580103632733625, 438625879489306, [
  (2483579,146955467958053,1), (52815227,325257438804143,0), (53003279,478443258091553,0), (84199500,576745792044931,1), (101039400,24266141822431,1), (151371048,544172872914361,0),
  (154042679,561315205624928,1), (185238900,162386054378056,1), (204562379,312699363024803,1), (254894027,491001333870893,0), (286278300,328129949444806,1), (305601779,395571310558178,1),
  (353637900,438625879489306,0)
])

set_option maxRecDepth 4096 in
private def orb203 : Orbit := (580103632733625, 271865621520001, [
  (23741219,573034262959913,1), (32182920,92616668336701,1), (42826439,182615310136013,0), (59500980,21408180085801,1), (60788999,429389553902063,0), (76340880,49032162596926,0),
  (93346139,514103100269513,0), (111308699,180773711301938,1), (116382420,230736580892326,0), (143865839,265487257669388,0), (185238900,575729429142376,1), (235570548,468429815819656,0),
  (262867799,15029816235188,1), (276339719,490162315426538,0), (301621320,534600388514701,0), (328939380,463391900263801,0), (353637900,271865621520001,1)
])

set_option maxRecDepth 4096 in
private def orb204 : Orbit := (1826252177124375, 937687255327831, [
  (8019000,1683096307215331,0), (9450961,1233561616883612,1), (13193161,1807526586836987,1), (17612521,137313371241062,1), (28161961,450882112401737,1), (36644281,1751869377629387,0),
  (37422000,155007750845956,0), (40386481,499582170458387,1), (56133000,676794087167206,0), (64152000,1422203139054706,1), (69254881,753021248100137,0), (74844000,1198580423488456,1),
  (76810561,607418013298112,1), (77808481,760475338619012,1), (82863000,117737298251581,0), (84294961,1755347953204862,1), (87965881,1796593920742637,1), (92456521,659099707562312,1),
  (93555000,1720366759809706,1), (103005961,972668448722987,1), (106748161,1546633418676362,0), (112266000,415900919006581,0), (114232561,868311181458737,1), (115230481,1021368506779637,1),
  (120285000,1161309970894081,0), (121716961,189988944241112,1), (122714881,343046269562012,0), (130199281,1490976209468762,1), (130977000,937687255327831,0)
])

set_option maxRecDepth 4096 in
private def orb205 : Orbit := (1826252177124375, 763568933498387, [
  (6486480,1758441548084237,0), (7484400,85246696280762,0), (14648040,662193302441687,1), (14968800,1233176636187512,1), (19148519,8577593222206,1), (27167519,753986645109706,0),
  (37859519,530363929543456,0), (43908480,193082539120487,1), (47650680,767047509073862,1), (52390800,1494069804348137,1), (55135080,88725271856237,0), (56133000,241782597177137,1),
  (56570519,1052150265864706,1), (62619480,1236655211762987,0), (66361680,1810620181716362,0), (73846080,1132297944498737,1), (75281519,1573936602185956,1), (81330480,453975707281112,0),
  (85001400,495221674818887,1), (93555000,502675765337762,0), (93992519,269470761382831,1), (102011519,1014879813270331,1), (112703519,791257097704081,1), (130977000,763568933498387,1)
])

set_option maxRecDepth 4096 in
private def orb206 : Orbit := (1826252177124375, 39513542015956, [
  (1214881,474597708956387,1), (6026281,1734339006646262,0), (8770561,328994474154362,0), (9768481,482051799475262,0), (18711000,561299878337206,0), (19997161,224637206890112,0),
  (24737281,951659502164387,1), (27481561,1372567146796862,1), (28479481,1525624472117762,1), (37422000,1083086214658456,0), (45441000,2243089421581,0), (56133000,1604872550979706,0),
  (61838521,641569336579187,1), (72387961,955138077739862,0), (74844000,300406710176581,1), (93555000,822193046497831,1), (101574000,1567602098385331,1), (109809961,1216031245900487,0),
  (110807881,1369088571221387,1), (112266000,1343979382819081,0), (113552161,1789996215853862,0), (130977000,39513542015956,1)
])

set_option maxRecDepth 4096 in
private def orb207 : Orbit := (1826252177124375, 1417554890998262, [
  (2673000,1305743533215137,1), (4860119,607703801527831,1), (7163640,168249320034812,0), (7484400,739232653780637,0), (12879119,1353112853415331,1), (23571119,1129490137849081,1),
  (28939680,377460793931237,1), (29937600,530518119252137,0), (31590119,48647012612206,0), (37422000,1678448059158887,0), (40095000,1566636701375762,1), (42282119,1651276474170331,1),
  (50301119,570433348933456,0), (60993119,346810633367206,1), (69012119,1092219685254706,0), (74844000,113089050195137,1), (77517000,1277692412012,1), (79704119,868596969688456,1),
  (82328400,1261018990101887,1), (93555000,1156661722837637,0), (96228000,1044850365054512,0), (98415119,1390383306009706,0), (101039400,478339485620012,1), (103783680,899247130252487,1),
  (111268080,220924893034862,0), (115010280,794889862988237,1), (117126119,85917465206581,0), (119429640,950928824516687,1), (130977000,1417554890998262,1)
])

set_option maxRecDepth 4096 in
private def orb208 : Orbit := (1826252177124375, 366403400936581, [
  (5345881,659624145551387,0), (8019000,1111812452824081,0), (8090161,1080531790183862,0), (12830281,1807554085458137,0), (18711000,888189737257831,1), (26801161,297852285701987,0),
  (31220521,453891247230437,0), (31541281,1024874580976262,0), (35283481,1598839550929637,0), (37422000,1409976073579081,1), (41769961,767459988391112,1), (49931521,1497463919872937,0),
  (53994481,816160046447762,1), (56133000,105510232775956,0), (60480961,1811032661033612,0), (74844000,627296569097206,0), (82863000,1372705620984706,0), (82934161,1602318126505112,0),
  (87674281,503088244655012,1), (90418561,923995889287487,0), (91416481,1077053214608387,1), (93555000,1149082905418456,0), (112266000,1670869241739706,1), (120284881,1330492292250137,1),
  (130977000,366403400936581,1)
])

set_option maxRecDepth 4096 in
private def orb209 : Orbit := (1826252177124375, 216879648433456, [
  (4665481,1093552387298387,0), (18711000,738665984754706,1), (19313521,992176756241687,1), (22378561,157815557495612,0), (23376481,310872882816512,0), (37422000,1260452321075956,0),
  (38024521,209497251759812,0), (41089561,1201388230138112,0), (45441000,179609195839081,0), (52244881,564311960458262,0), (56735521,1253069924402312,1), (57056281,1824053258148137,1),
  (60798481,571766050977137,0), (74844000,477772816594081,0), (75767281,1041373753666262,0), (82863000,1223181868481581,1), (85995961,783959161081112,1), (93555000,999559152915331,1),
  (101574000,1744968204802831,1), (108449161,575244626552612,0), (112266000,1521345489236581,1), (120285000,440502363999706,1), (123417961,1044852329241737,1), (130977000,216879648433456,1)
])

set_option maxRecDepth 4096 in
private def orb210 : Orbit := (1826252177124375, 1531575959409512, [
  (7290119,274626752848456,0), (7555680,1385972724607487,1), (15309119,1020035804735956,1), (18782280,1281615457343237,0), (23201640,1437654418871687,1), (26001119,796413089169706,0),
  (27264600,756350545446512,1), (33751080,1751223160032362,1), (34020119,1541822141057206,1), (34749000,78028308228887,1), (44712119,1318199425490956,0), (44977680,1646865892768112,1),
  (53460000,1121600980871387,1), (60623640,1698547587032312,0), (63688680,864186388286237,0), (71173080,185864151068612,0), (72171000,338921476389512,0), (82134119,535519921009081,1),
  (90153119,1280928972896581,0), (93555000,1270682791248887,1), (100845119,1057306257330331,0), (108595080,446757319229237,1), (108864119,1802715309217831,1), (119556119,1579092593651581,0),
  (130977000,1531575959409512,1)
])

set_option maxRecDepth 4096 in
private def orb211 : Orbit := (1826252177124375, 213786053554081, [
  (2646961,1001542000930487,1), (6317881,1042787968468262,1), (8019000,959195105441581,1), (21357961,218862496448612,1), (37422000,1257358726196581,0), (43811161,10147961920112,0),
  (45441000,176515600959706,1), (48230521,166186923448562,1), (52293481,1311135227147762,1), (56133000,1779145062517831,1), (58779961,479755664609237,0), (62450881,521001632147012,1),
  (64152000,698301937280956,0), (66941521,1209759596091062,1), (71004481,528455722665887,1), (74844000,474679221714706,1), (78488881,1676385662572637,0), (81233161,271041130080737,1),
  (82863000,1220088273602206,0), (93555000,996465558035956,0), (96201961,740648832769862,1), (112266000,1518251894357206,1), (115910881,111026653608887,0), (118583881,1825467472950137,1),
  (118655161,531934298241362,0), (123395281,1258956593515637,0), (130977000,213786053554081,1)
])

set_option maxRecDepth 4096 in
private def orb212 : Orbit := (1826252177124375, 1569811809013456, [
  (945961,1178908107347987,0), (4688161,1752873077301362,0), (9428281,653643195451262,0), (12172561,1074550840083737,1), (37422000,787132304531581,1), (42038881,1481047243046387,0),
  (42110161,187514068337612,1), (50592481,1488501333565262,1), (56133000,1308918640852831,1), (58076881,810179096347637,0), (65561281,131856859130012,1), (74844000,4452800049706,0),
  (79460881,1741940411207012,0), (93555000,526239136370956,0), (94500961,918014939187362,1), (98243161,1491979909140737,1), (101574000,1271648188258456,0), (102983281,392750027290637,1),
  (112266000,1048025472692206,1), (120285000,1793434524579706,0), (121694281,1436322699933137,1), (130977000,1569811809013456,0)
])

set_option maxRecDepth 4096 in
private def orb213 : Orbit := (1826252177124375, 659802886588862, [
  (4419360,815841848117312,1), (5031839,1606787633524081,1), (23130360,33162343635437,0), (23742839,302321792720956,0), (33679800,346731084796112,1), (34434839,78699077154706,1),
  (34677720,499788410117012,0), (41841360,1076735016277937,0), (42453839,824108129042206,1), (44906400,242373817531862,1), (52390800,1390303757438612,1), (53145839,600485413475956,0),
  (53388720,1543361082759512,0), (56061720,1431549724976387,1), (60552360,294055511796062,1), (60873120,865038845541887,0), (61164839,1345894465363456,1), (64615320,1439003815495262,1),
  (71856839,1122271749797206,0), (74772720,648870220494512,0), (79875839,41428624560331,1), (89812800,1651196925599237,1), (90567839,1644058086118456,0), (97974360,554948679956687,1),
  (98586839,563214960881581,0), (102037320,1699896983655887,0), (109278839,339592245315331,0), (112194720,909763388655137,1), (127989839,861378581636581,0), (130977000,659802886588862,1)
])

set_option maxRecDepth 4096 in
private def orb214 : Orbit := (1826252177124375, 45700731774706, [
  (4004521,229090019329187,1), (8019000,791109783662206,1), (18711000,567487068095956,0), (23036281,17393848593137,0), (26730000,1312896119983456,0), (33264961,1586231433132362,1),
  (34262881,1739288758453262,0), (37422000,1089273404417206,1), (41426521,489983187489812,0), (44491561,1481874165868112,1), (45441000,8430279180331,1), (45489481,1634931491189012,0),
  (51975961,803551928650487,0), (52973881,956609253971387,0), (55718161,1377516898603862,1), (56133000,1611059740738456,0), (60137521,1533555860132312,1), (60458281,278287016753762,0),
  (64152000,530216615501581,1), (74844000,306593899935331,1), (78848521,750876355650437,0), (81913561,1742767334028737,1), (89397961,1064445096811112,0), (93555000,828380236256581,1),
  (101574000,1573789288144081,0), (101622481,1113145154867762,1), (112266000,1350166572577831,1), (116270521,1011769523811062,0), (116591281,1582752857556887,0), (120333481,330465650385887,0),
  (130977000,45700731774706,0)
])

set_option maxRecDepth 4096 in
private def orb215 : Orbit := (2900518163668125, 292849836771214, [
  (50331648,367412841389134,0), (100663296,1830977898158404,0), (150994944,2109952575145774,0), (181224421,1834706853813278,1), (212017381,1357995841335578,1), (262349029,1585888656939668,1),
  (298087981,1999486101871703,0), (348419629,1260539529586418,0), (349623421,315387815701403,1), (392931000,937409428697464,0), (443262648,1011972433315384,1), (493594296,2475537490084654,0),
  (543925944,2754512167072024,1), (576298800,464732394618214,0), (589396500,1259689224660589,1), (602221921,2387186504035778,0), (621788281,2205131305010078,0), (672119929,2433024120614168,0),
  (719085481,2551965752094203,1), (769417129,1813019179808918,0), (798544861,1046561016284228,0), (806029261,850123807316228,1), (854820421,1558467028702028,0), (874386781,1376411829676328,0),
  (924718429,1604304645280418,1), (943034400,2419896490127839,0), (974428261,2231322932872478,0), (1024759909,267713135927318,0), (1075091557,821195119737983,1), (1125423205,1597232873867348,1),
  (1165695300,1431571782507589,0), (1216026948,539295399236134,0), (1236382261,1157056946328728,1), (1275817921,2110946678924528,0), (1326149569,184168858660868,1), (1362160800,1753851578470714,0),
  (1392681481,2275725926982953,1), (1443013129,1536779354697668,1), (1493344777,414406399500083,1), (1543676425,2415107378289323,0), (1558211461,1411811451709103,0), (1559209381,805516191113078,0),
  (1609541029,1033409006717168,0), (1648024261,1955083107761228,1), (1657379761,1709536596551228,0), (1707711409,712766187495443,0), (1716381781,2481371130121328,0), (1724739361,2842119879507353,0),
  (1768189500,292849836771214,1)
])

set_option maxRecDepth 4096 in
private def orb216 : Orbit := (2900518163668125, 1047613820636828, [
  (605880,783095918263103,1), (50937528,2125083238014818,1), (101269176,194590509856733,1), (151600824,1043236755566723,0), (172651619,2207421114765589,1), (222983267,940637774920384,0),
  (243848880,199922954139353,1), (292640040,908266175525153,1), (342971688,1320246084068993,1), (369117119,2529700910728714,1), (419448767,1262917570883509,1), (469780415,2359618670192779,0),
  (520112063,2042439416307649,0), (565582619,2851980706691839,0), (615914267,1585197366846634,0), (666245915,2681898466155904,1), (716577563,2364719212270774,0), (748950419,2379303672612589,1),
  (762048119,273742338986839,1), (812379767,1907477162809759,0), (830501100,1625525073806078,0), (880832748,324818066660168,0), (926800380,2578654781486228,1), (977132028,1020123937569818,1),
  (1027463676,1990149373079858,0), (1077795324,2838795618789848,0), (1083099600,796805598472328,1), (1115686019,1433949604454089,1), (1162558980,2191919026330478,0), (1212890628,633388182414068,1),
  (1263222276,1603413617924108,0), (1313553924,2452059863634098,1), (1338346919,445624896833839,1), (1338442380,476162779250603,0), (1347192000,495134170414328,0), (1347797880,230616268040603,0),
  (1387233540,1184506000636403,1), (1406799900,1002450801610703,0), (1415157480,1363199550996728,1), (1417028580,1314090248754728,1), (1467360228,1689238180617068,1), (1517691876,1692424228237733,1),
  (1534812419,767904692796964,1), (1585144067,1434800128730509,0), (1635475715,1564661840150404,0), (1659398400,173731326276953,1), (1669627080,485370773420978,1), (1670625000,2779593676493078,1),
  (1720956648,2445726057236543,1), (1756695600,520565773361078,1), (1768189500,1047613820636828,1)
])

set_option maxRecDepth 4096 in
private def orb217 : Orbit := (2900518163668125, 60985130915153, [
  (50331648,495894036800243,0), (100663296,2748560304533033,0), (111857879,1420107283836964,1), (162189527,883230359354884,0), (196322940,1620877806831728,0), (246654588,85275960256568,1),
  (296986236,367431475529108,1), (308323379,1742387079800089,0), (358655027,1205510155318009,1), (381561840,2560093212209978,0), (431893488,1024491365634818,0), (482225136,1306646880907358,1),
  (532556784,2487763588065473,1), (582888432,439954777776413,1), (633220080,107463980607428,0), (633554460,1995891639249953,0), (683886108,2237432667557168,1), (701519940,2863957019832353,0),
  (751851588,1328355173257193,0), (790459560,2850042717530453,0), (840791208,1572264707725793,0), (891122856,2112244059768833,0), (910817579,603665134063714,1), (926194500,1856543994138278,0),
  (976526148,2291452900023368,0), (1026857796,1643601004088033,1), (1055157840,2283853387098728,0), (1105489488,748251540523568,0), (1107283079,925944930026839,1), (1124388540,466809204144728,0),
  (1174720188,864886133348318,0), (1209585960,551113506326828,0), (1259917608,240174884411543,1), (1303748579,1248224725989964,0), (1307756340,1455133911764978,1), (1358087988,2820050228857943,0),
  (1377984960,1932312631883078,0), (1428316608,1621374009967793,1), (1475549460,200332776026828,0), (1525881108,441873804334043,1), (1543514940,1068398156609228,1), (1593846588,2433314473702193,0),
  (1630583460,1103593156549328,0), (1657386479,2408431991457214,1), (1707718127,2838394454864509,1), (1758049775,2341530238956904,0), (1768189500,60985130915153,0)
])

set_option maxRecDepth 4096 in
private def orb218 : Orbit := (2900518163668125, 2530974743914339, [
  (30373261,72721611746228,1), (39728761,2727693264204353,1), (79164421,781064833132028,0), (98730781,599009634106328,0), (109957381,304353820654328,1), (160289029,1151329564472168,1),
  (183367800,2058297709835089,1), (196027981,945844081190453,1), (196465500,2853254539877464,0), (246797148,2836101555130384,1), (297128796,1250109965513404,0), (347460444,199202796708274,1),
  (361557961,81929605916603,1), (411889609,1637920900853318,0), (462221257,1022024020260233,1), (512552905,2073209742484598,1), (528085861,1512238033714853,1), (529956961,1463128731472853,0),
  (550103400,1112943641676589,0), (600435048,1095790656929509,1), (650766696,2410317230980654,0), (701098344,1359410062175524,0), (751429992,2738315237327119,1), (772764300,124618934056339,1),
  (823095948,2041144725088009,0), (873427596,2388831911249779,0), (923759244,371085354555274,1), (949083361,2064717683937353,1), (969229800,446898730019464,0), (1019561448,2363424521051134,0),
  (1038022981,2050803381635453,1), (1088354629,1930939737563918,0), (1138686277,2539706081630708,0), (1189017925,1915036864846823,0), (1239349573,1122463275672638,1), (1289681221,130636421624153,1),
  (1290621481,1222083906301703,1), (1340953129,1102220262230168,1), (1375258500,1886415151988089,0), (1377565261,2420760125191853,0), (1427896909,1076233256460443,1), (1478228557,460336375867358,0),
  (1528560205,1511522098091723,0), (1554713881,920412478243703,1), (1555319761,655894575869978,1), (1571724000,2208694947951214,0), (1614321781,1427729109440078,0), (1664653429,2274704853257918,1),
  (1714985077,949792421545958,0), (1765316725,1291962592651448,0), (1768189500,2530974743914339,1)
])

set_option maxRecDepth 4096 in
private def orb219 : Orbit := (2900518163668125, 26790826595978, [
  (50331648,115326291692693,0), (87068520,61985826536078,0), (89036939,2179142018044714,1), (98562420,589033873811828,1), (148894068,521033438012168,1), (199225716,264503096700833,0),
  (249557364,184670531025698,1), (255467520,1443184952092328,1), (305799168,2756383641848918,0), (311697839,1190817310424464,0), (362029487,1960893234393634,1), (391202460,449686228700153,1),
  (441534108,575053670478368,0), (491865756,511891206744908,0), (508163339,1513097106387589,0), (519559920,1141513524034328,0), (569891568,1073513088234668,1), (595009800,1813141695648728,1),
  (645341448,1901677160745443,0), (663367320,2339429718008828,0), (674593920,2044773904556828,1), (724925568,1424293818534668,0), (772764300,48276146326853,1), (812199960,1002165878922653,0),
  (841995000,1131750127040978,0), (892326648,1220285592137693,1), (914192039,52095364688089,1), (927192420,1216054429223078,0), (977524068,595574343200918,0), (1025362800,2120074834661228,1),
  (1075694448,274931523979193,1), (1094593500,303030651707228,1), (1110657539,374375160651214,0), (1160989187,2111290472509759,1), (1193155920,865273698923078,1), (1243487568,797273263123418,0),
  (1293819216,540742921812083,0), (1307123039,696654956614339,1), (1357454687,2433570268472884,0), (1407786335,434856726713404,1), (1437004800,17582832425603,0), (1487336448,106118297522318,1),
  (1490490839,223977922535089,0), (1503588539,1018934752577464,1), (1553920187,2755850064436009,0), (1604251835,757136522676529,0), (1654583483,485815263473899,1), (1689603300,2089381520759978,0),
  (1739934948,2177916985856693,0), (1768189500,26790826595978,1)
])

set_option maxRecDepth 4096 in
private def orb220 : Orbit := (2900518163668125, 806462467193828, [
  (10228680,1118101914337853,0), (60560328,1905971798342693,0), (97297200,1153296914277953,0), (147628848,265311859274543,0), (160501619,2580399471516589,0), (210833267,579888216751384,1),
  (261164915,484281454315654,1), (262827180,289382439004103,0), (313158828,1077252323008943,1), (363490476,300852461027108,0), (383162519,1592074763896339,1), (420997500,1358942117416328,0),
  (429355080,1719690866802353,0), (479686728,573881975028443,0), (518294700,1705776564500453,0), (568626348,817791509497043,0), (579628019,1914354559859464,0), (613988100,22906010886203,0),
  (664319748,654239993994668,1), (714651396,2621822394784583,0), (764983044,2530525330438823,0), (815314692,929977549239638,1), (850352580,2272170517024853,1), (900684228,1126361625250943,1),
  (951015876,1316801151158483,1), (985656719,453352818159964,1), (1026235980,556414269944978,0), (1035591480,310867758734978,0), (1085923128,2065577030629193,0), (1136254776,2256016556536733,1),
  (1182122219,775632614123089,1), (1232453867,1675639523026009,0), (1282785515,1580032760590279,0), (1333117163,2225871395037649,0), (1378587719,1097912410086214,0), (1428919367,1997919318989134,0),
  (1479251015,1902312556553404,0), (1496024640,1817237141553278,1), (1546356288,2641939002239618,0), (1561955519,625235376006964,1), (1575053219,1420192206049339,0), (1611017100,2031125691853703,1),
  (1661348748,2109980024739668,1), (1711680396,624564611638958,0), (1762012044,2881306060738823,1), (1768189500,806462467193828,1)
])

set_option maxRecDepth 4096 in
private def orb221 : Orbit := (2900518163668125, 230768896942028, [
  (50331648,1479657208441493,1), (50621879,2532163654887589,1), (100953527,2327757191853634,0), (116863560,395548145000453,1), (128357460,922596192276203,1), (178689108,1978116626197793,1),
  (229020756,2822178157266458,1), (247087379,2854443450850714,0), (297419027,2650036987816759,0), (347750675,2814292195248529,1), (398082323,498468673117774,0), (420997500,783248547164528,0),
  (448921440,961942097524853,1), (499253088,240319656564068,1), (549584736,2207756476418483,0), (599916384,2139242828478473,1), (650248032,2774126707115663,0), (653116079,1393441709151214,0),
  (693162360,2672992036473203,0), (704388960,2378336223021203,0), (754720608,2881377006720293,1), (801953460,646356367164953,1), (849581579,1715721505114339,0), (899913227,2478154429969759,0),
  (950244875,708730861622779,0), (956987460,1549616747687453,0), (1007319108,2052657531386543,0), (1046047079,2038001301077464,1), (1054551960,2718155055499328,1), (1104883608,873157325752793,0),
  (1114159860,324953523027578,0), (1164491508,827994306726668,0), (1214823156,1119576187572833,1), (1242512579,2360281097040589,1), (1292844227,222195858227884,0), (1343175875,1353290453549029,0),
  (1366758360,2396752211361953,0), (1376987040,2708391658505978,0), (1377984960,2102096397909953,0), (1428316608,2605137181609043,0), (1476155340,105598639679978,0), (1526486988,2284494362387318,0),
  (1543514940,1238181922636103,0), (1593846588,516559481675318,1), (1596150479,619970198839714,0), (1630583460,1273376922576203,1), (1680915108,1776417706275293,1), (1728147960,2441915230388078,0),
  (1768189500,230768896942028,0)
])

set_option maxRecDepth 4096 in
private def orb222 : Orbit := (2900518163668125, 238586824259228, [
  (1871100,189477522017228,0), (52202748,759521931280193,1), (102534396,716849984218358,1), (152866044,1974396682513973,0), (175883400,1423348740847478,0), (226215048,1993393150110443,0),
  (244240920,1949636763207578,0), (294572568,1810665621351668,1), (334321139,2482569082860589,1), (384652787,1387753223074759,1), (434984435,225948084270904,1), (485316083,952038209412649,1),
  (508066020,826261474421828,1), (530786639,2804848878823714,0), (581118287,1710033019037884,0), (596880900,1975828391069978,1), (647212548,2545872800332943,0), (665238420,2502116413430078,0),
  (675467100,2813755860574103,1), (725798748,483282106168943,0), (727252139,226610511118714,0), (762535620,2848950860514203,1), (812867268,1743140330768918,1), (863198916,24613444698833,0),
  (910619939,2654451640707589,0), (923717639,548890307081839,0), (974049287,2354592610964134,1), (1024380935,1192787472160279,1), (1026628020,2547279432456203,0), (1076959668,60269777154668,1),
  (1096464600,465717347128478,0), (1146796248,1035761756391443,0), (1183533120,500912347068578,0), (1233864768,2295619980991418,1), (1277355539,1709097572549089,0), (1319268060,2407931787344528,0),
  (1338834420,2225876588318828,1), (1389166068,2086905446462918,0), (1436131620,2572711035402953,1), (1448231400,2835241180304978,0), (1487667060,888612749232653,0), (1500016439,720772864928839,1),
  (1550348087,1559635780921759,0), (1600679735,2331509417896654,1), (1651011383,2090760155149024,1), (1696481939,1043052660891964,0), (1746813587,1881915576884884,0), (1768189500,238586824259228,0)
])

set_option maxRecDepth 4096 in
private def orb223 : Orbit := (2900518163668125, 711925365231139, [
  (3402000,275121900008014,1), (4083901,1049475107090528,0), (6974100,37169860933264,0), (7654500,832575565526764,0), (14628600,1923352856505139,1), (17638441,1104044734277603,1),
  (22182541,2438326937156228,1), (24369660,901737832850914,0), (25292941,462578737230728,0), (25633141,1594276402829228,0), (34115461,1957889861512703,1), (42356401,1877648653916153,1),
  (46822860,1297681582177039,1), (62131860,277887128999539,1), (63565441,2047409196317603,0), (65583961,1464613125060203,0), (69786360,2416289095325164,0), (69810660,805273132018414,0),
  (72387961,2155515981453953,0), (75642541,732655636072478,0), (83297041,91189639025603,1), (88283401,2568794145202403,0), (93310261,1764158031596078,1), (98727541,2581360206284978,0),
  (111510961,1146882733331453,1), (112481460,1631983937063539,0), (121569541,1676020098112478,1), (122915880,1370481408701464,0), (125874000,2836072531622389,0), (126555901,496449528359903,0),
  (129446100,706478211894514,1), (131582761,1709565180783578,1), (140110441,2064332980069478,0), (140450641,169402996622978,1), (141183000,302964253922389,0), (143099460,2492913194376664,1),
  (143659861,2538672871945328,1), (144755100,821669127108889,1), (148105141,410703397214228,1), (159842041,2251974674184353,1), (160064100,1567407469207639,0), (169805160,1050230387060914,1),
  (177459660,1801428014240914,0), (191362500,1332100150461139,1), (192258360,1446174136387039,0), (194424300,875922289071889,1), (199912860,2197371763567039,1), (202514461,2096009774068328,0),
  (215782261,328366055227328,1), (216655441,2711804190705728,0), (224309941,683133854513228,0), (233132461,2052335493418328,0), (240786961,2293635894009578,0), (245387880,652585420517089,1),
  (246400261,1041348686838578,0), (249027901,2465613657166778,0), (270577141,2758195982151728,0), (274659541,2340415092500603,0), (276005880,1009076736322714,0), (287300401,1402144923339278,0),
  (288534960,1128091924064164,1), (292327261,2363041605009203,0), (294954901,634569440915528,0), (301927500,692757208723639,1), (303843960,1495501810032289,1), (312058861,2676792784500953,0),
  (313154100,2340988165220764,1), (320586541,1013808817756853,1), (320808600,569996084863264,0), (333227401,1084414531610528,0), (338254261,1666982757149828,1), (350331361,1991652506804078,1),
  (352107000,1974112076016139,0), (353002860,1079310178927039,0), (361167660,1039857745406539,0), (363258961,1740610315278953,1), (368311860,816172638010789,0), (368822160,2043274343340289,0),
  (375966360,1315151294437039,1), (377399941,464762451263228,1), (378132300,114352020237514,0), (383620860,1435801494732664,1), (391275360,2439218092666414,0), (396258361,1295593658944703,1),
  (401531461,2190455405973953,0), (409772401,1605776256869903,1), (423667141,1404839210509853,1), (429095880,1908766917712714,1), (431321641,763373213462978,1), (434530861,610453381247828,0),
  (448044901,2181730832941778,0), (455017500,2096885331621139,1), (458489041,2824844320908728,0), (466143541,417845528585603,0), (469594141,2348203672549853,0), (471272461,2525352216347078,1),
  (472242960,114302684476039,0), (473898600,1721905237007014,0), (489888000,1119188032292389,0), (491294160,2460363723547789,0), (491344261,2457487236914828,1), (497542500,1870385659472389,0),
  (499871941,2181707609316353,0), (507866641,23640084953603,0), (508258800,1534857998378764,0), (514257660,1939547926796539,1), (529566660,2559176783518414,1), (532244401,800531707385528,1),
  (544365360,2834470332548914,1), (546531300,1633671058349389,0), (547817461,2290057029345203,1), (552019860,54602369176414,0), (562275961,1330618005677078,0), (565530541,916633543310603,1),
  (566876880,801623903235214,0), (567353160,2342061882390289,0), (575007660,2462712082685914,1), (587620861,1022629404882203,0), (597494880,527567792156464,1), (605149380,1026546448582714,1),
  (619334100,1239850364332639,1), (622684141,112080503269853,0), (625332960,1266211836619789,1), (632987460,504095639277289,0), (634643100,2363917162562014,1), (642978000,1010002330667389,0),
  (647061901,888972125701778,1), (652038660,832404912319039,0), (652088761,1597649836617953,0), (659743261,2595607149470453,0), (665160541,512291160491228,0), (668611141,1685992392194228,1),
  (671820361,2541948442994078,1), (674491860,1228348661645164,0), (684312300,2796498780655639,0), (685334401,708269789512403,0), (689800860,1217430091482664,0), (690311160,1057327457666539,1),
  (690361261,2173604412689828,0), (691966800,1782163612559389,0), (697455360,203094923386414,1), (698015761,1532138415642953,0), (703433041,2349340590331853,0), (705134160,982699897159039,0),
  (706543441,247482905029478,0), (706883641,1631399541381728,0), (708561961,421343746033328,0), (712764360,1453271206992664,1), (715365961,1995013000065203,1), (716216461,2428176941900828,0),
  (720443160,2611204636895914,0), (723020461,2866860827540828,1), (735275880,2320942941347089,1), (741705541,1033652885750603,0), (742930380,2567702627019589,1), (743406660,1081512957129664,0),
  (748365361,1802215314484703,0), (749360041,2031610198603103,0), (754488961,1743036664203953,1), (755459460,2434498844007289,0), (758239380,1295689203088339,1), (761292961,668406725321453,0),
  (765893880,2046886830268339,0), (768852000,611959789521139,0), (770768460,784156963945414,1), (779978041,1609607461822478,0), (783088441,2534377425565103,0), (787733100,2759169402444514,1),
  (792761461,1940662784145203,1), (793731960,2785530874731664,0), (794292361,2745579776524703,0), (799470000,211794193065514,1), (799565461,613813874508953,1), (802820041,325938897519353,0),
  (803042100,982718037005764,0), (807806401,1542448549927403,0), (811377000,2529321368779264,1), (818250541,1050576669502478,1), (818351100,1097908952220139,1), (819031500,2271643112944264,0),
  (821360941,1218689720983853,0), (825905041,2552971923862478,1), (829015441,2216647033836353,1), (831033961,2768836330970828,0), (834340500,2008505572028014,0), (845056800,1672977910934389,1),
  (846078901,1740074669868653,1), (853733401,846389702068028,1), (868020300,1152162114183139,1), (869306461,318163257997703,0), (870837361,2762503560276578,1), (873508860,2473611588678289,0),
  (875674800,1651140770609389,0), (892005901,161249424371153,0), (897032761,1752693532925453,0), (915233461,1387637205414578,0), (917637541,1423255198850603,0), (930278401,358875544312403,1),
  (934292880,665687704712089,1), (935305261,2454757594374203,0), (937251000,2131278827633014,0), (940823100,127793993282014,0), (946821960,2424126202352914,0), (947382361,509456607244703,1),
  (948377041,1747727374378103,1), (954476460,527024636618539,1), (955036861,1381304434720328,1), (956132100,1377970276888264,0), (960214500,853806118620514,0), (964467000,1285150298762389,0),
  (972121500,901362557550514,0), (976205401,1680568462483028,0), (981182160,1354312566086539,1), (988836660,970524824874664,1), (990100141,1101302959992353,1), (993309361,2083368496169078,1),
  (995085000,2776626982959889,1), (996491160,1217284510547164,1), (1003635360,1750256315412664,0), (1004145660,959606254712164,1), (1020377941,556478440628228,0), (1021110300,34100529543139,0),
  (1028764800,1920283525115014,1), (1030050961,2358844021368953,0), (1034277660,874060124042164,1), (1040109541,2383543444642478,0), (1052750401,2706368129249903,0), (1057777261,1018965618005453,1),
  (1063194541,1836167792694353,1), (1064419380,2842850595114589,0), (1072073880,2459062853902714,0), (1075977961,2293332600393953,1), (1084602960,686435760991039,1), (1086036541,1561375111406228,0),
  (1093913100,18608291657014,0), (1098677401,496995456868028,0), (1099911960,423298220074789,0), (1101467041,1655465456504978,1), (1107566460,922276876501039,0), (1109121541,509561517950603,0),
  (1113304500,1249058358503014,0), (1114250461,977644895812703,1), (1128613500,2373125156732389,1), (1132185600,117421351627639,1), (1136949901,1325169003693653,0), (1142849941,2021204627927603,1),
  (1159326961,1361735930640203,1), (1164379860,2140049270213914,0), (1166545800,1948125879029389,0), (1166981461,1603036331231453,1), (1187367660,1647640820055289,1), (1189117141,2835171901797353,0),
  (1195022160,2777166903365914,1), (1197599461,298267196812703,0), (1198449961,2496963933924578,0), (1217509380,1094241583590214,1), (1227049441,640005502371353,1), (1227389641,1519484197216103,0),
  (1230598861,2879878189523453,1), (1232818380,1461651469558339,0), (1236722461,172400346328328,1), (1239126541,1469113193533103,1), (1240472880,1077863728346464,0), (1258740000,2532536281104889,1),
  (1260656460,1191419631006664,0), (1265321941,459303166181978,1), (1265662141,2095438773287978,0), (1268310960,1942617258186664,1), (1269866041,1793585369060603,0), (1269966600,1280249073933889,0),
  (1274994961,2513887717676453,1), (1275965460,2441595914612914,0), (1281798961,1817586234924578,1), (1295066761,2698241708997953,1), (1301265000,1423270211318014,0), (1303594441,2674681052153228,0),
  (1308919500,1039482470106139,0), (1310325660,362906395331539,0), (1316574000,1286242155778639,1), (1319635800,199516867505014,0), (1323326041,87914067976853,1), (1332778860,758850144657664,1),
  (1333289160,1355404423102789,0), (1335966901,915176694091778,0), (1340457660,151250779284664,1), (1341866941,2872307172094478,0), (1342599300,183139012261264,0), (1348112160,1028557891841539,0),
  (1353070861,2326852610792828,0), (1371075660,1012180036597789,0), (1371611761,2084618065865453,0), (1378253880,1736253509145214,1), (1378730160,1258939722270289,1), (1384683541,2134244758130603,0),
  (1386384660,1001261466435289,0), (1387793941,1293481926596978,0), (1398997861,117479938410953,1), (1404270961,2021217568455203,1), (1406091960,835474243709164,1), (1411830000,1162255725711139,0),
  (1416526380,2843942452130839,1), (1417538761,1766887674136703,1), (1421400960,824555673546664,0), (1426066441,1491108046538228,1), (1426406641,857272916860478,1), (1429055460,2710738669118539,0),
  (1434793500,137001987452389,1), (1436709960,561418132630414,1), (1450102500,1387178271058639,1), (1454355000,2575179363461764,1), (1462009500,1813063166119264,0), (1464338941,2319281593363853,1),
  (1468883041,753045632574353,1), (1472333641,1674527893523603,1), (1477318500,2558801508218014,0), (1484070541,1119718948333103,0), (1493523360,139767216443914,0), (1495689300,956719708274389,0),
  (1501177860,2278169182769539,1), (1502611441,2769126684058853,1), (1508832360,507177102412039,1), (1508856660,1670569817396539,0), (1510606141,2376591954972353,1), (1512284461,914317188870203,1),
  (1518652800,1949217736045639,1), (1519938961,398960677200203,0), (1531343880,2131505749027714,0), (1531820160,14768652253414,1), (1539474660,2531499074709664,0), (1548878641,2321999104159853,0),
  (1552087861,1916860301190953,1), (1554307380,1232361496145839,0), (1556533141,293328767967353,0), (1558211461,218258341010828,0), (1560615541,2397737585853728,0), (1566836460,2738581023032914,0),
  (1568270041,2639037986444978,1), (1577270880,1215983640902089,1), (1580910901,1070220390399278,0), (1582145460,2601552967493539,1), (1583801100,1813075297863889,1), (1591355041,2722209761381228,1),
  (1594805641,995392829416103,0), (1606542541,566693369602478,0), (1610847000,2407518652744264,0), (1615099500,316673125348639,0), (1621973041,2300207024600603,1), (1622073600,1155231445573264,0),
  (1624160160,2282936958407164,1), (1625083441,324458824675103,1), (1631814660,385835392672789,0), (1638063000,1561390123873639,0), (1654828261,923974057591703,1), (1656433800,337636780060639,0),
  (1662482761,2426369311951703,0), (1663355941,1909289283761978,0), (1669601160,2186472257574664,1), (1671742800,705046666028764,0), (1673028961,558917730080828,1), (1674559861,1111615751706578,1),
  (1677255660,289370691840289,1), (1690742041,2086012407714353,1), (1692088380,251327967045214,0), (1692564660,404561607054664,0), (1693100761,1626038119040453,0), (1707397380,870956823767089,0),
  (1709623141,74957364717353,0), (1715051880,1874373421700839,0), (1740973500,1684163379478639,0), (1741655401,336492475479278,1), (1747895641,272583484658603,1), (1768189500,711925365231139,0)
])

set_option maxRecDepth 4096 in
private def orb224 : Orbit := (2900518163668125, 466091150016214, [
  (50331648,2260328955227884,1), (75789961,1755746411827853,0), (126121609,732225505873943,0), (174352381,2317989459043703,0), (174958261,2053471556669978,0), (196465500,788370945979339,0),
  (233960281,2825306090240078,1), (284291929,1092769633167293,1), (334623577,1739750972802833,1), (379833300,315693911900089,0), (392931000,1110650741942464,0), (443262648,4370383486009,0),
  (493594296,2087018368469029,1), (543925944,1196614181052649,1), (583855981,2343421061990453,0), (634187629,2544563380696418,0), (663315361,838016326180478,0), (713647009,781334808115943,1),
  (763978657,203652923091608,0), (814310305,1075228166142848,0), (839198761,2022778242768728,1), (889530409,999257336814818,1), (907556281,2549066265128828,1), (917784961,2860705712272853,1),
  (968116609,1837184806318943,0), (969229800,1282533299789464,0), (1019561448,2109931717111759,0), (1069893096,325222150537279,0), (1120224744,1368496738899649,1), (1160154781,1720346789795078,1),
  (1165695300,1604813095752589,1), (1171381381,1425690976343078,0), (1221713029,2593672682938418,0), (1272044677,340135858905833,1), (1322376325,2436374326616948,1), (1372707973,2197918173189638,1),
  (1423039621,51998452964903,0), (1473371269,2094007728099368,0), (1523702917,761920823832158,0), (1571724000,143811354053089,1), (1581152281,2272826440017578,0), (1591380961,2584465887161603,1),
  (1641712609,1560944981207693,0), (1689943381,246190770709328,1), (1740275029,1966652127527168,1), (1768189500,466091150016214,1)
])

set_option maxRecDepth 4096 in
private def orb225 : Orbit := (2900518163668125, 2835022808901728, [
  (50331648,1505781938397818,1), (99242939,648164373348214,0), (149574587,2771051140451134,0), (175883400,1119266561821853,1), (185238900,873720050611853,0), (224674560,1827609783207653,1),
  (275006208,2468879665163993,0), (325337856,1431234814427408,0), (375669504,1774060099742648,1), (426001152,1845800524631963,1), (437837400,45000575278103,0), (465978539,2603328468857839,1),
  (507068100,1128474555992228,0), (557399748,1732912461267068,0), (594136620,1163669555932328,0), (605630520,1690717603208078,1), (655962168,2138619607586543,1), (688639439,1615003761237589,1),
  (738971087,837372364672384,1), (789302735,795266596032904,1), (839634383,1769754192371524,0), (885104939,1937283557200714,0), (935436587,1159652160635509,0), (985768235,1117546391996029,1),
  (1015134120,1716149206154828,1), (1065465768,644732172421418,1), (1102077900,14307261376853,1), (1150869060,722650482762653,1), (1170435420,540595283736953,0), (1220767068,436017637892918,0),
  (1267732620,887429730821078,1), (1291133639,476281815501214,1), (1341465287,665489806825384,0), (1347192000,2282543158679228,1), (1397523648,953302288175318,1), (1447855296,845664848646608,1),
  (1487599139,798561611464339,1), (1537930787,987769602788509,0), (1571866560,1275130132985153,0), (1591432920,1093074933959453,0), (1641764568,988497288115418,0), (1684064639,1120841407427464,1),
  (1734396287,1310049398751634,0), (1768189500,2835022808901728,1)
])

set_option maxRecDepth 4096 in
private def orb226 : Orbit := (2900518163668125, 316751654878103, [
  (9355500,71205143668103,0), (48791160,1025094876263903,1), (66243539,561543716725714,0), (68357520,843039677238203,0), (76715100,1203788426624228,1), (127046748,1548364362031568,0),
  (165654720,1189874124322328,1), (215986368,1792273896500168,0), (261954000,2143003832002478,1), (301389660,196375400930153,0), (332182620,2620182552120578,1), (382514268,1288903548519668,1),
  (418253220,361154648988578,0), (468584868,963554421166418,1), (472272239,2001060138694339,1), (522603887,1330430729721634,0), (572935535,1945622884864654,0), (623267183,1571121137626399,1),
  (668737739,2323339934657464,0), (682345620,59483220930578,0), (732677268,2181202031220293,0), (783008916,44493907926458,1), (833340564,1260149692031948,0), (865203239,2645619730620589,0),
  (915534887,1974990321647884,0), (965866535,2590182476790904,0), (1004780700,49719823937228,0), (1048571039,2172942696541339,1), (1061668739,67381362915589,1), (1103343120,611962871153078,1),
  (1143384660,1301334701375153,0), (1193716308,715903225574618,0), (1244047956,1673081143526783,0), (1294379604,181586641542023,1), (1344711252,173075575736963,0), (1355941620,2683761559487453,0),
  (1356547500,2419243657113728,0), (1395983160,472615226041403,0), (1415306639,1227588628382839,0), (1465638287,556959219410134,1), (1515969935,1172151374553154,0), (1566301583,797649627314899,1),
  (1616633231,2188019301137119,1), (1637967539,239263920762589,0), (1648581660,2544413914375778,0), (1679374620,2067702901898078,0), (1729706268,736423898297168,1), (1768189500,316751654878103,0)
])

set_option maxRecDepth 4096 in
private def orb227 : Orbit := (3287253918823875, 1965462294852671, [
  (2880360,1007864061235646,0), (6697199,2574163698447148,0), (6962760,2176005487687646,0), (7082759,1571687715113323,0), (8330159,2893546433793823,0), (8738399,1008185970507523,0),
  (9003960,902063116361021,0), (9729720,233131658266121,0), (15127560,1510882588622021,1), (15739920,714220035285371,0), (17288759,602155079917198,0), (18536159,1924013798597698,0),
  (19935720,3153485224396121,0), (26474159,2059238268102823,1), (28129799,3210825524622523,0), (28515359,2637121791570073,1), (29150399,69589284105148,0), (31032839,1968245330717473,1),
  (32477760,1616064814520771,0), (33074039,2117356603903348,0), (35131320,1260548890982996,1), (37172520,1415847353927621,0), (37285920,400185781752371,1), (39213720,1428221733445121,0),
  (39356399,1958538317451523,1), (39968759,1703131124210323,0), (40989359,2706693303079573,1), (41368320,2425871708767121,0), (42259439,715958123546473,0), (46947600,1821300773473796,0),
  (48927359,2841917772584698,0), (49947959,2416239117182698,0), (52465439,3033679407174223,1), (52594920,3208551213248996,1), (54636120,76595757369746,0), (58605120,1831626505715621,1),
  (59133359,1157764720252948,1), (59768399,162397130486398,0), (60215400,758341572920546,1), (60380759,2479623438933448,1), (62671439,777830021133973,1), (62800920,411941442293996,0),
  (64297800,2926951583362421,0), (68380200,950763174417671,1), (72015599,2057533353591523,0), (75939239,246350420857348,0), (78109920,2505686456654996,1), (79606800,1733442678899546,0),
  (81648000,2889209725834046,1), (81813359,2687513014827448,0), (83854559,406914869752198,0), (86145239,2564071704485098,0), (90771959,2254134745503448,1), (92427599,1404784834043398,0),
  (93039959,1435225807656448,0), (94060559,2010015736244323,0), (94734360,2565179723513021,1), (95346720,2054365337030621,0), (96351239,308222318444848,0), (101470320,2377336642437371,0),
  (101583720,3219688154814746,0), (103245959,2323706257012948,1), (103624920,1374049449779621,0), (104039759,2723123729216698,1), (104674799,1727756139450148,0), (106557239,2768867685499723,1),
  (107163000,900028218395921,0), (112084560,2527437865984646,0), (113225159,3036814249985323,0), (115493159,2217905312138323,0), (116779320,1183827737974496,0), (116892720,2454951500633246,1),
  (117783839,1516580478328723,1), (118933920,1038085045879496,0), (120861720,2209045080999371,1), (122902920,1792647210235496,1), (125472359,2931013305110698,1), (127127999,2510435643932023,1),
  (127989839,3119681344820848,0), (128595600,2602124121028046,0), (129010439,264293271157723,1), (133517160,2085672517209896,1), (134719200,1495854592163546,1), (135292799,1391791735550023,1),
  (135558360,240033812174771,1), (136925759,1854098554323823,1), (137175239,146117946765598,0), (137333999,2970143843007148,1), (138195839,1292604209061973,0), (138211920,1885455056616746,1),
  (142294320,52190731099121,0), (143904600,2123235633700796,1), (146490120,3063152253918371,0), (147987000,2290908476162921,1), (152069400,743492317499546,1), (154949760,1215134918153771,0),
  (156990960,2370901965088271,0), (158358359,2490760380499198,1), (159032160,2240352261178646,0), (159644520,2301234208404746,0), (161073360,1823954390414771,0), (163114560,978784269369521,0),
  (166931399,344300509393648,1), (167316959,485217193476823,1), (167543759,1946906400705073,1), (167809320,1636111309339121,0), (167951999,3205875772815523,0), (168564359,1807075912157323,0),
  (168972599,922184032860898,1), (169834439,2817746484593848,0), (173502000,2445588220131671,1), (176502359,1084755881099698,1), (180040439,2134062016251973,1), (181077120,1573620692775746,0),
  (184547160,2252107921720271,1), (185159520,1741293535237871,1), (188976359,1154327392609198,1), (189241920,193877376574496,1), (189355320,2894241973504496,1), (190405199,701301358473523,0),
  (190852200,2121998195749046,1), (193308239,459189748558348,0), (194934600,288733870231421,1), (196975800,586956416603171,0), (197934959,6328706149573,0), (201223559,1477298698015948,0),
  (202509720,2846944345126496,1), (204550920,2144698307508371,0), (206705520,2141879698840496,1), (208633320,2026522983116246,0), (209161559,2041295417802448,0), (210408959,75900217659073,0),
  (211429559,1937006897091073,0), (212284800,2537777347537046,1), (212450159,225011490844948,1), (213720239,1664454313562848,1), (217206360,2450097994000271,0), (219247560,1604927872955021,0),
  (220449600,1872654448471421,0), (221408759,2650114890063448,0), (222043799,225506466025648,0), (222905639,2263993001185723,0), (223942320,2262254912924621,0), (224055720,2818758258447746,1),
  (224946839,412167106391848,1), (225371160,3214215929205896,0), (229635000,3071731823717171,1), (231841559,1141334294115823,0), (232220520,2582407609663496,0), (232249799,1685683249090648,1),
  (232635359,1397827682892448,0), (235758600,1965462294852671,0)
])

set_option maxRecDepth 4096 in
private def orb228 : Orbit := (3287253918823875, 193595363747593, [
  (9185400,1221906301651843,0), (10206000,1796696230239718,1), (11294521,1543042357002761,1), (17418121,3152330413253636,0), (19391400,2110386751008343,0), (31638600,2004585806133718,1),
  (32727121,2816366009353511,0), (40824000,2747048577183718,0), (42865200,752298598962718,1), (58242121,1541804919051011,0), (61236000,950907390218593,0), (63277200,242474162841718,0),
  (79674721,1957584070839011,0), (82668600,158328382122718,0), (90901321,2740263575320886,1), (93895200,2193295093775593,1), (94983721,2622088250928761,1), (99066121,2075140676255261,1),
  (105121800,941007886604593,1), (106142400,2516266399182343,1), (112333921,2012650059691886,1), (116348400,2975974598257468,1), (122539921,2503294207560761,1), (124581121,1801048169942636,1),
  (137781000,1897547423307343,0), (137848921,1309785303097886,0), (146013721,1073434654313636,1), (150028200,2506366895568343,0), (155199121,2701284279840761,1), (157240321,1856114158795511,0),
  (159213600,2962981499764093,1), (160234200,2680226927789218,0), (161322721,2023787001257636,1), (170440200,1710694292593093,1), (178672921,3129437811146261,0), (179625600,3167777480778718,1),
  (180714121,2427191773528136,1), (184796521,2309016449136011,0), (201058200,231337221275968,0), (202146721,1699578257899136,0), (204187921,1854876720843761,1), (206229121,1867251100361261,0),
  (210311521,319834941697886,0), (211264200,1691514004340968,0), (214326000,2272491122687593,0), (221538121,1102514446179761,0), (223511400,1014016725757843,0), (225620521,2270655872631761,1),
  (233717400,2474193508822843,0), (235758600,193595363747593,0)
])

set_option maxRecDepth 4096 in
private def orb229 : Orbit := (3287253918823875, 326655691768213, [
  (2008800,1287840531258088,1), (2251681,2639564410344476,1), (2870640,2468782565855413,1), (3204241,1511474725597451,0), (3891240,2043103910453413,1), (4474321,2341781841911126,1),
  (4911840,3046666089322663,1), (5443081,1783218063988976,1), (6515521,924915387157376,1), (9084960,1814287883864263,0), (11369041,417579576250451,1), (12214800,175383812634838,1),
  (13410241,1859194790039201,1), (13478281,134989996002476,1), (14097240,1216495358684413,0), (21432600,1677937935079213,1), (22793281,1030855789324976,1), (24303240,2819596225176538,1),
  (25906921,756623825719376,0), (26344440,2825783414935288,0), (26678041,2940096840892826,1), (26875681,2198997215776976,0), (29989321,2782309752734126,1), (32626800,808952043930838,0),
  (33647400,2670058723362838,0), (34071721,2949982595196251,0), (34910881,1980009982061726,1), (35529840,1567309018005538,1), (36550440,1999174863166288,1), (39702960,2764640230808263,0),
  (40723560,2910657909114763,1), (42184681,2863501395866726,1), (42865200,2600447928108838,0), (43075681,3029976084121601,1), (44225881,2732951691957101,1), (45894600,2993030028769588,0),
  (46069441,1485488528610701,1), (49380721,2185245941014751,1), (50349481,1626682163092601,0), (50929560,1512353023637263,0), (52193041,93370832891951,0), (52970760,2804856964240138,0),
  (56100600,165484309020838,1), (56962440,1775198593899538,1), (57983040,2349988522487413,0), (60425881,2420537892884726,0), (61135560,828668555295388,1), (62467081,2575836355829351,1),
  (64508281,2588210735346851,0), (66306600,339344341241713,1), (71584441,2783560939996451,1), (72462600,1260921345339463,1), (72854521,183690054059126,0), (73382760,2295032528119138,1),
  (73483200,2264483524208713,0), (73625641,1366694485242701,0), (74403360,2441050206425638,0), (74503800,1981728952233838,0), (77708041,2677759995121826,1), (78395040,1411391836085038,1),
  (83588760,1611348059777263,0), (83899681,2991615507617351,0), (85730400,729441745062838,1), (86718600,401216238829213,1), (89621640,159104628914038,1), (90204721,288872279957876,1),
  (90642240,1305590891210413,1), (90975841,1328952627714326,1), (93017041,1198402923804701,0), (94815360,359060852606263,0), (95255881,1470146262196226,1), (95936400,3047163028690588,0),
  (96328321,611843585364626,1), (96924600,2861861605884088,0), (96957000,2764408456715713,0), (97099441,3224088850819451,1), (98369521,3196851466570376,1), (98965800,152491210527463,1),
  (99208681,368865768883226,1), (99827640,2048053662260413,1), (100410721,1922909095243751,0), (103291081,3109172113033601,1), (104000760,958599540229138,0), (106041960,2394027564259138,1),
  (108523681,2265200146195601,1), (110033640,1364369193918538,0), (110367241,874812899422076,0), (112408441,887187278939576,0), (113678521,574101727836251,1), (114647281,2588171451602351,1),
  (116348400,3251959009705213,1), (120573241,507912546728201,1), (121843321,2624536413886001,1), (122682481,1368715633897226,0), (123301440,2976750845048788,0), (125433360,3167426284102888,1),
  (127915081,2668604918466101,0), (130847281,1561137235394351,1), (133069921,119961999544001,0), (135111121,132336379061501,0), (136079881,2003482019400476,1), (137152321,1573951592850251,0),
  (137680560,488991837540013,1), (137923441,1041867022908326,0), (139193521,1872174139222001,1), (144115081,212329867986851,0), (147987000,1775695533267463,1), (148907160,2523958549192888,1),
  (150238681,2107466091091976,0), (152898840,1494300178852288,1), (153232441,562978535581076,1), (153919440,3069558691430038,1), (156543721,2549052698829251,0), (158092560,2980573153388638,1),
  (159213600,523408326096463,1), (159356041,2172266591831951,1), (163506481,3045444058518476,0), (164125440,242012971681288,1), (171460800,3133164966337213,0), (172821481,2512069017569726,1),
  (173469600,2950957138410088,1), (173712481,2678543705824601,0), (174331440,415873003902163,0), (174862681,1238126646243101,0), (175352040,2276979683334163,0), (175935121,3095381554526876,1),
  (176903881,2393893693177601,1), (178747441,3147367697810951,0), (178945081,2263343989267976,0), (179625600,13583889975463,0), (180788641,1015880825921576,1), (181666800,1306087830578338,1),
  (182655000,406165990636213,0), (182829841,885331122011951,1), (189731160,1933081927232263,1), (190852200,2048550601628338,1), (191062681,3212498182004726,0), (191772360,2510965450699513,1),
  (191872800,2194568279934838,1), (192212881,2629625622985976,1), (193881600,2441132702289088,1), (195764040,1481307080358913,1), (195922800,446382724068088,0), (197367721,1081451288053751,1),
  (198336481,1952128344402851,1), (199408921,379205250435626,0), (200957760,680794720061263,0), (201450121,2392516797932876,0), (201978360,255116064659263,1), (206990640,229019873187913,0),
  (211604281,889169143849601,0), (212184360,2715761431714138,0), (216334800,3223812206770963,1), (217355400,82575966253588,0), (217530241,3096632741789201,0), (219571441,1679766287035451,0),
  (220841521,2938845653630501,0), (221810281,2237357792281226,1), (222390360,1031608379382388,1), (223511400,2147545637768338,1), (224431560,1037795569141138,1), (224532000,1578942898939213,0),
  (225520200,2679958226976838,1), (226965121,1260879791057501,1), (227561400,1971524999599963,1), (230464440,728944805694913,0), (233036881,3020037296763101,1), (233717400,1035088919145088,1),
  (233927881,3186511985017976,1), (235758600,326655691768213,1)
])

set_option maxRecDepth 4096 in
private def orb230 : Orbit := (3792985290950625, 2655952353943709, [
  (16912681,1475098157258443,1), (35040481,2818042425799318,0), (42865200,2112241155451709,0), (59670961,2011017122846218,1), (65658481,2465372609550568,0), (78148681,3078532180122193,0),
  (78994440,1993218662000309,0), (80008441,3282124567641868,1), (88588080,3742108756715534,1), (92936041,3550997624132368,0), (111647041,2126119551870493,1), (113286600,1360354818461459,0),
  (120906961,2789889125938093,1), (123554041,3363240211837993,0), (126894481,3244244612642443,1), (128595600,2838855201965834,1), (131453280,1054536306816659,1), (181784928,2449277387979179,0),
  (195751080,733706720941784,0), (197037241,603848766970243,0), (217183680,2770624777057034,1), (227655241,2395040202128368,0), (239063281,2962133689712068,1), (258273241,2207282789833993,1),
  (264737041,3661018549714243,1), (289305961,1344942348433093,0), (300299281,3246268480940818,1), (319923961,1981746955910593,1), (321489000,1711454040386834,1), (340261441,3582679208614993,1),
  (364354200,1827392457712334,0), (369019681,3356241812755318,0), (370879441,3230009392366243,0), (392153281,1198784608468318,1), (400483440,883807944489059,0), (401497441,2382602364254368,1),
  (410077080,488836787797409,0), (411777961,1913211930890593,0), (430255681,3310551796075318,1), (432115441,215896104507493,0), (433136041,2216071772209243,0), (434775600,1900068140493959,1),
  (445043041,154944353089243,1), (448383481,530685965756818,1), (452942280,1759162032803534,0), (463754041,2523051571777993,1), (473013961,2856996337936843,0), (479001481,3311351824641193,0),
  (494372041,2170381755529243,1), (516666481,2963894659104943,0), (517240080,3417281294381159,0), (523969441,2456134734848743,0), (538672680,2815600887226409,1), (589004328,3730596793248929,1),
  (591170281,3194153305665193,1), (621788281,2346746277553318,0), (629272681,1018197990458443,1), (642978000,602043322875584,1), (644060041,2150313050286118,1), (652406281,180040017806443,1),
  (659890681,2644477021662193,1), (683024281,816844625283943,0), (685843200,2696930587653584,1), (692368441,1011187957343743,0), (702648961,376885120025593,0), (708636481,831240606729943,1),
  (721126681,1279487773347193,1), (731566080,39075686103659,1), (753604441,1295322748572493,1), (754625041,2141111588593618,1), (756264600,1450307038800209,1), (766532041,1564195805062993,0),
  (771573600,455121362988959,0), (774431280,1804138142972909,1), (776919481,1120588048671193,1), (809397241,146948600170243,0), (838729080,1813133365006784,0), (860161680,881628149943284,1),
  (882041281,1163089282937068,0), (920143681,3439768874498443,1), (932283961,1524846789110593,1), (943277281,3096348113709568,1), (964467000,2790880684451834,1), (973895281,1259466661871443,1),
  (996167041,2052507858330493,0), (999507481,449300623545568,1), (1007332200,3236643909686084,0), (1011997681,2711584233660943,1), (1024137961,1786136571999343,0), (1026785041,215626406492368,1),
  (1030125481,2240492058703693,1), (1035131281,2697988280780818,0), (1042615681,1369439993685943,0), (1043461440,3777271032052184,0), (1053055080,413876604181784,1), (1054755961,1598379159704968,1),
  (1060743481,2052734646409318,1), (1073233681,1676419793254693,1), (1077753600,1825107956878334,0), (1088021041,1654148025401743,0), (1093062600,5360261295209,0), (1095920280,3663150696640409,1),
  (1106732041,229269953139868,0), (1157063689,3294320399667658,1), (1160218080,2517759090993659,0), (1161504241,2852654275438993,1), (1181650680,596779452203909,0), (1222740241,498190603397743,1),
  (1229204041,962451939551743,0), (1241632681,231473015749693,1), (1272250681,3671788490451568,0), (1285956000,3495506410438709,0), (1315008961,3218233032313093,1), (1320996481,3672588519017443,0),
  (1326002281,1986223489687693,1), (1328043481,1204115110414318,0), (1328821200,2786882807992334,0), (1345626961,1876088792338093,1), (1348274041,3109089494055493,0), (1358661481,3325131353481193,0),
  (1364104681,1294479810070318,1), (1364950440,29261851270934,1), (1374544080,3262363581575534,0), (1389279481,1488249901643068,1), (1399242600,880609643321459,1), (1409510041,1579187841786118,1),
  (1412850481,2284754262362443,1), (1414551600,380161179373334,1), (1417409280,3378301998901034,1), (1419897481,475930469576818,1), (1452375241,2800539100163368,1), (1481133481,3233751320121193,0),
  (1481707080,2562735201163034,0), (1488436441,747042548412493,0), (1489457041,1757743792387993,1), (1503139680,1466317582145159,0), (1553471328,2486257745229554,1), (1603802976,3163413119347049,0),
  (1607445000,3540482520608084,0), (1626217441,644240010882493,1), (1639145041,1737675087144868,1), (1650310200,3161683726070459,1), (1667115961,1801128608722468,0), (1680150481,1436134726367443,1),
  (1686439440,1888274404938434,1), (1696033080,2152952864064284,0), (1697733961,3592320043880593,0), (1716211681,3175623465567193,0), (1720731600,3564184216760834,1), (1730999041,1009490446307368,1),
  (1736040600,3228648156767084,1), (1738898280,454854837891659,1), (1764957481,2186949070406818,1), (1803196080,628762463879909,0), (1824628680,2006030904177659,1), (1874960328,1466799248057054,1),
  (1877126281,3059224975157068,0), (1927457929,1656981634565233,1), (1928934000,1606509783324959,1), (1960634041,2322364519346743,0), (1963974481,2698106132014318,1), (1971021481,3198055994589943,0),
  (1971799200,2217185412513584,1), (1976464681,837579643270318,0), (1991252041,1969694703097993,0), (1999598281,3792406961568943,0), (2007082681,2463858674474068,1), (2007928440,1603425707199059,1),
  (2017522080,548804934689909,0), (2019222961,3682272264219343,1), (2032257481,1338329534411818,0), (2034117241,2201571537748993,0), (2037700681,3100663281951568,1), (2042220600,1960036287386459,0),
  (2057529600,2119237439255834,0), (2060387280,994568159924159,0), (2064735241,859427297773993,0), (2115066889,1395820883668033,0), (2117064481,3243530706131818,0), (2146117680,1556269802483909,0),
  (2156589241,3759315543932743,1), (2206920889,2721545273898658,0), (2236717681,3446907939604693,0), (2250423000,1321661085585584,0), (2259851281,794713523454568,0), (2282123041,3731615971320493,1),
  (2290469281,2915729766521443,0), (2293288200,1107774695002334,1), (2321087281,1078848314683318,0), (2329417440,2472963837140309,1), (2339011080,1253430660676784,0), (2361049441,1415259042357493,0),
  (2363709600,2664662013373334,1), (2377317481,2059873711515568,0), (2379018600,515089509881459,1), (2381876280,544807058230409,1), (2386224241,784467114158368,1), (2391667441,1062589226108743,0),
  (2422285441,215182197996868,1), (2438553481,200147251337443,0), (2446174080,1213451896081784,0), (2447460241,2387901137022118,1), (2467606680,1931070720562034,0), (2478078241,715932089138368,0),
  (2484542041,355631405520493,0), (2534873689,587186911377658,1), (2539314241,1659716496184618,1), (2539728961,160571447306218,1), (2550722281,1072423156087693,1), (2571912000,2191199215526834,0),
  (2572994041,1370727140683618,1), (2600964961,2093830278078718,0), (2606952481,2548185764783068,0), (2611958281,1026733139407693,0), (2614777200,3296612056578584,1), (2621302441,396514451695618,0),
  (2650906440,3012677159172809,1), (2660500080,1298406770846159,0), (2680678681,477056855404693,0), (2685198600,2709638123542709,0), (2692818961,1695470445149968,0), (2700507600,1219715235868334,1),
  (2703365280,919607976308534,1), (2714177041,1503593074605493,1), (2743774441,964784034153118,1), (2767089481,295312122388693,1), (2767663080,1753165218114284,0), (2774392441,2920887873265618,1),
  (2789095680,986572407005159,1), (2810975281,2527364624741443,1), (2836649041,1577125445199868,0), (2860803241,3398792756067118,1), (2861217961,250523667644968,1), (2872211281,997462972472068,1),
  (2891835961,557503467213718,0), (2893401000,2730912537559334,0), (2894483041,3109803400566118,1), (2897823481,1011858953918068,1), (2922453961,204833650964968,1), (2925101041,3746608008043618,0),
  (2935488481,2643350635834318,1), (2936266200,208252491614834,1), (2940931681,1272348708240943,0), (2964065281,928927947452068,0), (2966106481,1301206395859318,0), (2971549681,3393364951307818,1),
  (2972395440,2562916057479059,0), (2981989080,3157419324513659,1), (2996724481,1608186195428068,0), (3002167681,1556483499469693,1), (3014307961,1620510261534343,0), (3021996600,1264691346037709,0),
  (3024854280,3768094953702284,1), (3034645441,3221442514238743,0), (3044925961,3411701696692468,1), (3050913481,73071892446193,1), (3057960481,408109351067443,0), (3066284041,416313458923618,1),
  (3088578481,2034388382271193,1), (3138910129,842033555803108,1), (3151674241,2522115561019618,0), (3158138041,2161814877401743,0), (3163082281,1440085009059568,1), (3213324961,1966754919187468,1),
  (3246590041,3176910612564868,1), (3257755200,253228601784209,1), (3277208041,1834766372589868,1), (3280548481,561383945713693,0), (3293038681,1504368324194068,0), (3293884440,2937716975557184,1),
  (3294898441,2202697923576868,0), (3303478080,2872570626774284,1), (3318213481,3017437647401818,1), (3325516441,2839502531054368,1), (3328176600,490816688520209,0), (3338444041,1789076355909868,0),
  (3343485600,3123703899705209,0), (3346343280,2658684236191034,1), (3356134441,837708675261868,1), (3357155041,364198283647993,0), (3366414961,3501653917031218,1), (3379449481,1157711187223693,1),
  (3381309241,2020953190560868,0), (3410641080,1678205034498659,0), (3418391041,1143070286739868,0), (3432073680,2065999051070159,0), (3449009041,1779874894217368,1), (3473163241,633118933905868,0),
  (3523494889,779719564998658,0), (3536379000,2655952353943709,1)
])

set_option maxRecDepth 4096 in
private def orb231 : Orbit := (5478756531373125, 2766865421149849, [
  (8647679,3687728565848837,1), (8803080,2261975023338049,1), (24199560,4972282336000999,1), (30352439,3886007373650912,0), (42327479,4940015773019837,1), (57879360,1998100218969874,1),
  (64032239,5138294580821912,1), (64780679,2122369556885087,0), (64936080,4610013536783674,0), (76007279,713546448817712,0), (97297200,2088543183932224,1), (121069080,1479295518856174,1),
  (125083559,3320987312320187,0), (132140279,4626943971227087,1), (154593479,1809297755092337,1), (166403160,3980888296990624,0), (176298239,2007576562894412,0), (177202080,3827334032301799,0),
  (181216559,1755628303356437,0), (192598560,1058884813591624,0), (198751439,4668686878132787,1), (222536160,850170279063124,1), (224532000,1201506412186099,1), (232431239,442217553930662,0),
  (237349559,190269294392687,1), (246985200,1044970511289724,0), (276922800,836255976761224,1), (277337639,285681653034287,1), (278669160,3198208792508749,0), (293482559,4103666816802062,0),
  (300539279,5409623475708962,0), (321829200,523184174968474,0), (338544360,2780779723451749,0), (345445679,5253087574812587,1), (345601080,5392693041265549,1), (349615559,2538307807838312,0),
  (359251200,262291006807849,1), (360997560,2624243822555374,0), (377962200,2871222688414099,0), (392931000,2766865421149849,0)
])

set_option maxRecDepth 4096 in
private def orb232 : Orbit := (5478756531373125, 3718334531188787, [
  (7409761,273427948373599,1), (22453200,900688315054037,0), (48573961,2725823729083474,1), (61051320,1901027262687062,1), (61546921,2270130328696249,0), (68108040,3206983921593962,1),
  (72345841,2116576064007424,0), (113014440,3050448020697587,1), (117679921,4618168842141874,0), (119675761,4969504975264849,0), (130656240,836583136591712,1), (134719200,3248726828499662,1),
  (142128961,4812969074368474,1), (143875321,1696165358742874,1), (184611841,1333896559525549,1), (224532000,2935655026706912,0), (225280440,5398486534143212,0), (229450320,2683706767168937,0),
  (229945921,3835489337659999,0), (231015121,5393394256104874,0), (256141321,913485854260999,0), (273105961,1160464720119724,1), (281413440,3833127525179462,0), (310527961,899571551959099,0),
  (325571400,1213760116846787,0), (340465561,690857017430599,1), (341716320,5031745280614562,0), (348773040,858945408148337,0), (353010841,2899255568489299,1), (392931000,3718334531188787,1)
])

set_option maxRecDepth 4096 in
private def orb233 : Orbit := (5478756531373125, 2961127466076799, [
  (15396480,192678247366624,1), (29714159,4575260312775662,0), (30462599,1559335288838837,0), (43587720,3100767428463724,1), (49076280,2697252661708624,1), (64142399,2811622496009837,0),
  (69783120,178763945064724,0), (74620559,4418724411879287,0), (90765479,2757953044273937,1), (102536280,3889907144728624,1), (112266000,2178447961594924,0), (130753559,2853365402915537,0),
  (141980159,1444542294848162,1), (142728599,3907373802284462,0), (144627120,5135734140116599,0), (158669280,759189126801124,0), (198113159,5357939817257537,1), (211986720,4666126437427474,1),
  (214802280,3107227640246749,0), (216503399,128149909214837,1), (217475280,4262611670672374,0), (232541399,3594302000491712,0), (238182120,1744122954028474,1), (266221199,4846589207662712,0),
  (268119720,1535408419499974,1), (269866080,3897361235247499,0), (272636399,4041547431624212,1), (299152559,3636044907397412,1), (313026120,1222336617707224,0), (328769399,2476188422660462,0),
  (366512159,661862790366287,1), (369159120,3570375131152849,0), (371430479,409914530828312,1), (382132080,3114681730765624,0), (392931000,2961127466076799,0)
])

set_option maxRecDepth 4096 in
private def orb234 : Orbit := (5478756531373125, 4517205690402424, [
  (13650120,4865560187317849,0), (15153599,3576359150191337,0), (56133000,1386487672474924,1), (75456479,4774976905626437,1), (88494120,4343773850996599,1), (99720720,1526127634861849,0),
  (101467080,3888080450609374,0), (105209280,1122612868106749,0), (112266000,3734526185920549,1), (125916120,4082880682835974,1), (131589479,3209617896662687,1), (145061399,3710532779531087,1),
  (149124359,643919940065912,1), (159595920,1108698565804849,0), (161099399,1697928339434837,0), (182804159,1896207147236912,1), (183552599,4359038654673212,1), (183795480,3314115480655999,1),
  (187722479,1644258887698937,0), (194779199,2950215546605837,1), (214802280,4663305864572374,0), (217475280,339933363624874,1), (224532000,2951846681438674,1), (257327399,579814761603587,0),
  (270935280,1532587846644874,1), (273365399,4045966852880462,0), (280665000,5299885194884299,1), (295070159,4244245660682537,1), (299988479,3992297401144562,1), (313460399,4493212284012962,1),
  (325999080,2322721441645624,1), (339976559,4087709759786162,0), (350448120,2517521673872224,0), (351203159,2678886651718787,1), (356121479,2426938392180812,1), (383201280,749908342162999,0),
  (392931000,4517205690402424,1)
])

set_option maxRecDepth 4096 in
private def orb235 : Orbit := (5478756531373125, 2807450562343937, [
  (4532641,3770427600019099,0), (7056720,4113407221250837,0), (13471920,3308365445212337,1), (34470241,3561713065490599,1), (36216601,444909349864999,0), (38212441,796245482987974,1),
  (56133000,1242091553380187,1), (62412001,3001662397839124,0), (96091801,27480280807999,1), (96121080,1337503912021787,1), (107347680,5407437335327537,0), (116798641,2987748095537224,0),
  (163480680,3842078326363787,0), (164229120,826153302426962,1), (175455720,4896086725732712,1), (185933880,1024432110229037,0), (202869241,5127072074454349,0), (204615601,2010268358828749,1),
  (205684801,3568173277273624,0), (206611441,2361604491951724,0), (215414521,1856714094139924,0), (219613680,2276719317400037,0), (260748601,4358306872274374,1), (271547521,4204752607585549,1),
  (275746680,711360308436287,0), (285197641,4553107104500974,0), (286944001,1436303388875374,0), (294136920,960326931766712,1), (303908641,1683282254734099,1), (317950801,2785493772791749,1),
  (320653080,554824407539912,0), (332628120,1608832806908837,0), (354332880,1807111614710912,1), (360041641,4031320768179724,1), (366307920,2861120014079837,1), (388012680,3059398821881912,1),
  (388761120,43473797945087,1), (392931000,2807450562343937,0)
])

set_option maxRecDepth 4096 in
private def orb236 : Orbit := (5478756531373125, 4367082001359587, [
  (537721,542570702879224,0), (50869369,4806932308910569,0), (62548200,1996681216357337,0), (78586200,5462833307634212,0), (89064360,1591178692130537,1), (100290960,182355584063162,0),
  (101039400,2645187091499462,1), (110807881,4887311596647499,0), (114550081,2121844014144874,0), (122744160,2843465899301537,0), (153967921,2212286979107224,1), (165194521,4873397294345599,1),
  (177739801,1603039314031174,1), (191389921,1951393810946599,1), (193136281,4313346626694124,0), (213305400,4993225604945087,1), (217475280,2278445837970812,0), (223073881,4104632092165624,0),
  (235010160,5191504412747162,0), (280276081,2531818992682999,1), (280665000,2019043487913962,1), (281202721,1325250207361099,0), (305402281,3530667122212249,1), (313596360,808499187648662,1),
  (324822960,4878432610954412,1), (333593521,959999771936224,1), (383925169,5224361377967569,0), (392931000,4367082001359587,0)
])

set_option maxRecDepth 4096 in
private def orb237 : Orbit := (5478756531373125, 1241406911474749, [
  (16086719,4954865028440837,0), (22501919,4149823252402337,1), (31006800,2590597295391124,1), (33679800,3745981325816749,0), (78634919,2584464243438587,0), (82697879,4996607935346537,1),
  (84324240,1018778074644349,1), (87139800,4938635808836749,0), (112266000,458727406992874,0), (116377679,770138611144412,0), (117126119,3232970118580712,0), (138830879,3431248926382787,1),
  (144199440,601349005587349,1), (145945800,2963301821334874,0), (150805919,4485257325751712,0), (166652640,444813104690974,1), (177428999,4431587874015812,0), (199405800,4155956304354874,0),
  (200332440,2949387519032974,1), (202078800,5311340334780499,1), (206938919,2919898316787962,0), (240618719,4172185523958962,1), (247033919,3367143747920462,0), (255538800,1025238286427374,0),
  (265268520,4792535634666799,1), (289694999,1300869856088312,1), (303166919,1801784738956712,1), (319204919,5267936830233587,1), (329683079,1396282214729912,1), (336798000,4372124929402249,1),
  (352884719,1041467506031462,0), (366735600,4163410394873749,0), (370477800,1397942812371124,0), (375337919,3702577821269837,1), (377534520,4009856130184924,1), (392931000,1241406911474749,0)
])

set_option maxRecDepth 4096 in
private def orb238 : Orbit := (5478756531373125, 2927526115218724, [
  (5488560,2524011348463624,1), (12545280,5135924666277424,1), (15451679,4209927381487337,0), (26195400,5522631819724,0), (37156439,4408206189289412,0), (57879360,2158760913038749,0),
  (59875200,2510097046161724,0), (98207759,2590898920787687,0), (115081560,585947813556124,0), (115742639,25200964190912,0), (116008200,4858135559607349,1), (117754560,1741331843981749,1),
  (167812679,1526454794692337,0), (171875639,3938598486600287,1), (180944280,1222527143868049,0), (183850679,4992606885969212,1), (194594400,1570881640783474,1), (205555439,5190885693771287,0),
  (250727400,3918920154229099,1), (283480560,2151306822519874,0), (284141639,807880468672787,0), (286153560,3306690852945499,0), (296116679,1861888868041712,1), (322739759,1808219416305812,1),
  (336211679,2309134299174212,0), (340540200,3292776550643599,1), (362727839,1903631774947412,0), (373954439,494808666880037,1), (374702879,2957640174316337,1), (392931000,2927526115218724,0)
])

set_option maxRecDepth 4096 in
private def orb239 : Orbit := (5478756531373125, 3400736137278499, [
  (16964640,3647715003137224,1), (18400079,1108577890948037,0), (31933440,3543357735872974,0), (33679800,426554020247374,0), (40736520,3038467338061174,0), (52079879,2360865098119037,0),
  (84324240,3178107300448099,1), (85759679,3613152305290037,1), (86508119,597227281353212,0), (120187919,1849514488524212,0), (129230640,2865035498655349,1), (130666079,3456616404393662,1),
  (141892679,2047793296326287,0), (142203600,2409342098268124,1), (142641119,4510624803762587,1), (143272800,3967247016712999,1), (153867719,3101801695695212,0), (160282919,2296759919656712,1),
  (164345879,4708903611564662,0), (166652640,2604142330494724,0), (196590240,2395427795966224,1), (198025679,482434287362537,0), (198336600,4757380611713749,0), (224532000,1835377128314749,1),
  (274863648,2457340123369969,0), (310291679,2830472800808162,1), (311040119,5293304308244462,0), (312598440,4326037240354849,0), (315209999,2578524541270187,0), (322266719,3884481200177087,0),
  (335051640,4169501339458474,0), (366735600,843983089304374,0), (392931000,3400736137278499,1)
])

set_option maxRecDepth 4096 in
private def orb240 : Orbit := (5478756531373125, 3272455069613749, [
  (1995840,3623791202736724,1), (10798920,3118900804924924,0), (32076119,3906136364332712,0), (81152399,1034820696462062,0), (88209119,2340777355368962,1), (110519640,127822749384349,0),
  (110662319,5001887670607337,1), (123064920,2336221300443049,1), (133115519,2184241454472587,0), (136715040,2684575797358474,1), (144342119,775418346405212,0), (155426040,5293507478964724,0),
  (166652640,2475861262829974,0), (188500079,3634807469445662,0), (193418399,3382859209907687,0), (222785640,4823899776275599,0), (224532000,1707096060649999,0), (225601200,3265000979094874,0),
  (233406479,3478271568549287,1), (245381519,4532279967918212,1), (250727400,4263849108624124,0), (267692040,4510827974482849,1), (280665000,4055134574095624,0), (284407200,1289666991592999,1),
  (289539479,1912912559585537,0), (300766079,504089451518162,1), (301514519,2966920958954462,1), (306860400,1133131090696624,0), (319156319,753056074848587,0), (323219279,3165199766756537,0),
  (345672479,347553550621787,0), (362993400,3481169604142249,1), (392931000,3272455069613749,0)
])

set_option maxRecDepth 4096 in
private def orb241 : Orbit := (5478756531373125, 1513753255344349, [
  (50331648,3482667460879444,0), (56133000,3861791768789974,1), (59875200,1096324186287349,1), (107577839,4338290945015537,0), (114012360,3093026566609999,0), (115081560,4650931485054874,1),
  (118804439,2929467836948162,0), (119552879,5392299344384462,1), (130779479,3983476236317087,1), (137194679,3178434460278587,0), (140207760,171023083210999,1), (153232679,1165830020182337,0),
  (163710839,2772931936051787,1), (186912479,2418117227353337,0), (213305400,2766040462515349,1), (224532000,5427150777753724,0), (243045479,852758218389587,1), (252473760,4867100110102249,1),
  (283480560,737533962645499,1), (306860400,4853185807800349,1), (308606760,1736382092174749,1), (332109839,3555611440533662,0), (342286560,4240956506516749,1), (343336439,2146788332466287,1),
  (355311479,3200796731835212,1), (361726679,2395754955796712,1), (364739760,4084420605620374,1), (365789639,4807898647704662,0), (392931000,1513753255344349,1)
])

set_option maxRecDepth 4096 in
private def orb242 : Orbit := (9861761756471625, 7741692896147284, [
  (5200200,966837961549534,1), (6123600,5995049227252159,0), (8262000,9312119508151534,1), (9078480,2104538414388484,0), (12140280,3160691706207109,1), (18506761,7656748050922118,1),
  (27079801,7225377180942068,1), (39696480,5805715328072734,1), (39803400,6464656929941284,0), (41941800,9781727210840659,0), (42758280,2574146117077609,1), (50349481,9300931857412343,0),
  (53032320,9138589459384459,1), (64297800,5480893758300034,0), (76438080,3043753819766734,0), (82804561,4850238776353118,1), (89773920,9378033703048084,1), (91377601,2703778905247568,0),
  (106239600,2375661069616909,1), (107056080,6744930733450984,0), (108523681,3556126166412968,0), (114647281,1777927829748218,1), (120391920,216043108291084,0), (133795800,9737179444577659,1),
  (140735880,7214538436140109,0), (147102361,6331452004597868,1), (147948120,1574749979312584,1), (154071720,685650810980209,0), (155675401,2898675382648193,0), (162275400,1117068821453659,1),
  (164413800,4434139102353034,0), (165337200,6889716866367409,1), (168292080,9430789807724359,0), (172821481,9753834147752843,0), (178945081,7118091310525343,1), (195031800,2132504512098034,0),
  (198910080,6700382967187984,0), (205033680,9670234051387984,0), (211400161,6097576231717118,1), (212245920,9604484848218334,0), (218369520,8286613429604584,1), (219973201,9096383363988068,1),
  (226573200,9146803690359409,0), (229635000,2056284226831909,0), (232589880,7169990669877109,1), (235651680,508243456630984,1), (237119281,5661008122339718,0), (248987520,2983573087379959,1),
  (257191200,1699902096727909,1), (259329600,5016972377627284,1), (262391400,3071719917476284,0), (263207880,1866950327652484,0), (266269680,7639598372566234,1), (275697961,4577383707992243,0),
  (282667320,3453180790069084,0), (284271001,5003557338574943,0), (293825880,9427077493869109,1), (293932800,224257339266034,1), (301417081,3712043348333468,0), (307540681,3648934012794218,1),
  (313285320,1151546199814084,0), (327612600,693865041955159,0), (333629280,8578813777944484,0), (339995761,9488774938487993,1), (340841520,1652708570272834,0), (343903320,3566406362654209,0),
  (348568801,3054592564568693,0), (360369000,6425795485694659,0), (364247280,3275773435719859,1), (365714881,905534073764468,1), (371459520,9641607986770834,1), (371838481,9417869743852718,0),
  (387925200,2639235353339659,1), (391910400,3578332907484409,0), (408201120,2591923975651084,0), (412866601,248083289999693,1), (422421480,1475301215923609,1), (427728600,7365010891072909,0),
  (430012681,2386747302009218,0), (436136281,7468904969846468,1), (453146400,261380477818534,0), (458346600,5920920801380659,1), (468591361,7305934391600993,0), (472498920,1188669338366584,1),
  (477164401,1729296518244443,1), (485902800,3849449670151159,1), (486719280,72046578639109,0), (489781080,2414516621301859,0), (489888000,3073458223170409,0), (494310481,2152871529128468,1),
  (500434081,4662395695277468,1), (506178720,1658277041055709,0), (532889161,7500830869001618,1), (536796720,1929275952488959,0), (541462201,1495420745363693,0), (553262400,4788665075529409,1),
  (558608281,632679005403593,0), (564731881,6143608923522218,1), (567414720,1342730363359459,1), (570476520,2398883655178084,1), (578680200,4116618416495659,1), (584696880,1282260895450609,1),
  (587758680,1480869686706484,1), (597186961,3836777093869868,1), (604156320,2868491357867209,1), (605760001,9836989978110443,0), (609298200,6102706329054409,1), (612360000,4586226119184784,1),
  (614498400,7903296400084159,0), (615421800,1354656908189659,0), (618376680,1751868598139734,0), (622906081,5544070235899343,0), (628650720,7029995189602459,1), (629029681,5909733150641468,0),
  (634774320,2281945768737709,0), (642978000,6572314031743534,1), (648178200,8372904102773284,0), (661484761,9605712824928368,1), (668454120,2751553471426834,0), (670057801,4886619452134568,0),
  (676657800,7041921734432659,1), (684919800,5610942594467284,0), (687203881,7882827964706843,1), (693327481,4389540626916593,1), (699072120,6452730385111084,1), (707275800,7741692896147284,0)
])

set_option maxRecDepth 4096 in
private def orb243 : Orbit := (9861761756471625, 3237832376463833, [
  (50331648,8943295736789198,1), (56065079,9192720887955679,1), (64297800,1288867602457583,1), (111177479,7622412127184929,1), (120362879,2215426997013304,1), (128595600,8344120084360208,1),
  (175475279,7505474240744554,0), (181598879,8760236323819054,0), (192893400,9825333312604958,0), (212216879,9031235235252304,0), (245896679,9500842937941429,1), (257191200,9591457539724208,1),
  (279576479,108688884158929,1), (307132679,2753712506024554,0), (313256279,578296586848054,1), (337750679,4739800418583304,0), (343874279,9853512754190179,1), (374492279,3692927911402804,0),
  (385786800,3120894490023458,0), (402048479,5909179282987054,0), (405110279,5679015823961554,1), (450084600,5459652218830958,0), (469408079,6848394688365304,1), (514382400,938053943136458,1),
  (536767679,7787610093743554,0), (561262079,6375074671820929,0), (564323879,9146316964765054,0), (578680200,1132950420537083,0), (594941879,6844682374510054,0), (598003679,9615924667454179,1),
  (642978000,7330658401876958,1), (662301479,7783897779888304,1), (689857679,8285060150347054,1), (692919479,336996186256804,0), (695981279,8253505482577429,0), (707275800,3237832376463833,0)
])

set_option maxRecDepth 4096 in
private def orb244 : Orbit := (9861761756471625, 8524513788966323, [
  (2047799,7305355382350099,0), (12859560,3160962730901123,0), (14635199,3453004798893724,1), (17146080,1658960545066973,0), (17765039,5552153292310699,1), (20758799,4278994631686849,1),
  (20826839,1463039580752824,1), (32665799,5003720792095099,0), (35727599,7774963085039224,0), (37292519,4322428703793274,0), (48314999,3922612501582849,1), (51376799,1977360041431849,0),
  (55724760,1432880631282248,0), (64297800,1001509761302198,1), (67910519,8881150118040274,0), (77157360,1640770207176248,0), (81443880,6999124025844098,0), (85056599,2446967744120974,0),
  (112680839,6134986567584949,0), (118804439,6960976400378074,0), (120022560,8488133113184873,0), (121866239,2871862688820199,1), (128595600,6341673242079323,0), (129146519,8994375690625399,1),
  (141455160,6552161437671998,1), (145741680,7194020503244723,1), (146292599,3417737817268849,1), (149354399,5331435609650224,0), (168949919,428211469636024,1), (176910599,1544875477295224,1),
  (183102239,5128949512812199,0), (184320360,107584584957998,1), (192893400,6536569719479948,0), (194941199,7383313973310349,0), (196506119,71829339532024,1), (199567919,7988338635852649,1),
  (210039480,3529966728112973,0), (244338239,6099719585960074,1), (248618160,9735470568548873,0), (257191200,2872515944348198,1), (260803919,8959108709000524,0), (270050760,4369320890784998,1),
  (271826399,1698936502288099,1), (274888199,2755089794106724,0), (274956239,4226857245986449,0), (277949999,2953698585362599,1), (289856999,6251058247459099,1), (312915960,8215278044823998,0),
  (321489000,8641451675406698,0), (323536799,6720665950148224,0), (326598599,6919274741404099,0), (328163519,36562357907149,0), (331225319,1950260150288524,0), (334348560,4564217368185623,0),
  (338635080,7349937685165223,0), (342247799,3694305199484974,0), (345377639,7508542694027449,1), (355719719,7826852983149274,0), (358781519,8025461774405149,0), (369803999,6339328821350599,0),
  (377213760,3264907518848123,0), (385786800,6692486901400448,1), (393958199,7858490146782349,1), (398646360,900163593053873,1), (402932880,4543428410596223,1), (403551839,4850525973668449,0),
  (426141119,8964677179783399,1), (434101799,8795024436598474,1), (437231639,5320133676357574,0), (441511560,5603665247655623,0), (443355239,6574895759432074,0), (450084600,3885977626831448,0),
  (455194199,7542943469086099,0), (458255999,8599096760904724,1), (462944160,6669099324112373,1), (467230680,6024641638840973,1), (470911439,5789741379046699,1), (490438919,9705283793905774,0),
  (498399599,102641544530599,1), (498467639,1145636746128949,1), (505809360,1082066971961123,0), (507653039,7315502373554449,1), (514382400,5367190855076198,1), (516430199,3368446538857474,1),
  (522553799,8482158874464349,1), (527241960,4720134550106123,0), (531528480,5790765865960223,0), (535141199,342085788194224,1), (547048199,4068217700572099,1), (570107160,1276963449361748,1),
  (578680200,5133315082195448,1), (585354719,3427761064678024,1), (588416519,196191853682899,0), (591539760,1913625275537123,1), (593315399,2400563820930349,1), (595826280,4270573342235348,0),
  (596377199,8173211865844099,0), (599438999,1511464652597974,0), (599507039,2554459854196324,0), (602568839,1037979644326699,0), (612910919,5644012436262274,0), (617469599,4777269646924849,0),
  (619034519,3897368767367149,0), (633186839,3024067556885449,0), (634404960,7474671430701623,0), (642978000,3613122558470573,0), (651149399,5246877349613974,1), (660124080,9181964572731098,0),
  (660674999,3339779226308599,1), (663804839,3723838718600074,0), (678705599,2746633968103099,0), (680270519,6583227841640524,0), (681767399,5946648511328599,0), (691292999,1038144636053599,1),
  (694422839,993431878063699,0), (698702760,3381845405288498,0), (707275800,8524513788966323,0)
])

set_option maxRecDepth 4096 in
private def orb245 : Orbit := (16436269594119375, 14288657626780727, [
  (1028160,15763124526636677,1), (1595160,1558711771604177,0), (10206000,5867892365121977,0), (13576799,14621564684683051,0), (13842360,7604214884878802,1), (17560919,6272699151124501,1),
  (20412000,13168776280446977,0), (21189719,9603332144812501,0), (24048360,12046617131661302,0), (27223560,8823366253564052,1), (31646160,14083302507136052,0), (34254360,5055092704273802,0),
  (34360200,183514894099727,0), (38071199,2801557369567051,1), (43419359,9364111818492526,0), (43918200,4831616648020352,1), (44308199,15672286998824551,0), (54772200,6209837719122227,0),
  (58483199,8673200450620801,1), (59632319,15587788319134126,1), (64720199,5107660485758926,1), (67116719,14596394280123751,0), (68934359,8485530872750026,0), (70022880,14113954958240327,1),
  (78359400,437464660419977,0), (78668399,9334336049619676,0), (80228880,2120087610903452,0), (86751000,2740267942073852,0), (97985160,4369414585898552,1), (98552160,5886651007849802,0),
  (99080399,13062117879266551,0), (104183399,7741134686741551,1), (107163000,8766590767096352,0), (107940719,12761892516654376,0), (113974560,8708903243027177,0), (117369000,3204307173980102,1),
  (118397160,8251876159514177,0), (119492399,14646038457506551,0), (124180560,13865925906945302,1), (128603160,15552760074839177,0), (131059199,2394577776547051,0), (134386560,9732883148100302,0),
  (135273359,5057827746402526,1), (137473319,16081241254734751,0), (137781000,6372148330460102,1), (140875200,6301074215723477,0), (141151799,938594533207426,1), (144592560,1312117886441552,0),
  (145007399,189669586187176,0), (150238919,5848876652650126,0), (151081200,10743476462505977,0), (161287200,3751952035118477,1), (165110400,13186169158324352,1), (165646199,11271820149295801,1),
  (166795319,4608620092232251,0), (174279719,3617226053221876,0), (175210560,6063879621161552,0), (178297319,9244396571316001,1), (185522400,10637046977719352,0), (187391880,7317327008253452,0),
  (194942160,5124251736466052,1), (197398199,9686180907233926,1), (198709319,7255215063877876,0), (205715160,12513131239471052,0), (207490799,16091022252386176,0), (211573199,3401714776165801,0),
  (215921160,3377745560676677,0), (216921359,2103444636599401,0), (217810199,16272444405423301,0), (217962360,14985532267067552,1), (219121319,15985339813474126,1), (227902799,15531081579219301,0),
  (231343560,7629238630125302,1), (234738000,12129328400976977,0), (235515719,508163199450001,0), (236989919,11151298275898876,0), (238222199,14283262897985176,1), (244636319,2243591359290376,1),
  (245972160,8756132124852302,1), (248038200,15071415698751602,1), (248314799,14256520488916801,1), (251755560,15084802289419052,0), (253546319,4194078378396001,1), (257401919,586671762833251,1),
  (257745359,10273628713028776,1), (278656200,16250075347793477,0), (279304200,12471273754977227,1), (282479400,6389541208337477,1), (294370319,14508123706232251,0), (302105160,10321491133816052,1),
  (302891400,6698900696274977,0), (303672359,7405866259848151,0), (304561199,9426318937366426,1), (305872319,1993010174061001,1), (312311160,5473827957835427,1), (314782319,3943497193166626,0),
  (318637919,8196915166095751,0), (318736199,6714954891976426,0), (322517160,10630850621753552,1), (323084160,12148087043704802,0), (326284319,5006171586572251,1), (331387319,1114429228318501,0),
  (333290160,13017387204809177,0), (335331360,3901181814266927,0), (338921399,14522294662331551,1), (339148199,12586597973030176,0), (340297319,3064916247424126,0), (344152919,1601370883268251,0),
  (344496359,16290670753413151,1), (353702160,13326746692746677,0), (355743360,7069022970746927,0), (360893880,9946882655722202,0), (365797199,12034219420679551,0), (366055200,11642190327304727,0),
  (369230400,4131216946393727,0), (372211319,15716197058968501,1), (379436400,12146721278854352,0), (379745399,539245807556551,1), (379972199,5749753289611426,0), (381121319,1230414483954751,1),
  (381305880,15973205480744702,0), (388605719,239020444944376,1), (396025200,6594965729264102,0), (399848400,7453737846842477,1), (400384199,3760571782173301,0), (401404799,4697312311648051,0),
  (409017719,3966802274591251,0), (409268160,6943285525538552,1), (411923880,13578763044108452,0), (418446000,14198943375278852,1), (421945319,6542116891841626,0), (425800919,2934710276278876,1),
  (431247359,15876129039576901,0), (432136199,10035757128603301,1), (432288360,8943741467648177,1), (433447319,4746309616704751,0), (446212919,5947871688790126,0), (449841719,5705402596800001,0),
  (450659160,14081583843314177,0), (451659359,16030808783545651,0), (459270000,1954494842712602,1), (460865160,7090059415926677,0), (462364200,2598041145111602,0), (466187400,2027572428418727,1),
  (466496399,8700149099347801,1), (468056880,15144122053072202,0), (470253719,15864768180667501,0), (472071359,9753904773293776,0), (478262880,10296458877091577,0), (479374319,11168612586287251,0),
  (488468880,15453481541009702,0), (490665719,5300141667601876,1), (493372199,5497453440560176,1), (496699560,8077809887634677,0), (496805400,11781677083088102,1), (498475199,3749572333713301,0),
  (507011400,12650977244192477,0), (507320399,434063581657801,1), (508696319,5412954760869751,0), (512551919,3949409396713876,1), (513394200,1942199030684102,1), (516180719,4421560721859376,0),
  (517217400,7803314068211852,1), (519086880,10200557435830952,1), (526637160,146657575551677,0), (529292880,14642959682613452,1), (534211319,8107475900805376,1), (540610319,1627965978294751,1),
  (542626560,8773868735494052,1), (546021000,8271615586396352,1), (549763200,7280221547385977,0), (556227000,4853193244686977,0), (557004719,2587058958390001,0), (558478919,7513230697753876,0),
  (559969200,3861799205676602,1), (566433000,15727179245690102,1), (567461160,4338478637104802,0), (568028160,14431160064683552,1), (570175200,14735785206679727,1), (573350400,9368673077175602,1),
  (573659399,3437944209530926,0), (573886199,12221553777263926,1), (575035319,1985251634522251,1), (578890919,14099494195943251,0), (579234359,203977380663151,0), (580381200,598056607935977,1),
  (583556400,14525695741093727,0), (584337359,11319263782257526,1), (585425880,16208318691577202,0), (586537319,5906407696470376,0), (594071399,6451105622042176,1), (595447319,7856894715576001,0),
  (600145200,6830078940096602,1), (600793200,13055963187179102,1), (604749359,754637269191901,1), (605638199,7062812449523926,0), (610627799,923126558810551,0), (614174400,9272771635914977,1),
  (614710199,1096986591031426,0), (620557200,12856401765119102,1), (625161359,3767798681703151,1), (626202360,14026517854461302,1), (634367160,4717272143446052,0), (634895399,11048187612793426,1),
  (636142799,13622333538644926,1), (636271319,1020050032157251,1), (636408360,14895818015565677,1), (636455880,3403929485844077,1), (639998399,724861500319051,0), (640126919,3844227170815126,0),
  (640225199,3076887313831426,0), (642978000,4024109817014477,0), (643755719,28655993146876,1), (654212160,10655599380788552,1), (656554799,5916188694121801,0), (663390000,4333469304951977,0),
  (665641919,7253368727886376,1), (667026360,11072134744658177,1), (667132200,3342075265941602,1), (675191160,3906750285049802,1), (676690200,14421760774082852,0), (681049199,7673969304582676,0),
  (686053919,976464717634501,1), (687286199,4108429339720801,0), (691500359,1769336389626901,1), (701234399,6191243652174676,1), (701461199,16404094054178926,0), (704991719,6209658562138126,0),
  (712801199,13949154651012676,0), (713000880,5278647982745327,0), (729729000,1765785555070727,1), (730506719,9618800119209376,0), (731543400,2476143685928102,1), (732324359,3507936711835651,1),
  (733412880,9161109556360952,0), (738202799,9393389338539301,0), (743571360,11517612407288177,0), (747388199,2817025343963926,1), (750141000,645904208736977,1), (751736160,11498432119036052,0),
  (761942160,5936148525919802,0), (762470399,8799144135487801,1), (763983360,8968490226683177,1), (764089200,4096912416509102,1), (767573399,4907401777234051,0), (772804919,4135025089476376,1),
  (773148359,3102675782637526,0), (773647200,8745014170429727,1), (774189360,5550067884973802,0), (775348319,11267607622427251,1), (780451319,7375865264173501,0), (780759000,11114629280541977,0),
  (782354160,9103989682399802,0), (784129799,1523283965409301,1), (784501200,10123235241531602,1), (787570560,11056941756472802,1), (789545880,10726468565324702,1), (793216919,7862806919123251,0),
  (794601360,2286325287233177,0), (797776560,16213964420390927,0), (799751880,1591082886530327,0), (804541799,15970372052090551,0), (807982560,12080921661545927,0), (808397399,3072900013764676,1),
  (808624199,5424925827277051,0), (812154719,2376694506592501,1), (813628919,9446727497363251,1), (818294400,217819423984352,0), (824677200,13091514975951602,0), (828500400,8233323756444977,1),
  (828809399,6800681843411551,0), (830056799,9374827769263051,0), (830369880,12059807958335327,0), (834040919,9601407241332001,1), (838706400,15534207671769977,0), (847098000,7117704696389477,1),
  (850781880,8796065360594702,1), (858081719,10228238310446251,0), (862099319,10853065908591001,0), (869105160,6845665420456052,0), (874321560,5225515408850927,1), (879967919,16023710210914501,1),
  (885414359,4668034791601276,0), (889517160,5725784074122302,1), (900379919,8317565366391376,0), (901222200,4246927215818477,1), (901764360,8912805518854427,0), (905045400,5105699333396852,0),
  (915145560,6558854801861552,1), (915787199,5165063857409551,0), (920791919,7757624693224501,0), (922024199,1599523892547676,0), (925351560,996571208745302,1), (926238359,14267459702301901,1),
  (927127199,3424744871378926,0), (927326880,6383061354682202,0), (937348319,2944266047128501,0), (944832719,1952872008118126,0), (946650359,12278278194863776,0), (948850319,9723903777619126,0),
  (961714199,11587366826992051,1), (962863319,12784991358420376,0), (966062160,4742020902481052,1), (967062359,4572133350340651,0), (985656719,10123056084547501,0), (985907160,7821866471281052,0),
  (992577359,7266654490276276,1), (996680160,14496125557150427,0), (998179200,15006450206284727,1), (998721360,11811503920828802,1), (1002538199,3321281309302051,1), (1003871880,8972400268719077,1),
  (1006068719,8848494994245001,1), (1008385200,3727203276083477,1), (1008775199,16192010938559551,1), (1012102560,882108198208427,0), (1012989359,7421334234245026,1), (1018867799,13306786860948676,1),
  (1027954919,3924660637678876,1), (1028797200,7609664849699102,0), (1029445200,13120928679645977,0), (1031583719,7255293631366876,1), (1033401359,1144430223993151,1), (1034489880,12294921169167827,1),
  (1039279799,13461466604917426,0), (1043362199,5774502048646426,1), (1044695880,5303396741780327,1), (1051218000,5923577072950727,1), (1053032400,14494759792299977,0), (1053813359,7016073305046901,1),
  (1056013319,15181005144836626,0), (1062452160,10411205385317927,1), (1063547399,2862535561967176,0), (1064794799,5436681487818676,0), (1068877199,6325161937175176,1), (1070026319,13239749805688501,0),
  (1071630000,13379140732244477,1), (1073225160,12083121551237927,1), (1075266360,10113120332051927,0), (1081528319,10729322113416001,0), (1083431160,803874621036677,1), (1085578200,14686287688609727,0),
  (1090438319,12679809132521626,0), (1095784200,15555587849714102,1), (1098853560,11486951444705927,1), (1102248000,11699318712743852,1), (1103276160,6742201858379177,1), (1105884360,11291779981093802,0),
  (1105990200,10707924673733477,1), (1109059560,2351565765911552,1), (1113231719,4300910521563751,1), (1114705919,13514804763741376,1), (1119265560,6793968012694052,1), (1122352319,13182542852760376,1),
  (1126030799,11617684056809926,1), (1126402200,11731904578806602,1), (1131446880,186590811294077,1), (1135117919,7237900753489501,1), (1135960200,4946079658557227,0), (1136608200,3311139317147852,0),
  (1138746719,14141635832855626,0), (1139783400,4375610941864352,0), (1141652880,1055890972398452,0), (1146166200,7244620653932852,0), (1149989400,957188600154977,1), (1160195400,11831174601158102,1),
  (1168587000,1985430791506352,0), (1171957799,8749921603629301,1), (1175813399,4427894570930926,1), (1176040199,8923781635850176,0), (1177189319,2260581578786626,0), (1178793000,14288657626780727,1)
])

set_option maxRecDepth 4096 in
private def orb246 : Orbit := (49308808782358125, 1, [
  (17010119,45938548102734788,1), (19323479,27379989925500713,0), (20146439,17517094833000263,1), (47628119,20119405239471038,1), (51444839,45006572691467888,0), (51807719,19269609457510913,1),
  (53486039,31279673492705138,1), (56888039,4113785658620138,1), (78246119,30745903650124163,1), (86508119,6730031973452288,0), (112000439,27957977550890888,0), (162332087,44552196283383653,1),
  (212663735,19432038083120618,0), (250824719,18666358456032788,0), (277263119,25854930145832288,1), (281442719,46443746877940913,1), (285525119,49004006000111663,1), (311697839,20635232231751638,1),
  (313739039,2620610530175138,0), (316823519,29328536327628038,1), (340812479,47844120052566338,0), (369117119,34151951612316038,1), (372253439,5730498342581513,0), (372933839,37600506550244138,1),
  (377379119,35862414952526663,1), (403551839,22500669944014763,1), (403914719,24633902978347163,1), (432666479,45421835262015713,1), (482998127,29313043805659478,0), (533329775,43406675577378068,0),
  (568134119,42124145616465413,0), (573992039,16838772595782638,0), (576396119,35259163951048538,1), (577076519,7101057119318663,0), (608012039,2443244423757638,1), (633186839,45387084861631013,1),
  (662301479,6136273888832588,0), (664167719,19557313781292788,1), (668930519,36836691099871163,0), (696464039,27186847467292013,1), (699548519,34600022002083038,1), (699866039,32178878404310138,0),
  (721224119,45947828887372913,0), (729486119,41226708473362913,0), (730166519,25931769150074288,0), (755658839,47159714727512888,1), (805990487,47317663865886278,1), (856322135,5761236071503868,1),
  (889623119,15423328212579788,0), (893439839,40310495664576638,1), (893802719,14573532430619663,0), (895481039,26583596465813888,0), (929183519,18896934394375538,0), (929501039,40058264562078263,0),
  (979832687,49246417153347278,0), (985293839,46463655879653513,1), (985656719,12151247640069038,0), (989739119,36150119276308538,0), (990737039,24865620109467638,1), (1012095119,32202986838309788,1),
  (1021355039,1190338497610763,0), (1045026479,4976175809066963,1), (1048571039,32551140988128263,0), (1051655519,35676593020105538,0), (1101987167,36436555722005303,1), (1152318815,23937027191640518,1),
  (1202650463,12143854514747183,1), (1220054519,5152092345312413,1), (1250672519,32929480767220538,0), (1250990039,494279649751388,0), (1272348119,3543923875779788,0), (1276527719,11269573099447163,1),
  (1281290519,22117366663804913,0), (1306102439,30770055296242763,0), (1307145719,34759239018541538,1), (1308824039,27474551791073888,1), (1311908519,7017530057575538,0), (1312226039,17459553968243888,1),
  (1333584119,7646030685831038,0), (1337763719,45385737429194663,0), (1366515479,29728028438946338,1), (1370060039,3706462332835763,1), (1420391687,18481647276256028,0), (1470723335,31496233154048618,1),
  (1521054983,45412071362713283,1), (1534914479,48512336546511338,1), (1538459039,22490770440400763,1), (1563219119,41251751860481663,0), (1566355439,12830298590747138,1), (1569077039,3103211331357638,0),
  (1572161519,21235692123183038,1), (1572479039,25246132279630763,1), (1593837119,2569441488776663,0), (1596150479,14024940831238838,1), (1632717119,2043235731199163,0), (1657386479,976157630035088,0),
  (1685691119,8722601703853538,0), (1689507839,1451850384747263,1), (1691549039,11307424951460138,0), (1693953119,38303261312353538,1), (1694951039,27018762145512638,0), (1745282687,43612980878005403,1),
  (1795614335,18492822677742368,0), (1845945983,9475842045600158,1), (1856403479,19667657891218838,0), (1858269719,41664142789306538,0), (1862352119,7778760637560413,1), (1863032519,1059266319899288,0),
  (1887844439,26862844963592138,0), (1888524839,9424044388896638,1), (1888887719,48002918697145913,1), (1893968039,45710262406696388,0), (1918462439,16050730860176513,1), (1921184039,19186811109228263,0),
  (1949760839,662983690506638,0), (1955204039,4791282937203263,0), (2005535687,45942457822174778,0), (2009493479,8484312402278213,0), (2010996839,39066870523067888,0), (2016440039,28188141009916388,0),
  (2040111479,6247643304490088,0), (2090443127,21127391754833228,0), (2140774775,42432193190374943,0), (2179395839,8542369848274763,1), (2179758719,40689660402303413,1), (2183841119,8948139501964163,0),
  (2184521519,8660228938523663,1), (2209333439,15169056319554638,1), (2210013839,32032035767369138,1), (2215139519,6423559840735538,0), (2215457039,4002416242962638,1), (2239128479,16363698560046338,1),
  (2239951439,38658722238649013,0), (2245757519,47064115771084913,1), (2246075039,1765747145174513,0), (2270569439,49285220649302138,1), (2273291039,7400214618809513,1), (2301187439,25609939037445263,1),
  (2302230719,25311400256930288,1), (2303909039,45896909297752013,1), (2306313119,27871659379101038,0), (2307311039,16587160212260138,0), (2331805439,25517131191064013,0), (2332848719,14499286153514663,1),
  (2359287119,34551025351755413,1), (2361600479,26711773431555713,0), (2411932127,48218002113520103,0), (2462263775,18654822947498693,0), (2499381479,45588889385501963,1), (2502926039,272572016729513,1),
  (2529999479,45496081539120713,1), (2531865719,18183757654850288,1), (2533544039,6611347924568888,1), (2536628519,26887689967801163,0), (2536946039,22322685118621388,0), (2558304119,31803913098870413,1),
  (2566566119,33514376439081038,0), (2591235479,4577102069627588,0), (2592738839,20152631430569138,1), (2597184119,14126817330037913,0), (2627802119,41904205751946038,1), (2628482519,24465405177250538,0),
  (2650158119,12230738297064788,1), (2653294439,33118093809688388,0), (2703626087,25934942299304903,0), (2753957735,23812568432315618,1), (2804289383,15185380754974658,1), (2822736719,6582776857194038,1),
  (2827499519,28149876678586163,1), (2849175119,28778377306841663,0), (2851488479,3788235375386963,1), (2858117519,34488652586425538,1), (2882106479,1551566277598838,0), (2914227839,19178149043566013,1),
  (2914590719,42749994591967163,0), (2918673119,38878669959917288,0), (2943342479,16372979344684463,1), (2946887039,33228638266711388,1), (2950289039,18925917941067638,1), (2971647119,30551007172723538,0),
  (3006081839,25331309258642888,1), (3056413487,11846504978972528,1), (3106745135,34411018249395743,0), (3143182439,20913862010554013,0), (3143862839,14194367692892888,0), (3148308119,23175582352209788,0),
  (3148988519,27175394291583038,1), (3173800439,20821054164172763,1), (3203595479,22015696404664463,1), (3205098839,22584197005757888,0), (3205461719,44012181302752163,1), (3209544119,10126799151006038,0),
  (3210224519,3407304833344913,0), (3234213479,2628137295621338,0), (3236079719,1042148428233413,0), (3241160039,48058300920142013,1), (3264831479,30405525717529463,0), (3265654439,18398769373622138,1),
  (3266334839,45981055078471013,1), (3271460519,11797134146209913,0), (3271778039,28670741811098888,1), (3297315719,39446035260794663,1), (3302396039,7139321450648888,0), (3326067479,4493575007884463,1),
  (3376399127,24440631870643853,0), (3426730775,41652607280772443,1), (3464671439,22083240874957763,0), (3494466479,23277883115449463,1), (3496332719,32411200505095913,1), (3500415119,26396014621639163,0),
  (3501095519,4669491544129913,0), (3522771119,5297992172385413,0), (3525907439,26185347685009013,0), (3526950719,43037698915749038,1), (3536379000,1,0)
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

private def orbList_5 : List Orbit := [orb95, orb96, orb97, orb98, orb99, orb100, orb101, orb102, orb103, orb104, orb105, orb106, orb107, orb108, orb109]
private def orbList_5_ok : PLift (∀ o ∈ orbList_5, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_6 : List Orbit := [orb110, orb111, orb112, orb113, orb114, orb115, orb116, orb117, orb118, orb119, orb120, orb121, orb122, orb123, orb124, orb125, orb126, orb127, orb128, orb129]
private def orbList_6_ok : PLift (∀ o ∈ orbList_6, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_7 : List Orbit := [orb130, orb131, orb132, orb133, orb134, orb135, orb136, orb137, orb138, orb139, orb140, orb141, orb142, orb143, orb144]
private def orbList_7_ok : PLift (∀ o ∈ orbList_7, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_8 : List Orbit := [orb145, orb146, orb147, orb148, orb149, orb150, orb151, orb152, orb153]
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

private def orbList_27 : List Orbit := [orb200, orb201, orb202, orb203, orb204, orb205]
private def orbList_27_ok : PLift (∀ o ∈ orbList_27, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_28 : List Orbit := [orb206, orb207, orb208, orb209, orb210, orb211, orb212, orb213, orb214]
private def orbList_28_ok : PLift (∀ o ∈ orbList_28, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_29 : List Orbit := [orb215]
private def orbList_29_ok : PLift (∀ o ∈ orbList_29, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_30 : List Orbit := [orb216]
private def orbList_30_ok : PLift (∀ o ∈ orbList_30, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_31 : List Orbit := [orb217]
private def orbList_31_ok : PLift (∀ o ∈ orbList_31, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_32 : List Orbit := [orb218]
private def orbList_32_ok : PLift (∀ o ∈ orbList_32, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_33 : List Orbit := [orb219]
private def orbList_33_ok : PLift (∀ o ∈ orbList_33, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_34 : List Orbit := [orb220]
private def orbList_34_ok : PLift (∀ o ∈ orbList_34, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_35 : List Orbit := [orb221]
private def orbList_35_ok : PLift (∀ o ∈ orbList_35, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_36 : List Orbit := [orb222]
private def orbList_36_ok : PLift (∀ o ∈ orbList_36, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_37 : List Orbit := [orb223]
private def orbList_37_ok : PLift (∀ o ∈ orbList_37, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_38 : List Orbit := [orb224]
private def orbList_38_ok : PLift (∀ o ∈ orbList_38, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_39 : List Orbit := [orb225]
private def orbList_39_ok : PLift (∀ o ∈ orbList_39, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_40 : List Orbit := [orb226]
private def orbList_40_ok : PLift (∀ o ∈ orbList_40, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_41 : List Orbit := [orb227, orb228, orb229]
private def orbList_41_ok : PLift (∀ o ∈ orbList_41, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_42 : List Orbit := [orb230]
private def orbList_42_ok : PLift (∀ o ∈ orbList_42, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_43 : List Orbit := [orb231, orb232, orb233, orb234]
private def orbList_43_ok : PLift (∀ o ∈ orbList_43, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_44 : List Orbit := [orb235, orb236, orb237, orb238]
private def orbList_44_ok : PLift (∀ o ∈ orbList_44, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_45 : List Orbit := [orb239, orb240, orb241]
private def orbList_45_ok : PLift (∀ o ∈ orbList_45, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_46 : List Orbit := [orb242, orb243]
private def orbList_46_ok : PLift (∀ o ∈ orbList_46, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_47 : List Orbit := [orb244]
private def orbList_47_ok : PLift (∀ o ∈ orbList_47, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_48 : List Orbit := [orb245]
private def orbList_48_ok : PLift (∀ o ∈ orbList_48, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_49 : List Orbit := [orb246]
private def orbList_49_ok : PLift (∀ o ∈ orbList_49, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49)))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok.down (forall_append orbList_1_ok.down (forall_append orbList_2_ok.down (forall_append orbList_3_ok.down (forall_append orbList_4_ok.down (forall_append orbList_5_ok.down (forall_append orbList_6_ok.down (forall_append orbList_7_ok.down (forall_append orbList_8_ok.down (forall_append orbList_9_ok.down (forall_append orbList_10_ok.down (forall_append orbList_11_ok.down (forall_append orbList_12_ok.down (forall_append orbList_13_ok.down (forall_append orbList_14_ok.down (forall_append orbList_15_ok.down (forall_append orbList_16_ok.down (forall_append orbList_17_ok.down (forall_append orbList_18_ok.down (forall_append orbList_19_ok.down (forall_append orbList_20_ok.down (forall_append orbList_21_ok.down (forall_append orbList_22_ok.down (forall_append orbList_23_ok.down (forall_append orbList_24_ok.down (forall_append orbList_25_ok.down (forall_append orbList_26_ok.down (forall_append orbList_27_ok.down (forall_append orbList_28_ok.down (forall_append orbList_29_ok.down (forall_append orbList_30_ok.down (forall_append orbList_31_ok.down (forall_append orbList_32_ok.down (forall_append orbList_33_ok.down (forall_append orbList_34_ok.down (forall_append orbList_35_ok.down (forall_append orbList_36_ok.down (forall_append orbList_37_ok.down (forall_append orbList_38_ok.down (forall_append orbList_39_ok.down (forall_append orbList_40_ok.down (forall_append orbList_41_ok.down (forall_append orbList_42_ok.down (forall_append orbList_43_ok.down (forall_append orbList_44_ok.down (forall_append orbList_45_ok.down (forall_append orbList_46_ok.down (forall_append orbList_47_ok.down (forall_append orbList_48_ok.down (orbList_49_ok.down)))))))))))))))))))))))))))))))))))))))))))))))))

private def list_0 : List ℕ := [77415, 85575, 86865, 88125, 96203, 96833, 97785, 105189, 113925, 114893, 115103, 116475, 124553, 124665, 133539, 274575, 275753, 275865, 276383, 286785]
private def rows_ok_0 : PLift (checkRows orbitTable list_0 [
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(111,5,1),(211,26,22),(233,1,24),(124,6,9),(170,4,15),(158,3,10),(219,20,27),(42,0,2),(87,2,7),(77,147,110),(223,34,83),(190,154,100),(168,58,12),(165,242,346),(245,346,56),(229,87,96),(242,118,38),(230,34,58),(246,0,14),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(119,1,10),(210,20,23),(238,20,13),(145,3,8),(198,11,7),(162,40,0),(217,16,23),(39,0,2),(104,0,7),(77,189,28),(223,238,293),(190,31,159),(168,146,105),(165,179,331),(245,364,78),(229,140,168),(242,22,74),(230,48,71),(246,0,15),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(115,1,3),(204,6,9),(235,27,15),(142,4,12),(172,6,2),(156,28,38),(216,46,5),(64,0,3),(97,9,1),(77,13,90),(223,258,321),(190,52,7),(168,57,22),(165,338,130),(245,216,298),(229,88,114),(242,16,69),(230,214,236),(246,0,16),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(114,11,4),(207,16,22),(237,4,28),(126,2,14),(196,15,10),(155,27,35),(221,26,34),(58,3,10),(92,7,11),(77,59,132),(223,20,75),(190,68,36),(168,103,73),(165,250,54),(245,18,107),(229,106,141),(242,79,3),(230,282,16),(246,0,17),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(111,6,1),(211,6,20),(233,18,12),(143,9,1),(201,15,10),(158,0,8),(219,0,10),(66,0,7),(103,5,10),(78,113,79),(223,101,175),(199,77,57),(173,20,149),(165,212,60),(245,316,49),(227,121,18),(244,49,104),(230,254,278),(246,0,18),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(116,10,5),(208,15,23),(240,22,14),(125,5,2),(181,0,14),(157,1,9),(222,16,25),(44,9,5),(81,3,1),(78,127,101),(223,173,241),(199,5,144),(173,43,25),(165,168,18),(245,37,134),(227,129,31),(244,25,73),(230,285,19),(246,0,19),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(119,4,7),(210,7,18),(238,6,29),(145,9,4),(198,9,5),(162,34,44),(217,20,29),(53,0,1),(104,3,9),(77,151,117),(223,266,340),(190,89,76),(168,51,32),(165,210,65),(245,155,267),(229,53,112),(242,7,66),(230,88,117),(246,0,20),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(113,11,1),(214,21,5),(231,18,13),(140,5,4),(171,1,0),(164,43,0),(215,16,26),(71,2,3),(102,3,2),(77,207,39),(223,22,88),(191,25,23),(169,5,3),(165,123,28),(245,363,92),(228,3,22),(243,28,10),(230,118,145),(246,0,21),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(115,0,4),(204,17,10),(235,30,28),(142,5,7),(172,1,3),(156,19,33),(216,0,10),(20,2,3),(97,4,8),(77,16,154),(223,182,253),(190,25,35),(168,144,151),(165,97,53),(245,314,63),(229,145,72),(242,91,30),(230,5,42),(246,0,22),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(115,1,3),(204,13,9),(235,20,16),(123,5,9),(179,10,13),(156,16,30),(216,29,43),(14,6,8),(110,11,15),(78,128,83),(223,171,249),(199,44,51),(173,59,68),(165,167,129),(245,135,262),(227,19,109),(244,65,15),(230,131,155),(246,0,23),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(112,10,4),(206,21,16),(236,26,24),(147,10,1),(166,2,3),(160,5,15),(220,1,11),(37,0,2),(80,2,7),(78,86,32),(223,195,270),(199,16,31),(173,18,29),(165,33,362),(245,42,158),(227,123,59),(244,91,38),(230,36,74),(246,0,24),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(113,10,12),(214,14,8),(231,6,5),(152,4,8),(203,0,1),(164,11,23),(215,5,15),(55,8,2),(106,8,13),(77,103,47),(223,337,43),(190,66,69),(168,100,113),(165,166,139),(245,344,89),(229,109,43),(242,21,86),(230,245,277),(246,0,25),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(116,4,5),(208,6,10),(240,16,19),(125,6,0),(181,6,8),(157,34,45),(222,31,42),(44,1,4),(81,8,2),(78,140,15),(223,49,121),(199,68,92),(173,16,42),(165,124,143),(245,281,31),(227,124,81),(244,0,66),(230,216,253),(246,0,26),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(120,8,13),(213,16,19),(234,18,20),(149,1,10),(189,17,1),(163,41,2),(226,4,15),(19,5,2),(91,6,3),(77,143,178),(223,57,134),(190,90,107),(168,54,80),(165,347,368),(245,28,152),(229,92,42),(242,104,57),(230,79,112),(246,0,27),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(112,9,6),(206,13,17),(236,13,17),(130,1,0),(178,0,2),(160,21,32),(220,38,5),(68,1,0),(89,1,0),(77,37,168),(223,339,54),(191,22,32),(169,4,17),(165,42,114),(245,312,85),(228,4,45),(243,12,33),(230,81,122),(246,0,28),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(114,0,7),(207,21,15),(237,18,27),(126,3,17),(196,14,2),(155,39,15),(221,48,23),(76,4,3),(92,2,10),(77,184,99),(223,347,156),(190,94,17),(168,130,43),(165,223,50),(245,200,102),(229,167,130),(242,98,9),(230,200,275),(246,0,49),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(117,9,5),(212,2,19),(241,16,22),(128,10,6),(185,10,2),(159,19,42),(224,2,26),(74,1,6),(86,7,2),(78,45,143),(223,365,179),(199,89,13),(173,2,87),(165,156,358),(245,293,209),(227,147,113),(244,106,22),(230,228,17),(246,0,50),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(113,2,12),(214,4,0),(231,20,31),(152,2,12),(203,6,13),(164,29,2),(215,24,0),(55,7,5),(106,7,1),(77,1,150),(223,371,192),(190,103,39),(168,42,140),(165,4,213),(245,45,322),(229,111,83),(242,93,5),(230,92,159),(246,0,51),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(111,4,1),(211,4,0),(233,29,2),(143,14,7),(201,13,6),(158,17,42),(219,18,43),(66,3,6),(103,12,6),(78,61,7),(223,52,243),(199,17,105),(173,32,107),(165,116,324),(245,11,295),(227,8,125),(244,75,107),(230,262,51),(246,0,52),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(114,3,4),(207,8,12),(237,32,11),(126,13,8),(196,9,0),(155,33,11),(221,4,28),(28,1,0),(92,5,17),(77,139,181),(223,6,203),(190,156,93),(168,37,149),(165,248,149),(245,365,285),(229,89,80),(242,85,125),(230,246,31),(246,0,53),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_1 : List ℕ := [286883, 304103, 304215, 305475, 305783, 312375, 315233, 322539, 323633, 324585, 473739, 474833, 482475, 483443, 484283, 485235, 485333, 491925, 492639, 503925]
private def rows_ok_1 : PLift (checkRows orbitTable list_1 [
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(121,9,2),(205,8,13),(239,20,26),(135,15,13),(194,9,2),(154,8,34),(218,2,29),(18,3,2),(79,10,6),(78,41,75),(223,16,217),(199,112,52),(173,113,52),(165,259,161),(245,142,66),(227,71,62),(244,13,46),(230,14,95),(246,0,54),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(111,10,1),(211,25,10),(233,25,8),(143,15,6),(201,3,16),(158,0,29),(219,32,10),(66,8,5),(103,2,7),(78,80,87),(223,302,125),(199,82,49),(173,1,125),(165,67,72),(245,256,191),(227,0,29),(244,49,99),(230,192,278),(246,0,56),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(112,0,4),(206,2,15),(236,15,0),(137,1,7),(193,10,7),(160,8,34),(220,0,26),(49,1,5),(101,4,10),(77,51,64),(223,314,137),(190,98,74),(168,40,2),(165,298,306),(245,0,305),(229,116,149),(242,39,88),(230,56,139),(246,0,57),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(117,7,5),(212,10,0),(241,23,12),(127,3,12),(186,16,10),(159,5,32),(224,32,11),(72,5,2),(99,10,0),(77,98,120),(223,68,278),(190,115,88),(168,90,47),(165,205,221),(245,179,120),(229,137,1),(242,97,24),(230,124,195),(246,0,58),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(117,2,5),(212,1,12),(241,20,7),(128,3,8),(185,13,9),(159,13,40),(224,5,31),(63,3,2),(86,3,8),(78,11,29),(223,96,311),(199,54,23),(173,109,79),(165,79,99),(245,241,182),(227,75,108),(244,48,97),(230,90,169),(246,0,59),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(111,7,2),(211,24,19),(233,10,30),(124,15,8),(170,5,2),(158,48,26),(219,4,33),(61,5,4),(87,0,9),(77,101,195),(223,131,361),(190,137,111),(168,127,99),(165,232,290),(245,16,331),(229,8,58),(242,72,121),(230,66,149),(246,0,60),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(119,11,7),(210,8,1),(238,17,5),(132,12,7),(188,0,15),(162,37,16),(217,27,8),(51,0,9),(100,11,7),(78,76,8),(223,334,177),(199,106,86),(173,108,90),(165,170,245),(245,100,54),(227,76,126),(244,70,11),(230,265,68),(246,0,61),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(111,9,2),(211,14,13),(233,11,33),(144,2,1),(197,4,3),(158,16,46),(219,24,3),(45,1,2),(107,4,3),(77,33,24),(223,70,292),(191,42,39),(169,0,49),(165,75,195),(245,149,109),(228,10,32),(243,0,16),(230,235,35),(246,0,62),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(120,6,13),(213,22,23),(234,5,34),(133,5,2),(192,7,6),(163,5,33),(226,0,28),(13,3,0),(108,5,3),(78,59,62),(223,76,300),(199,116,110),(173,28,19),(165,218,340),(245,61,21),(227,13,77),(244,64,8),(230,11,105),(246,0,63),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(111,10,1),(211,9,10),(233,26,14),(124,4,3),(170,0,16),(158,41,22),(219,8,38),(73,1,0),(87,1,14),(77,55,72),(223,183,26),(190,47,40),(168,33,27),(165,257,17),(245,180,137),(229,93,166),(242,56,113),(230,110,188),(246,0,64),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(120,2,1),(213,8,2),(234,9,4),(129,7,8),(202,11,3),(163,4,49),(226,45,39),(52,0,6),(88,5,6),(77,115,202),(223,12,338),(191,46,15),(169,48,13),(165,112,43),(245,166,283),(228,15,44),(243,31,2),(230,255,94),(246,0,86),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(113,13,12),(214,13,3),(231,11,7),(150,10,11),(175,15,3),(164,44,37),(215,22,14),(21,6,2),(90,4,5),(78,120,36),(223,19,345),(199,133,35),(173,11,62),(165,247,184),(245,79,196),(227,34,112),(244,54,74),(230,25,154),(246,0,87),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(114,5,7),(207,11,9),(237,24,23),(126,15,21),(196,22,4),(155,39,32),(221,29,23),(76,1,2),(92,19,8),(77,129,105),(223,166,117),(190,96,5),(168,111,15),(165,81,63),(245,123,251),(229,32,136),(242,98,2),(230,153,275),(246,0,88),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(114,6,4),(207,7,6),(237,13,12),(151,4,6),(176,3,8),(155,36,29),(221,13,8),(29,4,3),(94,3,5),(78,55,42),(223,157,110),(199,123,34),(173,39,100),(165,152,141),(245,310,65),(227,68,15),(244,76,103),(230,261,107),(246,0,89),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(111,6,1),(211,21,20),(233,32,31),(143,5,11),(201,1,8),(158,17,11),(219,48,43),(66,9,4),(103,11,3),(78,22,17),(223,247,209),(199,29,97),(173,8,78),(165,344,337),(245,306,62),(227,35,131),(244,75,102),(230,205,51),(246,0,90),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(121,9,2),(205,12,13),(239,14,15),(122,4,9),(182,7,14),(154,6,1),(218,8,0),(59,1,3),(84,9,11),(77,217,219),(223,350,306),(190,106,21),(168,21,98),(165,11,12),(245,59,184),(229,113,60),(242,67,92),(230,6,142),(246,0,91),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(120,6,13),(213,22,23),(234,33,34),(133,8,11),(192,10,0),(163,30,24),(226,9,3),(67,1,4),(108,8,2),(78,103,105),(223,359,315),(199,66,139),(173,97,10),(165,25,29),(245,220,335),(227,100,50),(244,105,18),(230,72,191),(246,0,92),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(117,0,6),(212,13,17),(241,6,10),(127,4,14),(186,14,7),(159,16,11),(224,4,0),(30,1,2),(99,7,13),(77,215,84),(223,24,364),(190,155,79),(168,108,24),(165,171,217),(245,359,116),(229,35,160),(242,124,32),(230,44,174),(246,0,93),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(114,8,7),(207,28,5),(237,25,26),(134,2,4),(180,0,5),(155,8,4),(221,0,45),(54,2,1),(93,3,0),(77,74,149),(223,91,59),(191,29,6),(169,47,26),(165,305,345),(245,273,23),(228,17,8),(243,9,18),(230,38,168),(246,0,94),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(114,6,4),(207,20,6),(237,14,21),(126,1,22),(196,1,18),(155,27,23),(221,39,34),(58,7,6),(92,6,18),(77,167,155),(223,40,8),(190,81,13),(168,76,3),(165,341,88),(245,255,20),(229,169,153),(242,79,117),(230,171,16),(246,0,95),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_2 : List ℕ := [511539, 520275, 521453, 522083, 522825, 523133, 672653, 672765, 674025, 674235, 681893, 682103, 683685, 683783, 691089, 691343, 693135, 693233, 700793, 701633]
private def rows_ok_2 : PLift (checkRows orbitTable list_2 [
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(119,9,10),(210,14,3),(238,2,8),(136,2,3),(195,3,0),(162,10,6),(217,0,44),(70,3,1),(95,3,4),(77,27,97),(223,188,155),(191,11,45),(169,46,33),(165,119,282),(245,357,133),(228,18,20),(243,22,34),(230,113,247),(246,0,96),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(111,11,2),(211,12,7),(233,16,27),(124,5,10),(170,9,6),(158,48,45),(219,35,33),(61,1,3),(87,13,3),(77,42,200),(223,342,322),(190,148,105),(168,107,68),(165,89,311),(245,309,101),(229,39,63),(242,72,116),(230,2,149),(246,0,97),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(115,9,3),(204,21,19),(235,17,31),(123,2,8),(179,12,6),(156,25,20),(216,40,33),(25,4,3),(110,7,14),(78,104,71),(223,355,341),(199,141,108),(173,137,106),(165,23,243),(245,39,204),(227,30,52),(244,72,5),(230,33,176),(246,0,98),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(118,2,9),(209,23,21),(232,22,0),(131,2,6),(187,11,7),(161,26,23),(225,4,2),(48,2,5),(96,10,2),(78,118,96),(223,48,29),(199,71,37),(173,4,126),(165,351,204),(245,128,292),(227,42,64),(244,42,89),(230,70,201),(246,0,99),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(119,8,7),(210,10,6),(238,22,3),(145,7,10),(198,6,2),(162,28,26),(217,37,34),(17,1,0),(104,2,8),(77,126,102),(223,114,100),(190,19,142),(168,70,29),(165,160,19),(245,342,131),(229,2,36),(242,123,50),(230,241,101),(246,0,100),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(119,2,7),(210,22,21),(238,19,28),(132,4,11),(188,5,1),(162,37,35),(217,10,8),(51,7,8),(100,9,4),(78,33,18),(223,150,126),(199,114,79),(173,95,61),(165,34,264),(245,30,199),(227,106,135),(244,70,3),(230,211,68),(246,0,101),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(121,3,2),(205,15,5),(239,21,2),(135,4,14),(194,15,0),(154,14,26),(218,13,24),(31,4,6),(79,12,1),(78,0,47),(223,291,5),(199,4,32),(173,128,151),(165,58,91),(245,57,369),(227,48,87),(244,62,71),(230,52,223),(246,0,124),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(117,3,5),(212,18,9),(241,11,25),(127,11,1),(186,6,8),(159,23,33),(224,30,40),(72,7,3),(99,9,1),(77,163,6),(223,305,17),(190,22,57),(168,16,39),(165,280,318),(245,176,122),(229,4,47),(242,54,63),(230,189,83),(246,0,125),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(116,0,5),(208,1,22),(240,24,7),(148,12,4),(200,11,14),(157,19,32),(222,13,26),(69,0,5),(85,0,4),(77,201,69),(223,58,138),(190,48,72),(168,56,91),(165,190,236),(245,360,302),(229,27,74),(242,112,122),(230,259,151),(246,0,126),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(118,10,9),(209,13,2),(232,5,23),(139,3,8),(167,6,9),(161,0,12),(225,31,42),(50,1,4),(82,7,0),(77,206,81),(223,80,170),(190,14,51),(168,9,36),(165,57,102),(245,275,217),(229,144,18),(242,18,28),(230,173,63),(246,0,127),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(121,0,2),(205,11,7),(239,28,19),(135,7,0),(194,6,8),(154,8,22),(218,17,29),(18,5,6),(79,13,9),(78,112,73),(223,118,223),(199,78,119),(173,26,55),(165,293,3),(245,12,334),(227,96,2),(244,55,67),(230,24,203),(246,0,128),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(114,11,4),(207,26,22),(237,7,29),(151,0,5),(176,0,4),(155,42,5),(221,38,2),(40,0,1),(94,0,6),(78,66,25),(223,139,244),(199,55,95),(173,127,14),(165,150,239),(245,289,245),(227,49,110),(244,83,100),(230,225,129),(246,0,129),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(120,6,13),(213,26,23),(234,31,17),(149,0,15),(189,12,16),(163,27,43),(226,13,24),(56,1,0),(91,14,8),(77,94,43),(223,312,36),(190,70,102),(168,8,49),(165,148,249),(245,124,84),(229,146,44),(242,42,61),(230,67,242),(246,0,130),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(118,2,9),(209,23,21),(232,13,0),(131,4,3),(187,13,1),(161,2,16),(225,11,22),(34,6,1),(96,5,1),(78,150,130),(223,324,44),(199,28,63),(173,84,124),(165,158,260),(245,284,238),(227,127,40),(244,81,98),(230,126,9),(246,0,131),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(121,1,4),(205,3,6),(239,5,29),(153,1,0),(177,0,3),(154,30,42),(218,3,19),(33,0,1),(83,1,0),(77,148,186),(223,60,161),(191,17,33),(169,44,7),(165,62,209),(245,327,294),(228,26,5),(243,3,8),(230,96,270),(246,0,132),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(114,10,4),(207,24,27),(237,19,6),(151,1,2),(176,6,10),(155,36,0),(221,43,8),(29,0,1),(94,1,2),(78,19,51),(223,360,81),(199,128,24),(173,24,70),(165,8,162),(245,249,215),(227,97,25),(244,76,92),(230,204,107),(246,0,133),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(121,3,2),(205,0,5),(239,23,9),(122,10,11),(182,11,0),(154,6,19),(218,37,0),(59,4,2),(84,7,10),(77,165,12),(223,167,265),(190,112,8),(168,5,65),(165,240,35),(245,362,319),(229,148,65),(242,67,84),(230,243,142),(246,0,134),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(120,10,13),(213,5,12),(234,1,28),(133,0,1),(192,12,2),(163,30,47),(226,37,3),(67,6,3),(108,7,9),(78,64,109),(223,184,277),(199,76,130),(173,83,132),(165,251,47),(245,139,106),(227,128,55),(244,105,12),(230,10,191),(246,0,135),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(117,3,5),(212,4,9),(241,3,28),(128,9,1),(185,6,0),(159,13,28),(224,17,31),(63,0,1),(86,6,10),(78,85,27),(223,216,318),(199,20,87),(173,23,85),(165,110,317),(245,104,81),(227,99,45),(244,96,10),(230,106,286),(246,0,136),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(115,6,3),(204,16,0),(235,29,22),(123,7,12),(179,9,20),(156,44,3),(216,7,18),(25,6,2),(110,3,6),(78,49,1),(223,298,35),(199,83,151),(173,145,60),(165,303,140),(245,99,77),(227,61,11),(244,94,9),(230,49,227),(246,0,137),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_3 : List ℕ := [710243, 710565, 711083, 711825, 712133, 719693, 720015, 728175, 728889, 871215, 872685, 879375, 880089, 882135, 889539, 899453, 899565, 900825, 908439, 909533]
private def rows_ok_3 : PLift (checkRows orbitTable list_3 [
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(119,0,7),(210,12,24),(238,26,21),(132,6,13),(188,13,6),(162,37,3),(217,41,8),(51,3,4),(100,3,8),(78,137,6),(223,66,186),(199,72,148),(173,22,98),(165,203,100),(245,339,318),(227,101,65),(244,4,35),(230,283,180),(246,0,138),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(115,11,3),(204,28,12),(235,8,2),(142,10,0),(172,0,10),(156,28,45),(216,38,5),(64,0,1),(97,5,1),(77,88,114),(223,95,219),(190,71,149),(168,13,95),(165,291,180),(245,367,351),(229,11,138),(242,16,52),(230,55,236),(246,0,139),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(112,1,4),(206,18,12),(236,11,6),(147,0,5),(166,8,1),(160,22,36),(220,27,40),(37,4,1),(80,10,5),(78,111,135),(223,152,264),(199,135,59),(173,144,73),(165,21,296),(245,332,315),(227,63,32),(244,2,34),(230,224,133),(246,0,140),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(114,10,4),(207,10,27),(237,20,15),(126,11,0),(196,7,23),(155,27,44),(221,20,34),(58,3,5),(92,4,11),(77,121,162),(223,234,349),(190,85,1),(168,53,147),(165,200,107),(245,175,159),(229,34,165),(242,79,109),(230,120,16),(246,0,141),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(114,1,4),(207,25,14),(237,16,10),(151,3,7),(176,2,9),(155,36,2),(221,41,8),(29,2,5),(94,7,4),(78,28,67),(223,261,4),(199,15,103),(173,82,3),(165,69,348),(245,240,227),(227,130,98),(244,32,60),(230,85,272),(246,0,142),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(113,8,12),(214,22,16),(231,23,21),(150,2,15),(175,13,5),(164,20,38),(215,21,36),(75,2,4),(90,10,7),(78,50,139),(223,297,46),(199,124,58),(173,21,112),(165,301,246),(245,207,197),(227,102,88),(244,26,58),(230,177,78),(246,0,143),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(112,7,4),(206,7,0),(236,23,21),(137,0,11),(193,4,12),(160,8,24),(220,12,26),(49,3,4),(101,0,11),(77,160,93),(223,333,74),(190,113,63),(168,11,110),(165,7,334),(245,231,228),(229,13,161),(242,39,77),(230,230,139),(246,0,144),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(111,3,2),(211,2,3),(233,19,20),(124,13,14),(170,12,8),(158,48,14),(219,16,33),(61,0,2),(87,11,12),(77,204,210),(223,158,285),(190,158,97),(168,94,31),(165,321,323),(245,248,250),(229,71,75),(242,72,107),(230,238,149),(246,0,145),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(113,9,1),(214,9,11),(231,35,36),(140,7,8),(171,10,5),(164,43,7),(215,9,26),(71,2,1),(102,1,2),(77,61,79),(223,236,363),(191,31,13),(169,43,29),(165,68,76),(245,146,148),(228,27,28),(243,28,4),(230,233,145),(246,0,146),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(114,12,4),(207,4,18),(237,30,1),(126,7,6),(196,12,11),(155,46,24),(221,37,18),(58,2,9),(92,3,0),(77,31,50),(223,267,112),(190,132,130),(168,168,166),(165,46,176),(245,252,22),(229,37,30),(242,26,25),(230,244,184),(246,0,168),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(116,4,5),(208,21,10),(240,17,27),(148,1,0),(200,9,8),(157,24,5),(222,39,21),(38,0,3),(85,13,12),(77,86,116),(223,50,272),(190,124,122),(168,165,162),(165,187,333),(245,329,108),(229,6,3),(242,120,119),(230,219,163),(246,0,169),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(120,7,1),(213,28,21),(234,21,30),(149,2,4),(189,0,2),(163,35,15),(226,36,19),(43,0,3),(91,12,1),(77,80,182),(223,93,329),(190,12,27),(168,81,93),(165,350,164),(245,269,44),(229,97,107),(242,60,62),(230,256,193),(246,0,170),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(118,1,11),(209,3,22),(232,29,4),(141,5,0),(184,1,2),(161,25,5),(225,28,12),(27,2,4),(105,3,4),(77,137,38),(223,176,28),(191,37,40),(169,41,42),(165,106,299),(245,164,317),(228,35,39),(243,24,25),(230,251,190),(246,0,171),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(118,2,9),(209,1,21),(232,9,17),(139,7,10),(167,11,12),(161,0,32),(225,15,42),(50,0,3),(82,6,9),(77,157,95),(223,276,123),(190,24,41),(168,163,4),(165,289,117),(245,198,352),(229,9,28),(242,18,23),(230,121,63),(246,0,172),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(120,9,1),(213,15,17),(234,23,35),(129,5,1),(202,5,7),(163,4,36),(226,10,39),(52,3,5),(88,4,0),(77,2,5),(223,30,263),(191,1,10),(169,40,45),(165,198,70),(245,27,195),(228,37,49),(243,31,35),(230,147,94),(246,0,173),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(117,7,5),(212,16,0),(241,0,13),(128,2,11),(185,4,8),(159,19,2),(224,42,26),(74,1,4),(86,5,2),(78,99,14),(223,200,67),(199,115,147),(173,117,147),(165,108,45),(245,82,264),(227,80,136),(244,106,7),(230,69,17),(246,0,174),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(113,13,12),(214,29,3),(231,38,14),(152,9,3),(203,16,5),(164,29,9),(215,17,0),(55,7,1),(106,3,1),(77,75,177),(223,215,77),(190,125,6),(168,167,34),(165,325,267),(245,212,8),(229,41,103),(242,93,111),(230,209,159),(246,0,175),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(120,8,13),(213,7,19),(234,8,26),(149,11,5),(189,6,11),(163,22,8),(226,46,29),(19,0,4),(91,0,9),(77,113,18),(223,344,214),(190,151,32),(168,38,85),(165,238,186),(245,13,192),(229,62,121),(242,34,51),(230,273,222),(246,0,176),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(114,0,7),(207,3,15),(237,35,17),(134,1,0),(180,4,8),(155,8,41),(221,12,45),(54,3,0),(93,2,1),(77,180,166),(223,108,366),(191,34,49),(169,39,2),(165,13,5),(245,121,304),(228,38,12),(243,9,14),(230,212,168),(246,0,177),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(115,9,3),(204,5,19),(235,34,13),(123,15,14),(179,15,3),(156,44,24),(216,34,18),(25,1,0),(110,2,1),(78,12,10),(223,113,369),(199,93,143),(173,130,36),(165,155,154),(245,29,224),(227,93,16),(244,94,1),(230,280,227),(246,0,178),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_4 : List ℕ := [910583, 917175, 927803, 1069343, 1078539, 1079115, 1080375, 1080585, 1087275, 1088243, 1088565, 1096725, 1097439, 1097693, 1106175, 1107353, 1107465, 1107983, 1109033, 1115625]
private def rows_ok_4 : PLift (checkRows orbitTable list_4 [
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(121,8,2),(205,1,17),(239,31,13),(135,1,2),(194,4,10),(154,8,40),(218,45,29),(18,3,1),(79,4,6),(78,92,100),(223,232,99),(199,131,33),(173,63,121),(165,206,216),(245,303,119),(227,10,86),(244,13,30),(230,141,95),(246,0,179),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(119,3,10),(210,0,19),(238,9,25),(145,11,0),(198,10,0),(162,40,23),(217,39,23),(39,3,1),(104,10,1),(77,197,73),(223,269,144),(190,67,118),(168,79,148),(165,355,38),(245,80,279),(229,101,33),(242,22,49),(230,114,71),(246,0,180),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(111,8,1),(211,18,16),(233,4,28),(143,4,12),(201,14,5),(158,0,35),(219,25,10),(66,8,2),(103,0,7),(78,122,106),(223,130,31),(199,107,30),(173,116,41),(165,15,128),(245,35,242),(227,83,46),(244,49,80),(230,30,278),(246,0,181),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(116,6,5),(208,20,5),(240,1,30),(125,1,4),(181,7,2),(157,28,26),(222,0,46),(32,2,0),(81,0,5),(78,5,145),(223,204,193),(199,99,64),(173,143,118),(165,94,327),(245,287,272),(227,1,103),(244,108,93),(230,232,229),(246,0,207),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(116,7,8),(208,12,2),(240,8,4),(138,2,1),(183,1,0),(157,0,48),(222,36,35),(41,0,3),(98,3,0),(77,212,89),(223,127,120),(191,24,19),(169,37,30),(165,237,157),(245,235,225),(228,46,36),(243,19,17),(230,13,7),(246,0,208),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(114,3,4),(207,19,12),(237,0,31),(126,20,12),(196,19,16),(155,46,45),(221,19,18),(58,1,8),(92,1,12),(77,192,63),(223,87,82),(190,144,121),(168,158,136),(165,274,196),(245,172,162),(229,68,40),(242,26,20),(230,187,184),(246,0,209),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(112,0,4),(206,19,15),(236,9,4),(137,9,4),(193,2,14),(160,40,39),(220,42,41),(49,2,0),(101,8,3),(77,17,118),(223,226,220),(190,168,147),(168,25,10),(165,185,120),(245,356,343),(229,94,64),(242,90,82),(230,257,252),(246,0,210),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(116,9,5),(208,9,0),(240,23,20),(148,11,3),(200,12,10),(157,24,23),(222,22,21),(38,4,2),(85,11,3),(77,26,124),(223,246,239),(190,135,116),(168,153,133),(165,52,352),(245,270,258),(229,38,15),(242,120,115),(230,167,163),(246,0,211),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(120,11,1),(213,14,9),(234,25,24),(149,12,9),(189,5,4),(163,35,34),(226,20,19),(43,4,2),(91,11,5),(77,23,191),(223,294,290),(190,23,16),(168,62,55),(165,207,181),(245,193,190),(229,120,115),(242,60,58),(230,194,193),(246,0,212),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(120,12,13),(213,10,6),(234,14,13),(133,7,6),(192,9,8),(163,30,29),(226,5,3),(67,0,5),(108,1,0),(78,132,107),(223,289,287),(199,43,38),(173,141,136),(165,285,261),(245,9,4),(227,3,150),(244,37,36),(230,22,21),(246,0,213),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(117,9,5),(212,21,19),(241,18,17),(127,8,7),(186,13,11),(159,23,22),(224,41,40),(72,4,1),(99,8,5),(77,65,34),(223,323,319),(190,43,38),(168,156,150),(165,367,349),(245,36,34),(229,69,61),(242,54,53),(230,84,83),(246,0,214),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(121,6,4),(205,19,22),(239,16,18),(122,2,6),(182,4,5),(154,11,12),(218,44,46),(47,1,0),(84,4,8),(77,108,159),(223,143,151),(190,78,84),(168,61,75),(165,310,335),(245,52,58),(229,124,139),(242,80,81),(230,97,99),(246,0,1),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(120,0,1),(213,1,4),(234,27,29),(129,0,2),(202,8,9),(163,4,6),(226,38,39),(52,0,4),(88,3,6),(77,171,22),(223,227,231),(191,4,8),(169,36,38),(165,59,95),(245,324,330),(228,48,1),(243,31,32),(230,89,94),(246,0,2),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(121,7,2),(205,16,21),(239,3,6),(135,3,8),(194,13,14),(154,8,9),(218,28,29),(18,0,4),(79,11,14),(78,37,90),(223,133,140),(199,94,104),(173,140,150),(165,0,48),(245,243,254),(227,7,17),(244,55,59),(230,202,203),(246,0,3),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(114,2,7),(207,1,13),(237,3,5),(126,23,4),(196,13,17),(155,39,40),(221,22,23),(76,1,0),(92,14,8),(77,194,135),(223,7,18),(190,120,146),(168,60,88),(165,30,118),(245,286,300),(229,127,162),(242,98,108),(230,268,275),(246,0,4),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(117,1,5),(212,7,14),(241,2,4),(128,7,0),(185,7,11),(159,19,21),(224,24,26),(74,0,3),(86,4,9),(78,53,20),(223,23,38),(199,121,142),(173,99,123),(165,332,61),(245,10,26),(227,111,145),(244,106,115),(230,8,17),(246,0,5),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(113,3,12),(214,18,27),(231,3,10),(152,15,6),(203,4,8),(164,29,31),(215,47,0),(55,3,0),(106,2,14),(77,19,188),(223,39,47),(190,136,167),(168,155,1),(165,183,286),(245,130,147),(229,76,108),(242,93,102),(230,157,159),(246,0,6),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(111,5,1),(211,11,22),(233,15,17),(143,10,0),(201,11,17),(158,17,19),(219,41,43),(66,9,1),(103,8,3),(78,69,38),(223,85,92),(199,48,74),(173,122,139),(165,297,20),(245,95,113),(227,119,4),(244,75,84),(230,46,51),(246,0,7),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(120,4,13),(213,11,27),(234,10,16),(133,9,4),(192,3,5),(163,30,32),(226,1,3),(67,1,2),(108,6,2),(78,142,123),(223,196,211),(199,90,117),(173,51,76),(165,342,78),(245,2,19),(227,36,70),(244,105,114),(230,186,191),(246,0,8),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(117,8,6),(212,6,20),(241,19,26),(127,9,2),(186,9,12),(159,16,18),(224,44,0),(30,1,0),(99,2,13),(77,66,107),(223,240,251),(190,15,60),(168,59,97),(165,122,272),(245,143,168),(229,129,16),(242,124,14),(230,161,174),(246,0,9),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_5 : List ℕ := [1118175, 1126043, 1266825, 1268633, 1269375, 1269585, 1279133, 1286903, 1295889, 1296465, 1297935, 1306433, 1307385, 1307483, 1314075, 1316625, 1316835, 1324703, 1468035, 1477485]
private def rows_ok_5 : PLift (checkRows orbitTable list_5 [
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(121,7,2),(205,2,21),(239,4,10),(122,8,7),(182,9,13),(154,0,3),(218,5,9),(22,4,2),(84,6,0),(77,146,211),(223,21,42),(190,58,87),(168,19,63),(165,193,354),(245,171,206),(229,98,154),(242,59,73),(230,116,128),(246,0,10),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(119,5,7),(210,15,11),(238,7,14),(132,3,2),(188,4,10),(162,37,41),(217,5,8),(51,6,2),(100,1,0),(78,70,23),(223,84,105),(199,85,136),(173,138,44),(165,294,132),(245,202,236),(227,9,78),(244,4,24),(230,172,180),(246,0,11),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(112,2,6),(206,1,11),(236,20,3),(137,10,6),(193,1,9),(160,3,18),(220,18,31),(65,0,1),(101,7,1),(77,142,82),(223,178,295),(190,42,129),(168,45,159),(165,153,115),(245,161,340),(229,151,52),(242,114,89),(230,179,220),(246,0,31),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(121,5,2),(205,14,23),(239,1,22),(135,10,6),(194,5,16),(154,31,45),(218,40,7),(31,0,5),(79,3,0),(78,31,146),(223,254,1),(199,122,60),(173,111,50),(165,51,16),(245,347,156),(227,144,53),(244,86,63),(230,231,284),(246,0,32),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(111,0,1),(211,23,5),(233,5,22),(124,12,11),(170,1,11),(158,36,2),(219,28,44),(42,3,4),(87,8,6),(77,3,183),(223,335,78),(190,73,4),(168,14,123),(165,228,202),(245,194,371),(229,117,24),(242,47,19),(230,132,175),(246,0,33),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(115,9,3),(204,8,19),(235,18,37),(142,9,6),(172,13,7),(156,14,34),(216,50,14),(35,1,3),(97,13,10),(77,14,190),(223,356,97),(190,53,143),(168,138,71),(165,90,64),(245,91,282),(229,66,142),(242,76,55),(230,39,87),(246,0,34),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(115,1,3),(204,20,9),(235,26,11),(123,10,11),(179,1,16),(156,16,39),(216,23,43),(14,2,5),(110,9,12),(78,16,58),(223,224,352),(199,53,9),(173,46,146),(165,191,230),(245,110,301),(227,58,148),(244,21,6),(230,276,37),(246,0,35),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(120,4,13),(213,0,27),(234,6,32),(133,10,3),(192,4,1),(163,38,7),(226,27,44),(13,1,2),(108,10,4),(78,136,98),(223,274,41),(199,132,101),(173,88,53),(165,281,361),(245,353,181),(227,134,89),(244,40,31),(230,279,45),(246,0,36),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(118,7,11),(209,7,9),(232,7,27),(141,4,1),(184,6,5),(161,25,42),(225,39,12),(27,5,3),(105,2,5),(77,35,62),(223,194,332),(191,41,36),(169,31,25),(165,189,328),(245,24,234),(228,7,47),(243,24,23),(230,143,190),(246,0,37),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(117,2,5),(212,11,12),(241,21,14),(127,15,10),(186,2,0),(159,23,39),(224,23,40),(72,7,0),(99,6,1),(77,7,41),(223,132,282),(190,54,29),(168,142,114),(165,227,366),(245,337,173),(229,104,70),(242,54,45),(230,27,83),(246,0,38),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(118,8,9),(209,5,6),(232,19,8),(139,6,2),(167,3,1),(161,0,19),(225,25,42),(50,1,2),(82,3,0),(77,60,106),(223,296,61),(190,46,20),(168,134,112),(165,370,151),(245,53,274),(229,73,45),(242,18,13),(230,1,63),(246,0,39),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(113,2,12),(214,23,0),(231,32,24),(150,4,3),(175,12,11),(164,44,12),(215,44,14),(21,5,0),(90,3,1),(78,124,68),(223,53,201),(199,6,2),(173,105,101),(165,56,254),(245,165,17),(227,149,140),(244,54,50),(230,103,154),(246,0,40),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(120,4,13),(213,18,27),(234,7,2),(149,6,3),(189,8,7),(163,27,0),(226,7,24),(56,1,2),(91,10,8),(77,144,87),(223,145,299),(190,91,86),(168,132,128),(165,101,312),(245,288,132),(229,77,67),(242,42,40),(230,183,242),(246,0,41),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(118,0,9),(209,17,0),(232,24,16),(131,9,7),(187,8,5),(161,2,22),(225,5,22),(34,6,0),(96,3,1),(78,43,148),(223,159,310),(199,47,45),(173,45,40),(165,109,319),(245,67,290),(227,60,56),(244,81,79),(230,240,9),(246,0,42),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(114,8,7),(207,17,5),(237,8,2),(126,5,9),(196,20,21),(155,39,10),(221,5,23),(76,5,6),(92,13,15),(77,140,145),(223,205,357),(190,128,134),(168,44,48),(165,253,134),(245,221,71),(229,158,0),(242,98,101),(230,213,275),(246,0,43),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(120,3,13),(213,13,29),(234,22,15),(149,7,13),(189,14,15),(163,22,46),(226,11,29),(19,1,3),(91,13,2),(77,0,36),(223,362,128),(190,0,9),(168,7,17),(165,329,224),(245,244,96),(229,122,143),(242,34,36),(230,162,222),(246,0,44),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(121,0,2),(205,20,7),(239,32,27),(122,13,1),(182,6,8),(154,6,27),(218,31,0),(59,4,0),(84,3,10),(77,10,45),(223,9,160),(190,138,152),(168,131,145),(165,188,87),(245,144,6),(229,81,95),(242,67,71),(230,80,142),(246,0,45),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(119,0,7),(210,4,24),(238,0,27),(132,9,0),(188,2,3),(162,43,14),(217,30,3),(62,0,1),(100,10,5),(78,82,4),(223,71,235),(199,18,42),(173,86,104),(165,292,233),(245,169,38),(227,139,20),(244,14,19),(230,140,196),(246,0,46),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(111,5,1),(211,15,22),(233,34,3),(124,2,7),(170,14,7),(158,41,27),(219,2,38),(73,3,2),(87,5,10),(77,100,11),(223,320,206),(190,163,77),(168,120,20),(165,225,308),(245,163,174),(229,99,123),(242,56,17),(230,98,188),(246,0,68),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(115,1,3),(204,24,9),(235,23,32),(142,14,11),(172,17,9),(156,14,0),(216,27,14),(35,4,2),(97,12,3),(77,179,199),(223,181,65),(190,61,131),(168,118,35),(165,322,83),(245,25,50),(229,100,150),(242,76,48),(230,269,87),(246,0,69),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_6 : List ℕ := [1477583, 1484175, 1485465, 1486935, 1494593, 1494915, 1495433, 1496385, 1496483, 1503075, 1504365, 1513239, 1514333, 1664439, 1665015, 1666275, 1666485, 1674143, 1674353, 1674465]
private def rows_ok_6 : PLift (checkRows orbitTable list_6 [
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(111,8,1),(211,1,16),(233,7,13),(143,2,13),(201,2,9),(158,44,31),(219,30,15),(57,2,1),(103,4,9),(78,72,91),(223,190,73),(199,10,96),(173,33,110),(165,326,96),(245,178,211),(227,90,132),(244,116,88),(230,43,146),(246,0,70),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(116,1,8),(208,24,17),(240,18,29),(148,15,13),(200,6,0),(157,31,16),(222,29,14),(24,1,0),(85,6,2),(77,176,57),(223,229,116),(190,95,37),(168,28,143),(165,111,287),(245,320,354),(229,17,91),(242,12,110),(230,15,125),(246,0,71),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(121,3,2),(205,10,5),(239,24,30),(122,0,12),(182,1,10),(154,17,4),(218,4,39),(22,0,3),(84,5,1),(77,216,112),(223,252,141),(190,104,56),(168,125,50),(165,268,80),(245,170,213),(229,128,31),(242,6,103),(230,185,0),(246,0,72),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(112,8,4),(206,4,20),(236,8,16),(137,5,3),(193,3,11),(160,45,31),(220,3,35),(16,0,3),(101,6,2),(77,52,169),(223,33,303),(190,99,50),(168,117,46),(165,44,235),(245,268,291),(229,102,5),(242,95,75),(230,164,266),(246,0,73),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(118,10,9),(209,4,2),(232,1,12),(131,11,12),(187,0,10),(161,2,39),(225,34,22),(34,2,4),(96,7,9),(78,147,138),(223,72,354),(199,7,118),(173,119,69),(165,279,144),(245,5,47),(227,57,141),(244,17,112),(230,20,136),(246,0,74),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(114,11,4),(207,23,22),(237,9,22),(126,16,19),(196,5,24),(155,46,30),(221,31,18),(58,2,4),(92,16,0),(77,96,92),(223,104,13),(190,164,108),(168,124,66),(165,359,234),(245,33,75),(229,131,54),(242,26,8),(230,82,184),(246,0,75),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(117,1,5),(212,15,14),(241,15,24),(128,4,5),(185,12,5),(159,35,24),(224,21,10),(74,5,2),(86,0,1),(78,121,119),(223,162,64),(199,69,26),(173,94,49),(165,98,339),(245,1,41),(227,23,104),(244,16,111),(230,258,77),(246,0,76),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(116,3,5),(208,13,14),(240,0,9),(148,7,10),(200,3,15),(157,24,12),(222,33,21),(38,0,1),(85,8,12),(77,136,141),(223,257,165),(190,157,101),(168,116,64),(165,138,14),(245,117,160),(229,105,29),(242,120,99),(230,61,163),(246,0,77),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(112,0,4),(206,14,15),(236,14,25),(147,4,9),(166,6,0),(160,0,35),(220,28,17),(26,2,4),(80,1,3),(78,39,44),(223,271,180),(199,113,62),(173,30,129),(165,147,31),(245,280,311),(227,91,26),(244,39,27),(230,119,218),(246,0,78),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(120,5,1),(213,20,25),(234,36,12),(149,8,14),(189,13,10),(163,35,21),(226,30,19),(43,0,1),(91,7,1),(77,134,208),(223,313,225),(190,44,165),(168,26,161),(165,302,220),(245,51,94),(229,22,132),(242,60,43),(230,91,193),(246,0,79),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(117,4,5),(212,3,5),(241,27,9),(127,6,13),(186,5,3),(159,23,9),(224,7,40),(72,6,8),(99,4,12),(77,172,54),(223,343,248),(190,62,18),(168,121,82),(165,86,9),(245,276,313),(229,134,84),(242,54,37),(230,263,83),(246,0,80),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(120,7,1),(213,3,21),(234,0,19),(129,9,4),(202,0,12),(163,4,44),(226,2,39),(52,3,2),(88,2,0),(77,77,40),(223,245,153),(191,9,3),(169,28,18),(165,142,127),(245,189,247),(228,13,6),(243,31,29),(230,264,94),(246,0,81),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(113,5,12),(214,6,24),(231,39,17),(150,12,6),(175,1,0),(164,44,32),(215,27,14),(21,1,7),(90,2,12),(78,93,78),(223,250,164),(199,12,150),(173,92,71),(165,288,277),(245,90,153),(227,28,151),(244,54,47),(230,41,154),(246,0,82),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(113,0,1),(214,28,2),(231,2,30),(140,2,9),(171,4,7),(164,43,46),(215,23,26),(71,2,6),(102,6,2),(77,153,4),(223,187,199),(191,16,28),(169,23,35),(165,173,343),(245,208,43),(228,21,14),(243,28,15),(230,281,145),(246,0,105),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(116,4,5),(208,4,10),(240,21,11),(148,8,2),(200,13,2),(157,38,40),(222,7,9),(69,6,3),(85,10,5),(77,127,203),(223,122,148),(190,117,169),(168,106,154),(165,211,6),(245,141,361),(229,155,135),(242,64,15),(230,166,29),(246,0,106),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(119,4,7),(210,13,18),(238,1,23),(145,5,1),(198,3,8),(162,28,31),(217,32,34),(17,4,3),(104,6,4),(77,164,44),(223,262,283),(190,139,26),(168,157,23),(165,125,309),(245,321,167),(229,14,163),(242,123,78),(230,226,101),(246,0,107),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(113,2,12),(214,26,0),(231,16,8),(152,14,10),(203,15,3),(164,18,21),(215,7,10),(23,3,2),(106,10,4),(77,170,56),(223,286,308),(190,110,162),(168,101,152),(165,356,165),(245,233,76),(229,126,110),(242,29,105),(230,148,3),(246,0,108),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(115,2,3),(204,23,7),(235,6,33),(123,17,1),(179,17,4),(156,16,21),(216,39,43),(14,6,1),(110,13,15),(78,89,57),(223,331,358),(199,19,75),(173,103,0),(165,222,73),(245,348,205),(227,82,84),(244,65,29),(230,288,155),(246,0,109),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(112,0,4),(206,6,15),(236,12,5),(147,6,7),(166,7,11),(160,5,9),(220,8,11),(37,0,3),(80,6,7),(78,35,13),(223,353,3),(199,0,50),(173,58,115),(165,84,314),(245,263,105),(227,39,41),(244,91,57),(230,199,74),(246,0,110),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(118,2,9),(209,12,21),(232,14,6),(139,0,1),(167,0,5),(161,11,15),(225,29,32),(15,3,2),(82,4,5),(77,205,175),(223,367,14),(190,11,75),(168,104,164),(165,313,163),(245,7,232),(229,156,159),(242,83,46),(230,62,210),(246,0,111),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_7 : List ℕ := [1676033, 1683593, 1684433, 1693253, 1694933, 1711689, 1712153, 1713833, 1721139, 1862889, 1863983, 1872339, 1872915, 1873433, 1874385, 1874483, 1881075, 1883625, 1891239, 1891703]
private def rows_ok_7 : PLift (checkRows orbitTable list_7 [
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(113,5,12),(214,6,24),(231,26,17),(150,14,0),(175,2,7),(164,20,24),(215,33,36),(75,3,1),(90,9,11),(78,126,116),(223,147,185),(199,127,25),(173,13,66),(165,93,330),(245,253,98),(227,114,117),(244,90,56),(230,100,248),(246,0,112),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(112,10,4),(206,3,16),(236,22,19),(147,8,11),(166,12,4),(160,0,4),(220,13,17),(26,5,3),(80,8,9),(78,144,34),(223,191,222),(199,70,138),(173,102,15),(165,320,231),(245,218,72),(227,85,107),(244,87,52),(230,181,53),(246,0,113),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(121,0,2),(205,18,7),(239,11,8),(135,5,12),(194,12,3),(154,31,35),(218,1,7),(31,1,3),(79,2,7),(78,114,9),(223,273,307),(199,134,46),(173,81,142),(165,135,55),(245,214,69),(227,47,69),(244,86,51),(230,135,284),(246,0,114),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(118,4,9),(209,20,18),(232,26,25),(131,1,10),(187,14,3),(161,8,14),(225,13,18),(48,3,1),(96,4,11),(78,2,125),(223,62,98),(199,98,21),(173,56,135),(165,275,241),(245,350,226),(227,43,79),(244,23,110),(230,274,152),(246,0,115),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(115,8,3),(204,26,22),(235,1,36),(123,6,16),(179,11,2),(156,16,23),(216,36,43),(14,7,4),(110,8,0),(78,102,77),(223,242,275),(199,67,149),(173,9,93),(165,284,262),(245,341,222),(227,116,12),(244,21,109),(230,165,37),(246,0,116),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(118,3,11),(209,11,19),(232,15,18),(141,2,3),(184,0,8),(161,25,33),(225,6,12),(27,0,1),(105,0,1),(77,152,91),(223,212,256),(191,44,30),(169,22,1),(165,283,364),(245,261,140),(228,23,2),(243,24,20),(230,28,190),(246,0,118),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(121,7,2),(205,9,21),(239,7,12),(135,9,11),(194,1,11),(154,14,21),(218,18,24),(31,7,2),(79,5,8),(78,129,88),(223,142,202),(199,39,146),(173,54,6),(165,92,175),(245,73,333),(227,44,122),(244,62,45),(230,64,223),(246,0,119),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(116,10,5),(208,15,23),(240,10,14),(125,8,11),(181,12,9),(157,28,36),(222,40,46),(32,3,1),(81,7,9),(78,65,30),(223,326,0),(199,11,125),(173,7,120),(165,103,197),(245,64,326),(227,118,51),(244,61,43),(230,237,123),(246,0,120),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(120,11,1),(213,24,9),(234,3,11),(129,3,6),(202,4,1),(163,4,12),(226,31,39),(52,0,1),(88,1,6),(77,20,53),(223,63,115),(191,12,48),(169,20,6),(165,371,145),(245,112,15),(228,24,9),(243,31,26),(230,208,94),(246,0,121),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(119,6,10),(210,5,9),(238,15,24),(136,4,0),(195,4,5),(162,10,29),(217,24,44),(70,0,2),(95,0,1),(77,9,49),(223,136,301),(191,0,7),(169,16,21),(165,315,208),(245,277,307),(228,29,11),(243,22,5),(230,47,247),(246,0,149),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(116,3,5),(208,11,14),(240,12,26),(125,7,12),(181,10,11),(157,1,20),(222,5,25),(44,2,8),(81,6,11),(78,46,84),(223,149,309),(199,145,3),(173,67,80),(165,82,353),(245,177,229),(227,72,14),(244,25,85),(230,109,19),(246,0,150),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(113,4,1),(214,17,25),(231,9,25),(140,6,1),(171,6,9),(164,43,14),(215,4,26),(71,0,5),(102,5,0),(77,104,21),(223,2,163),(191,20,27),(169,15,27),(165,39,360),(245,129,188),(228,30,16),(243,28,13),(230,221,145),(246,0,151),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(116,9,5),(208,19,0),(240,28,5),(148,14,6),(200,1,4),(157,38,8),(222,37,9),(69,4,2),(85,9,1),(77,85,214),(223,330,109),(190,123,161),(168,92,119),(165,66,32),(245,74,127),(229,21,147),(242,64,11),(230,115,29),(246,0,152),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(118,0,9),(209,17,0),(232,3,16),(131,5,13),(187,12,15),(161,26,45),(225,27,2),(48,4,0),(96,0,8),(78,108,60),(223,11,172),(199,40,65),(173,65,91),(165,172,137),(245,40,93),(227,74,37),(244,42,113),(230,287,201),(246,0,153),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(113,5,12),(214,12,24),(231,22,1),(152,5,13),(203,2,7),(164,18,41),(215,37,10),(23,0,1),(106,9,0),(77,123,68),(223,103,268),(190,119,153),(168,89,115),(165,219,182),(245,157,223),(229,157,118),(242,29,100),(230,93,3),(246,0,154),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(119,0,7),(210,16,24),(238,4,18),(132,8,1),(188,7,9),(162,37,9),(217,35,8),(51,0,1),(100,2,7),(78,26,141),(223,111,279),(199,80,111),(173,148,31),(165,229,194),(245,308,370),(227,143,105),(244,70,28),(230,150,68),(246,0,155),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(115,5,4),(204,11,1),(235,19,3),(142,8,1),(172,11,14),(156,19,47),(216,35,10),(20,1,0),(97,7,2),(77,122,131),(223,154,328),(190,2,55),(168,0,41),(165,1,10),(245,86,150),(229,85,55),(242,91,44),(230,127,42),(246,0,156),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(113,3,12),(214,7,27),(231,33,15),(152,7,1),(203,11,14),(164,11,36),(215,42,15),(55,6,4),(106,11,5),(77,198,29),(223,316,106),(190,49,83),(168,141,6),(165,77,105),(245,114,183),(229,46,25),(242,21,96),(230,75,277),(246,0,157),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(115,7,4),(204,4,25),(235,21,7),(146,4,3),(174,7,1),(156,43,12),(216,8,28),(60,2,0),(109,3,2),(77,58,174),(223,86,260),(191,47,18),(169,14,34),(165,226,300),(245,230,299),(228,33,31),(243,6,30),(230,4,217),(246,0,158),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(116,10,5),(208,3,23),(240,6,31),(125,10,9),(181,13,3),(157,34,7),(222,19,42),(44,0,7),(81,13,12),(78,63,149),(223,32,208),(199,56,109),(173,48,96),(165,41,113),(245,48,118),(227,67,66),(244,0,77),(230,40,253),(246,0,159),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_8 : List ℕ := [1893075, 1902525, 1902735, 1909425, 1910393, 2061593, 2061803, 2063175, 2063385, 2071043, 2080239, 2080703, 2080815, 2082075, 2082285, 2089689, 2090265, 2091833, 2099139, 2099393]
private def rows_ok_8 : PLift (checkRows orbitTable list_8 [
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(111,10,1),(211,17,10),(233,21,6),(124,0,1),(170,13,3),(158,36,9),(219,21,44),(42,3,1),(87,4,6),(77,78,209),(223,174,351),(190,92,145),(168,139,18),(165,169,252),(245,349,55),(229,48,50),(242,47,1),(230,249,175),(246,0,160),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(115,6,3),(204,27,0),(235,9,35),(142,13,2),(172,15,5),(156,8,37),(216,48,19),(64,4,2),(97,11,0),(77,156,185),(223,27,213),(190,140,59),(168,137,30),(165,271,40),(245,219,297),(229,49,78),(242,70,31),(230,144,73),(246,0,161),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(112,3,4),(206,9,10),(236,18,7),(137,2,8),(193,8,0),(160,45,20),(220,15,35),(16,1,2),(101,5,9),(77,161,193),(223,51,233),(190,114,30),(168,84,160),(165,131,273),(245,115,210),(229,164,20),(242,95,65),(230,57,266),(246,0,162),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(118,5,11),(209,10,16),(232,20,11),(139,5,11),(167,2,8),(161,6,31),(225,16,37),(36,0,1),(82,1,8),(77,158,46),(223,94,288),(190,166,82),(168,169,86),(165,295,104),(245,46,136),(229,90,119),(242,35,0),(230,86,12),(246,0,163),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(118,6,9),(209,8,14),(232,10,2),(131,8,0),(187,6,16),(161,2,28),(225,0,22),(34,5,3),(96,6,12),(78,81,151),(223,90,280),(199,22,102),(173,89,12),(165,363,178),(245,237,325),(227,115,6),(244,17,101),(230,197,136),(246,0,164),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(119,11,7),(210,2,1),(238,11,10),(132,10,5),(188,14,12),(162,37,25),(217,18,8),(51,6,5),(100,6,0),(78,134,133),(223,37,325),(199,41,27),(173,77,57),(165,27,26),(245,259,126),(227,137,38),(244,4,53),(230,207,180),(246,0,184),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(113,8,12),(214,15,16),(231,27,28),(150,8,1),(175,6,4),(164,26,15),(215,41,31),(21,3,4),(90,13,6),(78,94,97),(223,55,348),(199,14,1),(173,37,17),(165,256,258),(245,154,32),(227,92,142),(244,33,82),(230,134,102),(246,0,185),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(114,9,4),(207,0,2),(237,33,34),(126,18,10),(196,8,6),(155,27,17),(221,46,34),(58,7,0),(92,9,18),(77,109,125),(223,197,107),(190,64,45),(168,126,102),(165,24,36),(245,87,336),(229,79,133),(242,79,10),(230,50,16),(246,0,186),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(117,3,5),(212,8,9),(241,5,8),(127,5,0),(186,1,15),(159,10,0),(224,15,6),(46,0,1),(99,11,3),(77,119,130),(223,221,124),(190,33,10),(168,72,52),(165,255,270),(245,366,246),(229,19,86),(242,106,41),(230,250,215),(246,0,187),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(113,6,12),(214,10,20),(231,0,4),(150,9,7),(175,16,14),(164,20,8),(215,48,36),(75,6,5),(90,15,14),(78,40,115),(223,259,189),(199,91,88),(173,75,72),(165,121,174),(245,111,368),(227,138,54),(244,26,78),(230,108,78),(246,0,188),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(113,7,1),(214,1,19),(231,12,19),(140,0,3),(171,11,12),(164,43,34),(215,34,26),(71,7,4),(102,4,7),(77,48,32),(223,198,119),(191,21,26),(169,11,12),(165,266,2),(245,60,323),(228,40,19),(243,28,11),(230,170,145),(246,0,189),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(115,11,3),(204,3,12),(235,4,10),(123,13,0),(179,18,19),(156,25,13),(216,47,33),(25,4,5),(110,10,14),(78,56,48),(223,129,69),(199,120,129),(173,35,47),(165,74,192),(245,260,145),(227,94,33),(244,72,20),(230,198,176),(246,0,190),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(116,0,5),(208,8,22),(240,32,3),(148,5,9),(200,5,7),(157,38,27),(222,18,9),(69,7,1),(85,7,14),(77,25,8),(223,146,79),(190,133,150),(168,78,87),(165,307,49),(245,3,278),(229,51,152),(242,64,4),(230,60,29),(246,0,191),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(119,11,7),(210,17,1),(238,12,16),(145,2,6),(198,12,13),(162,28,19),(217,43,34),(17,1,2),(104,5,8),(77,67,71),(223,281,218),(190,160,3),(168,122,135),(165,215,336),(245,186,83),(229,82,12),(242,123,68),(230,130,101),(246,0,192),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(113,8,12),(214,30,16),(231,29,34),(152,11,0),(203,9,10),(164,18,6),(215,19,10),(23,4,5),(106,6,12),(77,76,83),(223,304,237),(190,126,141),(168,69,83),(165,71,201),(245,88,358),(229,23,125),(242,29,94),(230,32,3),(246,0,193),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(111,3,2),(211,8,3),(233,0,9),(144,3,0),(197,8,0),(158,16,7),(219,12,3),(45,0,3),(107,0,2),(77,133,213),(223,56,368),(191,38,43),(169,10,19),(165,357,159),(245,296,201),(228,41,25),(243,0,21),(230,65,35),(246,0,194),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(118,8,9),(209,15,6),(232,21,28),(139,9,4),(167,7,10),(161,11,3),(225,40,32),(15,0,1),(82,2,10),(77,111,196),(223,10,317),(190,34,65),(168,77,96),(165,22,199),(245,239,138),(229,56,10),(242,83,33),(230,234,210),(246,0,195),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(113,13,12),(214,13,3),(231,37,7),(150,13,5),(175,8,10),(164,20,10),(215,45,36),(75,7,0),(90,8,0),(78,54,131),(223,169,102),(199,140,8),(173,134,5),(165,177,365),(245,103,14),(227,21,133),(244,90,44),(230,267,248),(246,0,196),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(115,10,4),(204,18,15),(235,24,0),(146,1,0),(174,0,3),(156,43,35),(216,37,28),(60,1,3),(109,1,0),(77,218,187),(223,284,230),(191,2,14),(169,9,24),(165,85,316),(245,151,68),(228,42,34),(243,6,27),(230,239,217),(246,0,197),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(112,5,4),(206,8,5),(236,1,10),(147,3,2),(166,5,9),(160,0,41),(220,23,17),(26,1,0),(80,4,0),(78,74,52),(223,207,135),(199,84,126),(173,74,114),(165,37,263),(245,70,355),(227,146,120),(244,87,41),(230,76,53),(246,0,198),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_9 : List ℕ := [2099603, 2101185, 2101283, 2109165, 2110733, 2118039]
private def rows_ok_9 : PLift (checkRows orbitTable list_9 [
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(116,2,5),(208,18,16),(240,13,25),(125,3,13),(181,1,5),(157,34,25),(222,1,42),(44,3,6),(81,10,4),(78,24,3),(223,228,168),(199,61,100),(173,34,64),(165,269,126),(245,345,271),(227,95,73),(244,0,69),(230,271,253),(246,0,199),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(115,11,3),(204,14,12),(235,5,14),(142,3,15),(172,12,16),(156,14,6),(216,21,14),(35,4,0),(97,6,3),(77,30,15),(223,15,336),(190,80,109),(168,67,109),(165,265,136),(245,187,97),(229,26,7),(242,76,27),(230,111,87),(246,0,200),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(111,6,1),(211,21,20),(233,23,31),(143,8,3),(201,12,0),(158,44,37),(219,23,15),(57,2,0),(103,1,9),(78,117,110),(223,25,346),(199,36,73),(173,133,27),(165,278,146),(245,338,265),(227,22,5),(244,116,68),(230,160,146),(246,0,201),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(121,0,2),(205,4,7),(239,0,17),(122,5,3),(182,12,2),(154,17,10),(218,47,39),(22,0,1),(84,2,1),(77,70,138),(223,89,45),(190,127,28),(168,74,129),(165,214,133),(245,328,266),(229,59,57),(242,6,87),(230,23,0),(246,0,202),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(115,2,3),(204,2,7),(235,12,25),(123,3,4),(179,0,7),(156,16,10),(216,1,43),(14,0,3),(110,4,5),(78,21,95),(223,255,210),(199,81,137),(173,131,38),(165,369,304),(245,203,125),(227,24,27),(244,21,95),(230,59,37),(246,0,203),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(116,1,8),(208,7,17),(240,2,15),(138,3,0),(183,3,6),(157,0,44),(222,41,35),(41,2,1),(98,1,2),(77,173,128),(223,370,327),(191,35,5),(169,8,32),(165,276,244),(245,257,185),(228,43,0),(243,19,7),(230,26,7),(246,0,204),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rows_ok_0.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_1.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_2.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_3.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_4.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_5.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_6.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_7.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_8.down) (checkRows_sound orbitTable_ok rows_ok_9.down)))))))))

end A249609CertH2

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 :=
  A249609CertH2.all_rows
