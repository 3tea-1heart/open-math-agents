import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
# Shared-orbit binary long-division parity certificate for `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2`

Verifies all 99 column-22 residue rows in `H2` via folded `2^22`-bit
block binary long division along shared `<2>`-orbits modulo divisors of `2143861251406875`.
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

private def spec22 : List (Bool × ℕ) :=
  [(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma fallingCol (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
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
        rw [f22]
        simp only [Nat.succ_sub_one]
        ring

private theorem expandCol (w : ℕ) : word w spec22 = (2 ^ (w + 90)).descFactorial 22 := by
  rw [pow_add]
  exact fallingCol (2 ^ w) (2 ^ 90) (by positivity) (by decide)

private def checkRow (orbs : List Orbit) (w : ℕ) (ws : List StepRef) : Bool :=
  match checkSteps orbs 2143861251406875 w spec22 ws with
  | some (_, 0) => true
  | _ => false

private theorem checkRow_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {w : ℕ} {ws : List StepRef} (h : checkRow orbs w ws = true) :
    (Nat.digits 2 ((2 ^ (w + 90)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  unfold checkRow at h
  cases hcs : checkSteps orbs 2143861251406875 w spec22 ws with
  | none => rw [hcs] at h; cases h
  | some sp =>
    rcases sp with ⟨s, p⟩
    rw [hcs] at h
    cases p with
    | zero =>
      have hst := checkSteps_sound horbs (by decide : 0 < 2143861251406875) hcs
      have hpar : wt (word w spec22 / 2143861251406875) % 2 = 0 := congrArg Prod.snd hst
      rw [expandCol] at hpar
      exact hpar
    | succ _ => cases h

private def checkRows (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow orbs (3240 * r + 209 - 90) ws && checkRows orbs rs wss
  | _, _ => false

private theorem checkRows_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0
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
private def orb0 : Orbit := (11, 3, [
  (1,6,0), (10,3,1)
])

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (3556553, 2453720, [
  (360,1807074,1), (720,1160428,0), (1080,513782,0), (1440,3423689,1), (1559,2945577,1), (1800,2777043,1),
  (2160,2130397,1), (2520,1483751,1), (2880,837105,0), (3240,190459,1), (3600,3100366,1), (3960,2453720,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 6914971946, [
  (119,5693519773,0), (1080,3117543311,0), (7560,498627011,1), (7679,7526761183,1), (8640,6784026131,0), (15120,4165109831,1),
  (15239,9360002593,1), (16200,367681196,0), (22680,7831592651,1), (22799,1110416248,0), (23760,4034164016,1), (30240,1415247716,0),
  (30359,2943657658,1), (31320,7700646836,0), (37800,5081730536,0), (37919,4776899068,1), (38880,1284301901,0), (45360,8748213356,0),
  (45479,6610140478,0), (46440,4950784721,1), (52920,2331868421,1), (53039,8443381888,1), (54000,8617267541,1), (60480,5998351241,1),
  (60599,193795543,1), (61560,2200922606,0), (68040,9664834061,1), (68159,2027036953,0), (69120,5867405426,0), (75600,3248489126,0),
  (75719,3860278363,0), (76680,9533888246,0), (83160,6914971946,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 323882777143, [
  (270900,30716230393,0), (1134000,107688866518,0), (1151939,17142685484,0), (1435439,214672373609,0), (2852939,124461964859,1), (7955939,87133519859,0),
  (9909900,169142547268,0), (11907000,29921272768,1), (12536039,20806403234,1), (13324500,208786738393,1), (13595400,274906474768,1), (14192939,121351261109,1),
  (18489539,216780739484,0), (18773039,55024144484,0), (19012439,245779411109,1), (20429939,155569002359,1), (24948000,238338424018,0), (25231500,274111517143,1),
  (25249439,279997152359,1), (25532939,118240557359,1), (26082000,22144513393,0), (26365500,57917606518,0), (27499500,201009979018,0), (29829539,213670035734,1),
  (31486439,314214893609,0), (31769939,152458298609,0), (36350039,86131181984,0), (37138500,339436295893,1), (37409400,46269749143,0), (37989000,87469292143,0),
  (38006939,186676039859,0), (38272500,123242385268,0), (38290439,24919444859,0), (39677400,332454494143,0), (40540500,50140847143,0), (42826439,311104189859,0),
  (42870539,317878611359,1), (44527439,59137186109,0), (47690039,83020478234,1), (49316400,111594527893,0), (51584400,38492989768,0), (52447500,115465625893,1),
  (52718400,181585362268,1), (53643539,278994814484,1), (55583939,217783077359,1), (60447539,348985648859,0), (63220500,37698032143,0), (64354500,180790404643,0),
  (64625400,246910141018,1), (65488500,323882777143,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 48641762978, [
  (290761,227120592931,0), (1442700,198612247103,0), (2476861,180079839556,1), (2860200,33744948353,1), (4744861,83648023306,0), (5953500,146628931103,0),
  (5978700,102180430853,1), (11932200,200167598978,0), (13048261,133799480431,0), (13066200,355702786478,0), (13533361,338725730806,0), (14483700,190835487728,0),
  (18069361,145862098306,1), (19019700,94403671478,1), (22113000,207287654228,1), (22138200,162839153978,1), (23537761,136910184181,0), (23555700,357258138353,1),
  (24022861,341836434556,1), (24104761,292445371681,1), (25805761,40478367931,1), (26372761,196013555431,1), (26649000,110855837978,0), (26674200,66407337728,1),
  (28091700,260826322103,1), (28640761,99581739181,1), (31393861,208076173306,1), (32602500,208843006103,1), (34594261,295556075431,0), (36862261,199124259181,1),
  (37163700,67962689603,0), (37347361,44764226431,0), (39130261,102692442931,0), (41398261,6260626681,0), (41674500,15979373603,0), (41699700,330817156478,1),
  (41883361,211186877056,0), (44151361,114755060806,1), (44251200,321485045228,0), (47344500,75082744853,0), (47918761,357770150431,0), (49619761,105803146681,0),
  (50186761,261338334181,1), (51880500,337937211728,1), (53323200,128621412728,0), (54722761,68474701681,0), (56416500,241505395478,1), (57859200,32189596478,0),
  (62944261,168017221681,1), (65488500,48641762978,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 183073357006, [
  (637920,119222953081,0), (955739,234652630328,1), (979020,250430462206,1), (1187039,228737355578,0), (1234800,138555730006,1), (1319339,175025870828,0),
  (1349579,49830413903,0), (1583939,67602901328,0), (2389320,48748231456,1), (3037979,185595350903,0), (3398220,339189209206,0), (3965220,135438113581,0),
  (4069800,197659101256,1), (4931039,109222142453,1), (5723039,132305539328,0), (6233220,39006297331,0), (6520500,175296597631,0), (6573420,276041923081,0),
  (6625739,293756001578,1), (6932520,87118515331,1), (7272839,273013038953,1), (7303079,147817582028,1), (8049539,177657624953,0), (8437079,303352769528,0),
  (8788500,78864781381,1), (8859420,218765473081,1), (9467039,12790326203,0), (10655939,234025551953,0), (11127420,122333656831,1), (11161739,197324185328,1),
  (11676420,238713478081,0), (11676539,230292707453,0), (11694420,277868844331,0), (12291300,297201621256,1), (12973079,206920953278,0), (13962420,181437028081,0),
  (14003039,275644793078,0), (14390579,42053654528,1), (14559300,200769805006,0), (15191939,137593735703,1), (15697739,100892369078,0), (16722720,42117001081,0),
  (16827300,104337988756,1), (17121539,344080275578,1), (18926579,304908121403,1), (19197479,246254074028,1), (19330920,182720810581,0), (19915920,18125081206,0),
  (20257020,149332590331,1), (20614979,81386775278,1), (21546000,344829952006,1), (21651239,198879537203,1), (22165920,241824181831,1), (23733479,149822257778,1),
  (23935320,210504826456,0), (24381000,44647040131,0), (24433920,145392365581,1), (24769739,267315019703,1), (26187239,102447720953,1), (26581079,276911787653,0),
  (26649000,307501507006,0), (27061020,219323424706,0), (27212220,45227704831,1), (27316800,107448692506,0), (27998579,112044488903,0), (28232939,129816976328,0),
  (28471320,17641193956,1), (29686979,247809425903,0), (30723239,6015904703,1), (32372039,194519614328,0), (32504339,140808129578,0), (32534579,15612672653,0),
  (32655420,244934885581,0), (34222979,151377609653,0), (34698539,239871699953,1), (34870500,47757743881,0), (34941420,187658435581,1), (35490420,304038256831,1),
  (35653079,84048155153,0), (36908039,98087798078,1), (37138500,310612210756,1), (37259820,272718901456,1), (37304939,296239626953,0), (37341479,219813092153,0),
  (37758420,207606440581,0), (38117520,18683032831,1), (38268720,203873596081,0), (38373300,266094583756,0), (38758979,54945793403,0), (39234539,143439883703,0),
  (39406500,214180394506,1), (39818520,126002312206,1), (39973500,10429298881,1), (41444039,1655981828,0), (41795820,79855268956,1), (42346739,163106444078,1),
  (42861539,196074966203,0), (42909300,73230951256,0), (42993839,142363481453,0), (43294979,317800260278,0), (43711920,44294493706,1), (45639720,70113334831,0),
  (45997920,346304326831,0), (46112339,210798963953,0), (46339020,118225552831,1), (47529839,45931665203,0), (47628000,313722914506,0), (47794439,297794978828,1),
  (48265920,249872510581,1), (48607020,21793736581,1), (48663839,201466852703,0), (49949039,90311038703,1), (50382479,212036332778,0), (50515920,114285328081,1),
  (50533920,153440694331,0), (50875020,284648203456,1), (50912939,6944178203,1), (51130800,172773471256,0), (51593220,266087671081,0), (51697800,328308658756,0),
  (52065839,308786132078,0), (52285320,82965972706,0), (53067539,158746521203,1), (53143020,188216387206,0), (53230079,339125862653,1), (53965800,231876842506,1),
  (54260039,48563419328,1), (54918479,115604516528,1), (55120320,142069343956,0), (56866439,104931346328,1), (57378539,116998901828,0), (57603539,62314704953,0),
  (57735839,8603220203,1), (58397220,336078505456,1), (58684500,113082522631,0), (58796039,311417886203,0), (59021039,256733689328,0), (59304420,10076752456,1),
  (61073820,338043680206,0), (61572420,272931219331,1), (62271839,271457687078,0), (63341820,241611863956,0), (63557039,160301873078,1), (63719579,340681214528,1),
  (63953939,358453701953,0), (63990479,282027167153,1), (64455300,234987546256,0), (65488500,183073357006,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 306092829659, [
  (152820,127194775709,1), (187621,175677658543,1), (735901,93847386943,1), (796201,290794435318,1), (880801,223909367068,1), (1869901,236939759443,0),
  (2014801,7715456443,1), (2165821,201738443293,1), (2387700,125395505159,1), (2799720,96300056084,0), (3299821,344830815793,0), (3423420,243436343459,0),
  (3480001,294112519318,1), (4137901,163838221318,1), (4217220,6089647334,1), (4433821,128636905168,0), (4819500,71234696534,1), (6106320,323169111959,1),
  (6523020,103662054959,1), (6882001,4817070568,0), (7108801,177150058318,0), (8008920,187715245334,1), (8526301,356015523943,1), (8753220,292274392334,0),
  (9660301,139821613318,1), (11056500,105452437784,0), (11340000,302982125909,0), (12378121,276775530418,1), (12626820,195630258209,1), (12910320,33873663209,0),
  (13043520,335409484334,0), (13160700,86511708284,1), (13327020,173652889334,0), (13512121,60581619793,1), (13921801,73040235193,1), (14479920,42795951584,0),
  (14529420,60176391584,0), (14910901,86070627568,1), (15055801,216132607693,1), (15206821,50869311418,0), (15339301,251905700818,0), (15557220,2978943584,0),
  (16388701,102596858443,0), (16473301,35711790193,0), (17178901,12969089443,0), (17239201,209916137818,0), (17474821,337054056418,1), (17577000,337199867159,1),
  (18789001,70141849318,1), (19147320,68091404459,1), (19632420,22847946584,1), (19681200,318259137659,1), (20433301,62054019568,1), (21567301,205146392068,0),
  (23814000,12131325284,0), (24383520,332298780584,0), (24784200,280930692659,1), (25585920,218822282834,1), (26084520,80331776834,0), (26553121,268998771043,0),
  (26613720,161624834834,1), (26962801,281457386443,0), (27687121,52804860418,0), (28031220,71414426084,0), (28247821,259286462668,1), (28633500,136559475284,0),
  (28821121,195897232918,1), (29085901,78293868193,0), (29104621,231670326043,0), (29381821,43092552043,0), (29562001,351660538693,1), (30203820,226737295709,1),
  (30487320,64980700709,0), (30503401,257159333818,0), (30563701,94820099068,1), (30799321,221958017668,0), (30904020,204759926834,1), (31021200,315148433909,1),
  (32106420,91283429084,0), (32438700,224938025159,0), (33190801,234698077693,1), (33247501,98138183068,0), (33474420,342978863459,1), (34608301,54277260193,0),
  (35742301,197369632693,0), (36857520,41447979959,1), (37141020,238977668084,0), (37258200,349366175159,0), (38293920,108120730334,1), (38460121,334323549793,1),
  (38577420,305650418459,0), (38626920,323030858459,1), (39087720,230060317334,1), (39371220,68303722334,1), (40202701,233246415943,0), (41862121,45028101043,1),
  (42422821,251509703293,0), (42555301,93259809568,0), (43495200,24297633284,1), (43604701,303237250318,0), (43778700,221827321409,1), (44530920,142338471584,0),
  (44814420,339868159709,1), (44871001,127689868693,1), (45154501,163462961818,0), (45381301,335795949568,1), (46210500,167666512784,1), (46288501,306555334318,1),
  (47780820,257844333209,1), (48783301,46500500818,1), (49966920,319920154709,0), (50015700,256045062659,0), (50299200,94288467659,1), (50711220,65193018584,0),
  (51051420,14799617834,0), (51334920,212329305959,1), (52194301,231686126443,1), (52635121,326546790418,1), (52731000,40127659034,0), (53243701,82377284068,0),
  (54052621,146125972918,1), (54317401,28522608193,1), (54329821,316834482043,0), (54377701,225469656568,0), (54434520,72555017459,1), (54613321,352607575168,0),
  (55118700,218716617659,1), (55186621,289218345418,1), (55511701,9275745943,1), (55747321,136413664543,1), (56154420,336757455959,1), (56203920,354137895959,0),
  (56585401,314707353193,0), (56645701,152368118443,1), (56778001,193014647443,1), (58968000,74345400284,1), (59251500,271875088409,0), (59556301,328019190193,0),
  (60821820,2766625709,1), (61023420,119279762834,0), (61238520,142545851834,0), (62107801,290690745193,0), (62391420,11688914084,1), (62440920,29069354084,1),
  (63808920,280764788459,1), (64071000,37016955284,0), (65235301,80816994568,1), (65488500,306092829659,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 150327582749, [
  (22799,637543521787,0), (90720,466561725974,0), (90839,623794211212,0), (106920,560842712774,1), (136080,95330340449,0), (158760,439063104824,1),
  (174960,533344091624,1), (181559,252562825687,0), (197640,877076855999,0), (204120,67831719299,1), (226800,411564483674,0), (243000,505845470474,1),
  (249480,755297248049,0), (249599,238813515112,1), (265680,849578234849,0), (272160,40333098149,0), (311040,478346849324,0), (340200,12834476999,1),
  (340319,926279043862,0), (362880,356567241374,1), (385560,700300005749,0), (408359,912529733287,1), (430920,329068620224,0), (476280,1016534148974,0),
  (492480,52118221499,1), (499079,541298347762,0), (515160,395850985874,1), (537840,739583750249,1), (544320,989035527824,0), (560520,24619600349,0),
  (567000,274071377924,1), (567119,527549037187,0), (605880,712085129099,1), (635040,246572756774,0), (657720,590305521149,1), (657839,156317651662,1),
  (673920,684586507949,0), (696600,1028319272324,1), (725760,562806899999,1), (725879,142568341087,1), (764640,1000820651174,1), (771120,191575514474,1),
  (793800,535308278849,0), (816599,830033869837,0), (832680,973322030024,1), (839160,164076893324,0), (884639,816284559262,0), (900720,945823408874,1),
  (907200,136578272174,0), (929880,480311036549,0), (952560,824043800924,1), (968760,918324787724,0), (975240,109079651024,0), (975359,445053173737,0),
  (991440,203360637824,1), (1020600,796545179774,0), (1043399,431303863162,0), (1059480,175862016674,0), (1088640,769046558624,1), (1104840,863327545424,1),
  (1111320,54082408724,0), (1134000,397815173099,1), (1134119,60072477637,0), (1195560,120864774374,0), (1202159,46323167062,0), (1224720,714049316324,0),
  (1263600,93366153224,0), (1270080,342817930799,0), (1286280,437098917599,1), (1292760,686550695174,1), (1292879,733788695812,1), (1315440,1030283459549,0),
  (1338120,315319309649,0), (1354320,409600296449,0), (1360919,720039385237,0), (1383480,1002784838399,1), (1399680,38368910924,0), (1422360,382101675299,0),
  (1428840,631553452874,0), (1451520,975286217249,1), (1451639,348807999712,1), (1490400,354603054149,0), (1519679,335058689137,1), (1558440,327104432999,0),
  (1587600,920288974949,1), (1610280,205324825049,0), (1610399,1022524217887,0), (1626480,299605811849,0), (1632960,549057589424,0), (1649160,643338576224,0),
  (1678439,1008774907312,0), (1694520,272107190699,0), (1701000,521558968274,0), (1723680,865291732649,1), (1746360,150327582749,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 238917824524, [
  (1360919,145802475662,1), (2483579,1032726328862,1), (3507300,1060099175899,1), (3742200,403162982524,0), (5078819,689331298037,0), (5443319,235390743662,1),
  (6293700,515148317524,0), (6804000,537545384524,1), (6983939,299995616687,1), (7586579,66852814487,0), (10045739,367186817687,0), (10546319,347376078662,1),
  (11161800,318196331524,1), (14458500,873501389524,1), (15139019,448162880162,0), (15148739,479172152687,1), (15309000,910829834524,0), (15649319,459361413662,0),
  (20242019,560148215162,0), (21364679,369213218987,1), (24154200,221186813149,0), (24324419,649736483162,1), (24844439,691944289187,0), (25515000,280912325149,1),
  (27906239,759135490187,0), (28042319,115406456162,1), (28552619,126604989662,1), (29135700,747784519399,1), (30550079,570786821987,0), (30836700,822441409399,1),
  (33009239,871120825187,0), (33509819,851310086162,1), (36676800,360190832149,1), (36911700,781113488149,0), (38102519,952096887662,0), (38112239,983106160187,0),
  (39633419,985692488162,1), (41779800,584161502149,0), (42184919,1041685155662,1), (43307579,850750159487,0), (44566200,39210643774,1), (45902819,507355128662,1),
  (46145700,416494570024,0), (46267319,53414574287,1), (49431179,985132561487,1), (51005819,619340463662,1), (51985800,1032102842149,1), (53513579,1074720829487,1),
  (53800200,752450575024,0), (54772200,487151983774,0), (55972739,297195983312,0), (56133000,546877495774,0), (56473319,277385244287,1), (57088800,178214662774,0),
  (57323700,599137318774,1), (57493919,299782311287,1), (58616579,108847315112,1), (59753700,1013749690024,0), (59875200,711122653774,1), (60385500,733519720774,1),
  (60565439,397982784812,0), (61211819,843311133662,0), (61454700,10547730649,1), (62305200,47876175649,1), (62937000,845505055774,0), (64978200,935093323774,0),
  (66169019,490157380787,1), (67291679,299222384612,1), (67294800,626156002774,0), (68995800,700812892774,0), (69109200,346503735649,1), (69959700,383832180649,1),
  (70081200,81205144399,0), (71442000,140930656399,1), (73833239,689144655812,1), (73969319,45415621787,1), (74479619,56614155287,0), (75184200,305175814399,0),
  (76650300,1036768897774,1), (77614200,719788185649,1), (77735700,417161149399,0), (78926519,770120718287,0), (82603800,220209163399,0), (84039239,913115325812,1),
  (84304800,294866053399,1), (84418200,1018415745649,0), (84685619,280584825287,0), (85268700,1055744190649,0), (85390200,753117154399,1), (86683079,724766657612,0),
  (86751000,812842666399,1), (87941700,865102489399,1), (89234579,780759325112,0), (91003500,999484891399,0), (91829819,437364294287,0), (92194319,1061282589287,1),
  (93214919,5820806912,1), (93555000,33611377024,1), (94337579,892744660112,1), (94405500,70939822024,1), (95358179,915141727112,0), (95596200,123199645024,1),
  (97443119,560548162787,0), (98317919,117806141912,1), (98837939,160013947937,0), (99613800,966778063399,1), (100699200,347170315024,1), (101209500,369567382024,0),
  (101890019,196195876412,1), (102035819,661334964287,1), (102060000,406895827024,0), (105567300,150218329024,0), (108115679,117246215237,1), (109714500,742851832024,0),
  (111595439,439977285437,0), (113218679,229231550237,1), (113221800,486174334024,1), (114657239,507168486437,1), (115036200,206522066899,1), (115303619,952496835287,0),
  (116008200,1019082325024,1), (116178419,509754814412,0), (117301079,318819818237,0), (117474300,672816559024,0), (119750519,588144548912,0), (120260819,599343082412,1),
  (120406619,1064482170287,0), (123424679,453202220237,0), (125242200,654463406899,0), (125976179,509194887737,0), (128530800,80227494649,1), (130231800,154884384649,1),
  (131317200,613135485649,1), (132517739,899117158937,1), (132896700,990419411899,0), (134558939,943911292937,0), (136182179,733165557737,0), (136185300,416183499649,0),
  (136420200,837106155649,0), (137620739,1011102493937,0), (137756819,367373459912,0), (138267119,378571993412,1), (138971700,949091490649,1), (141401700,285845012524,1),
  (141523200,1061076825649,0), (142033500,5615043274,1), (142723739,45228979562,1), (143370119,490557328412,1), (146504700,509815682524,0), (146626200,207188646274,0),
  (147136500,229585713274,1), (147826739,157214314562,0), (148092300,938781729649,1), (148327319,137403575537,1), (149177700,319173981274,1), (150538500,378899493274,1),
  (150878819,193396243037,0), (151494300,10236660274,1), (152419439,258001116062,0), (154042679,47255380862,0), (154280700,543144651274,0), (155641500,602870163274,1),
  (155746800,196878885274,1), (156710700,957757022524,1), (157342500,677527053274,0), (157522439,369986451062,1), (159145679,159240715862,0), (161700300,458178000274,0),
  (164486700,991085991274,0), (165677519,518153714537,1), (165687239,549162987062,0), (165847500,1050811503274,1), (166187819,529352248037,1), (169354800,794134005274,1),
  (170780519,630139049537,0), (171055800,868790895274,1), (172019700,551810183149,1), (175382939,761935123562,1), (175883519,742124384537,0), (178444739,829126324562,0),
  (179795700,585139151899,0), (181088579,640777656362,1), (182109179,663174723362,0), (184898700,809109821899,0), (187450200,921095156899,0), (187960500,943492223899,1),
  (189297119,420566494037,1), (190171919,1055683322537,1), (191294579,864748326362,1), (192318300,724143170899,1), (193753739,87223480187,1), (193889819,521353295537,1),
  (194254319,67412741162,0), (195615000,201589379524,1), (196465500,238917824524,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 2414917280476, [
  (6732180,1357734242026,1), (7922880,1958722206526,0), (10304280,3160698135526,1), (11529119,1859983594088,1), (15270239,1687687313,1), (24592680,671824065151,0),
  (25783380,1272812029651,0), (26592300,1824816779101,0), (26838119,2489901103463,0), (30189899,748920204113,1), (32287799,1278361982363,1), (35292899,2036751556613,0),
  (35721000,1043096926726,0), (36261540,2681214259501,0), (37390799,2566193334863,1), (42493799,620448139238,0), (45498899,1378837713488,0), (46025280,1788877781776,1),
  (48746999,2198552590238,0), (53793180,320314541401,1), (54122040,1995304082626,0), (57592199,1197217053113,1), (62313300,452996425351,0), (67616640,1261489068001,1),
  (71120819,731109203213,1), (71442000,2904853121101,1), (71653680,2867980912651,0), (71982540,1309393905751,0), (75316619,1789992759713,1), (75769139,2335337640563,0),
  (76223819,2018940555713,0), (80173800,3000662796601,0), (85477140,575578891126,0), (89302500,2218942944226,1), (89514180,2182070735776,0), (93977399,678929369738,1),
  (96034680,1161759905776,1), (96075299,1208371147988,1), (96261480,198374954401,1), (97225499,1498644246488,0), (101178299,2496202500488,0), (104183399,21015526613,0),
  (115085880,1076837693401,0), (117467280,2278813622401,0), (121379699,1127226218738,1), (125802299,2243346724238,1), (129805319,2606863564463,1), (133755300,942932265976,1),
  (134001119,432170572838,0), (134908319,661118368838,1), (135327780,1592903445526,1), (140011319,1948949721338,1), (149616180,2337605923276,1), (150806880,2938593887776,1),
  (153188280,906993268651,0), (154759799,3084125509238,1), (156919140,1065514731751,0), (157764899,608938535363,0), (164755199,2373063070613,1), (166115999,2716484764613,0),
  (179383799,2831269732988,1), (180064199,3002980579988,0), (182932139,277607109938,1), (184486799,885524537363,1), (188489819,1249041377588,1), (192640140,2927270926126,0),
  (193138139,2853269814938,0), (198695819,591127534463,1), (198978239,1093544703563,0), (205197300,1432868106601,0), (214326000,651148254226,1), (219697499,70831225238,1),
  (221058180,2827541763901,0), (223057800,746957929726,1), (223439699,1015240883738,0), (228542699,2303072236238,1), (232965299,185616193613,1), (233645699,357327040613,0),
  (236513639,865530118688,0), (238068299,1473447546113,1), (238748699,1645158393113,0), (240918300,61047752851,0), (246719639,207616275563,0), (247174319,3124795738838,0),
  (250258680,2476032240151,0), (251822639,1495447628063,1), (252277319,1179050543213,1), (252559739,1681467712313,1), (257662739,2969299064813,1), (258778800,2608714124101,1),
  (262765739,1023553869188,1), (264082140,183630218626,1), (264127619,936104580338,1), (268448040,231535056376,1), (274866480,3040002830026,1), (282124199,2890995244988,1),
  (286308540,2779201427626,0), (296752799,115625359238,0), (301855799,1403456711738,1), (303628500,455173917976,1), (305404139,2083370636813,1), (306141239,2269390721063,1),
  (310360680,2631567427651,0), (310507139,137625441188,1), (310587480,1668182476276,0), (310961819,3054804904463,0), (311244239,323645525438,0), (311551380,3232555392151,1),
  (313932780,1200954773026,1), (321450239,2899308230438,0), (322029540,1407381073876,0), (328221180,1945657250776,0), (330220800,3098649964726,1), (339890040,721470897001,0),
  (345231299,2649293563613,1), (353882639,1383462293063,1), (356117699,2163090567488,0), (357750540,35560720126,1), (360540299,45634524863,0), (364168980,2844028493776,0),
  (364543319,409151365088,1), (367514280,2376800790526,1), (375031739,253654691063,0), (376393619,166205402213,1), (381496619,1454036754713,0), (382993380,488914684651,1),
  (389105640,1849412076751,0), (393142680,222327373276,0), (397152299,2818160338613,1), (399889980,1472208140026,0), (401662800,355009257226,1), (402255299,872415142988,0),
  (406966140,1163501899876,1), (408508499,2450519593988,1), (409018799,2579302729238,0), (411332040,1211406737626,0), (417523680,1749682914526,1), (417750480,786297963151,0),
  (419523300,2902675628476,0), (421095780,319070259901,0), (423510239,2787322895438,0), (428613239,841577699813,0), (433716239,2129409052313,1), (435384180,1063772737651,1),
  (438819239,183663856688,1), (446724180,1398173390776,0), (453471480,2648054157526,1), (455244300,1530855274726,1), (458841899,2218727725988,1), (460547640,2339347917376,0),
  (462089999,3038442602738,1), (464584680,712263213901,1), (464913540,2387252755126,1), (467192999,1092697407113,1), (467703299,1221480542363,1), (472295880,292940348401,0),
  (478408140,1653437740501,1), (482233500,63225245476,0), (482445180,26353037026,1), (483556619,1342051419713,0), (487297739,2717332061063,0), (488659619,2629882772213,1),
  (488965680,2239618755151,0), (489192480,1276233803776,1), (496268640,967527563626,1), (508825800,2706701292226,0), (517954500,1924981439851,1), (519624299,1390347317363,1),
  (524686680,867798401401,1), (525877380,1468786365901,1), (526686300,2020791115351,1), (536026680,1202199054526,0), (536355540,2877188595751,1), (542547180,181888224526,1),
  (544546800,1334880938476,1), (545982239,1359509874188,0), (546119280,1984852118026,1), (547344119,1272060585338,0), (549850140,2143373581126,1), (551085239,2647341226688,0),
  (552447119,2559891937838,0), (553354319,2788839733838,1), (553887180,516288877651,0), (557550119,614146742213,0), (560634480,1766169644401,1), (561598380,96966012151,1),
  (562407300,648970761601,0), (562999799,2636184169238,1), (566004899,160997195363,1), (569252999,980712072113,1), (571536000,3100827457351,0), (576210899,2736659900363,1),
  (579458880,2644632383401,0), (584561999,1610629581488,0), (585072299,1739412716738,1), (585571140,771553227376,1), (589396500,2414917280476,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 1623828298562, [
  (6943860,876284711387,0), (8361360,1112698196387,1), (16084861,1157008254649,1), (17860500,2015776971062,0), (21981661,2391024432274,1), (24804360,1268233383887,0),
  (27084661,2153055595399,1), (27185760,242634357512,0), (27503280,1614890209787,0), (28206241,229384546099,0), (31948560,1425012852887,0), (45363780,2006838882287,1),
  (48142080,271377260162,1), (49809060,1816961525387,1), (51623460,1343512414637,0), (59138100,2562327619937,0), (65587741,256936493599,1), (67669560,2208910197887,0),
  (70460161,1747108756024,0), (71581741,3057014254849,1), (72477601,1484677937374,1), (74473441,1952092282849,0), (76998600,2954276292437,0), (77977501,1982701607749,0),
  (79803360,2680492886387,1), (83863080,1055274605162,0), (85530060,2600858870387,1), (95975161,557264571649,0), (96246360,2836028073887,1), (97096741,1867170070474,0),
  (98627760,1810429047512,0), (99834541,2324621276224,0), (101078161,319295734774,1), (101723580,1447223277662,0), (103860241,88958491099,0), (107163000,741943785437,1),
  (112719600,504597089312,0), (114106860,3227976746387,0), (116250001,1814723605249,0), (117848941,1546145443474,0), (119584080,1839171950162,0), (121251060,151179667262,0),
  (126183841,834105355099,1), (134348760,2594326392512,1), (138556861,1912909265899,0), (139111560,543128339762,0), (139350661,151317732274,1), (144453661,3146925443524,1),
  (151698841,2877837718849,1), (152209260,2986275065012,0), (152526780,1124954369162,1), (159228601,672784258624,1), (161224441,1140198604099,0), (164728501,1170807928999,1),
  (166301100,1680443106812,0), (167688360,1170246215762,1), (169105860,1406659700762,0), (170387280,1516903041662,0), (173165580,3015017967662,1), (176646960,853576574012,0),
  (176829361,1744931263399,1), (181932361,1506962426524,0), (184161600,2072391779312,1), (184743601,2716516622374,0), (185548860,1562194888262,1), (186966360,1798608373262,0),
  (190243501,3214540292749,1), (191842441,2945962130974,1), (194507460,1245525246512,1), (204826860,2190557045762,0), (205790760,928544534387,0), (206997541,560852249974,0),
  (209362741,3099008755474,1), (219882600,2856289124312,1), (221229241,1082828339224,0), (221269860,2346092233262,0), (223968780,2692749059162,0), (228414060,2502871702262,0),
  (232186500,252007944812,1), (233222101,2072600946124,1), (240320941,2302046454724,0), (245719861,149140239649,1), (248088960,2421371264012,0), (250373041,154905410599,0),
  (251616661,1383156417274,0), (255476041,3150513121849,0), (255603600,406609921187,1), (256719661,1145187580399,1), (258408360,132826515137,1), (262468080,1741184782037,0),
  (264604741,676881499849,0), (271494601,1904622943624,0), (273464100,798558593687,0), (274851360,288361702637,0), (276597601,1666654106749,1), (285768000,1427853962312,0),
  (289095361,2976769948399,0), (290119741,2720613863599,1), (292711860,680310375137,1), (293748541,2982535119349,1), (296113741,2287115076724,1), (298189080,2525082127037,0),
  (300095161,739240741024,1), (301216741,2049146239849,0), (301670460,363640733387,0), (302509501,1212802429624,0), (307340341,470153016349,0), (309185100,1582455938687,0),
  (313271280,1418915873537,0), (319973101,1260707267374,0), (321489000,2211751307312,1), (327045600,1974404611187,1), (332470861,2570823109024,0), (338598241,2076698187349,1),
  (339349500,2603699979812,1), (343470661,333293901649,1), (345885001,806855590249,0), (348992280,2202813218537,0), (350715841,64206176974,0), (351770580,467351596412,1),
  (353437560,2012935861637,1), (365571360,2484518550137,1), (366535260,1222506038762,1), (368985661,2377026265399,1), (370107241,453355216099,1), (376870741,1908720184849,0),
  (380627100,3150250628687,1), (383431860,2876467222637,0), (384395760,1614454711262,1), (388863601,2898492791749,0), (390859441,132330589099,0), (392931000,545969449187,0),
  (394363501,162939913999,1), (395962441,3127938300349,0), (398487600,308622753062,0), (399874860,3032002410137,0), (402256260,2006403383762,0), (413482741,47408376724,0),
  (418585741,3043016087974,1), (420434280,537031360412,0), (432239101,2492545952374,1), (432636001,3228538459624,1), (437739001,2990569622749,1), (437977260,2790300728762,0),
  (438294780,928980032912,0), (445761241,312929161099,1), (449839861,331116409024,1), (454493041,336881579974,0), (455736661,1565132586649,1), (456155280,1320928705412,1),
  (460600560,1131051348512,1), (469929600,1876417443062,1), (473187841,820107188224,0), (480275460,1049550910262,0), (487790100,2268366115562,0), (489136741,3140558869849,0),
  (489177360,1758169224512,0), (494654580,369364428287,1), (499112161,1159185747274,0), (505650600,2660314788062,0), (506232601,658786091749,1), (508455360,2386531382012,0),
  (509736780,2496774722912,0), (511460341,652129185724,1), (511732501,1156809762124,1), (513331441,888231600349,0), (516563341,414160348849,1), (525748741,1279247061724,1),
  (527279760,1516467543137,0), (528486541,1736698267474,0), (529730161,2964949274149,1), (530851741,1041278224849,1), (533856960,2225396927762,0), (537615241,2496643193599,1),
  (544505101,490808089249,1), (545457780,47095519787,1), (549608101,252839252374,0), (550005001,988831759624,0), (551603941,720253597849,1), (551717460,2617345600262,0),
  (554835841,246182346349,0), (555108001,750862922749,1), (556706941,482284760974,1), (560619360,92387366387,0), (562036860,328800851387,1), (566096580,1937159118287,0),
  (566759041,1568720264974,1), (567208861,1324986257149,0), (568002661,2796971271649,0), (569124241,873300222349,0), (569577960,3009294272762,1), (571536000,1231879626062,0),
  (571862041,1330751428099,0), (577092600,994532929937,1), (580350841,2289914710099,1), (583957080,2329107790787,0), (589396500,1623828298562,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 12092077915403, [
  (148439,4896305535364,1), (207900,11528625776153,1), (850619,8926881910189,1), (1020719,8696378762314,0), (1058400,9223594297403,0), (1701000,7482014957903,1),
  (3475800,12013382048153,1), (5251439,11993376140989,1), (5273219,2933800065439,1), (5737500,10554427426028,1), (5953619,2011787473939,1), (6345119,6151986036439,1),
  (6990239,4966400059864,0), (9563400,185444551778,0), (9665579,718273902589,0), (10413900,11892578114903,1), (11056500,10150998775403,0), (11980800,2975232302528,1),
  (13086479,753321164839,0), (14242500,1516277680403,0), (14768579,7815344508214,1), (17010000,8027943466028,0), (17217900,7464491326778,0), (18711119,12748381467064,1),
  (19334819,11903203258189,1), (23133719,6755299622314,1), (23360400,4829206799903,1), (24000239,9940415356114,0), (26573400,10133475144278,0), (27364439,10052297000989,1),
  (28066619,70708333939,0), (28917000,3781832847278,0), (31778579,12789359804464,1), (31865400,9803222096153,1), (32953500,6854245315403,1), (33561119,11307977502064,1),
  (35078400,1095325398653,0), (35721000,13365911101028,1), (35928900,12802458961778,0), (36344819,2865053512564,1), (36571500,11060879622278,1), (37422000,8755848143528,0),
  (37592219,1174697094814,1), (38458739,4359812828614,0), (40302479,5909312630464,1), (40608000,121127048528,0), (40780919,6195121128439,0), (40824119,10807302327064,0),
  (41447819,9962124118189,1), (44433900,3764309216153,0), (45076500,2022729876653,1), (45700319,4199545421314,1), (45927000,13729863439778,1), (46113239,7999336216114,0),
  (46777500,11424831961028,1), (49113000,5095142344778,0), (51216239,1084241779864,1), (53581500,6996745172903,1), (54580439,1196123424739,0), (55282500,2386682215403,0),
  (55468739,9333828124864,1), (55674119,9366898362064,1), (57618000,10069157641028,1), (58117500,8715408994778,0), (58994579,3933186228214,1), (59319000,5459094683528,1),
  (60385500,2568658384778,0), (60571739,2418733688614,1), (61236000,263626906028,1), (62086500,11970760469153,1), (62415479,3968233490464,1), (62893919,4254041988439,0),
  (63560819,8021044978189,1), (66622500,13689424291028,1), (66973500,12738141458528,0), (67813319,2258466281314,0), (70192800,13354613815028,0), (72292500,12334712807903,1),
  (73329239,13155327681739,1), (75127500,4651274545403,1), (75478500,3699991712903,1), (76329000,1394960234153,1), (76693439,13267209326614,1), (78246000,10211657498528,0),
  (79096500,7906626019778,1), (79425479,8942248786714,1), (80797500,3296563062278,1), (80945939,7504630629739,1), (81107579,1992107088214,1), (81818219,11304703856689,1),
  (82684739,477654548614,1), (85006919,2312962848439,0), (86210579,9089177693839,0), (87202800,9290479365653,0), (88053300,6985447886903,1), (88780979,10276740695464,0),
  (89926319,317387141314,1), (92988000,12294273659153,0), (93838500,9989242180403,1), (93883979,3361646259214,0), (94405619,8259635955814,1), (96558300,11959463183153,0),
  (98806439,11326130186614,0), (99694739,5451669844864,1), (104797739,12548740450489,1), (105913800,616281958778,0), (106002000,5047963337903,0), (108323579,7148098553839,1),
  (109900739,5633646014239,0), (111372419,8621470053439,0), (113568300,7895328733778,0), (114418800,5590297255028,0), (115996979,1420567119214,0), (117142319,5473378606939,1),
  (117679079,8482590462589,1), (119353500,10899123027278,1), (120844800,2186668901903,1), (121621619,13415627421439,1), (122073300,12869344030028,0), (123862500,12690962451653,1),
  (125171939,3622472349739,0), (128709000,13568106844778,1), (128754479,12157161112339,1), (129232919,12442969610314,0), (130578300,3831194284403,0), (131428800,1526162805653,1),
  (132224400,4040643399278,0), (132367500,3652812706028,0), (133006979,6394582415464,1), (137214000,4529957099153,1), (137854800,12134699494403,0), (138588419,13777461519064,0),
  (138705300,9829668015653,1), (139083300,8805209580653,0), (139933800,6500178101903,0), (140784300,4195146623153,0), (140872500,8626828002278,1), (143032439,7443971906614,1),
  (143734619,11474548281439,0), (144126119,1602581802064,0), (145719000,9503972395403,0), (148157219,5481466436689,1), (148837619,4559453845189,0), (149023739,8666582170489,1),
  (149229119,8699652407689,1), (149234400,13988673991778,1), (149289300,9169161919403,1), (153260219,12578537042314,0), (153481619,2937073710814,1), (154126739,1751487734239,0),
  (156943800,2436043652528,1), (157512719,6815958345439,0), (158193119,5893945753939,1), (158584619,10034144316439,1), (158589900,2645492767403,1), (159583500,13964795637278,0),
  (160222979,11550573881089,0), (160701419,11836382379064,1), (161905079,4600432182589,1), (162615719,13913028951064,1), (162729000,5439837946028,0), (165804419,4921287942814,0),
  (165847619,9533469141439,0), (166299300,5105027470028,0), (166471319,8688290932564,0), (167094900,7619508063653,1), (167945400,5314476584903,1), (170950619,2618374705189,1),
  (171136739,6725503030489,1), (171158400,10618744929278,0), (171574319,1773196496314,0), (172980479,8275002832339,1), (173575800,13408532680028,1), (174426300,11103501201278,1),
  (174662579,1324861133839,1), (175594619,995994570814,0), (175743000,12205692666653,0), (176239739,13822573636114,0), (176593500,9900661187903,1), (177300900,7983460402403,1),
  (179663400,1580595183653,0), (180697619,8093065176439,0), (182080800,4370382934403,1), (182335979,9609494741089,0), (182814419,9895303239064,0), (184018079,2659353042589,0),
  (184104900,3555373614278,0), (185098500,862511442278,0), (188168400,6554610479903,0), (189121079,9756423648214,1), (191436300,7039366751903,1), (192609900,8529388910528,0),
  (193455119,4817494127689,1), (193460400,6224357431778,0), (193603500,5836526738528,0), (194310900,3919325953028,1), (196465500,12092077915403,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 3515188028749, [
  (1630919,1147727844962,0), (3558600,5365375367749,1), (5883419,5272521017462,0), (7017419,4504177191212,1), (7811100,13614961712749,1), (7890419,1466105904962,0),
  (8740919,7895930556212,0), (9001919,10165658016212,0), (9856980,3858741063574,1), (11269919,8628970363712,1), (13246740,9985682909599,0), (15522419,12753763536212,1),
  (16521419,12744135167462,0), (17277419,2890462588712,0), (18349740,3070588473349,0), (19604700,11645575168624,1), (20341919,2482219753712,1), (21003419,4369380028712,1),
  (22113000,1574108888749,1), (22326300,7957524802624,1), (23811840,339597961099,1), (23857200,5882996471749,0), (26601419,2800597813712,1), (26866980,8832756359824,1),
  (27216000,8671179494374,0), (27451919,9230422464962,1), (29130419,3533637621212,1), (29413919,10347634185587,0), (29924100,11673882572749,1), (31830419,2371493513087,0),
  (39052919,3816711662462,1), (39903419,10246536313712,0), (40462740,1129509333349,0), (40564919,12133696588712,0), (41325480,3252153832324,0), (41717700,9704496028624,0),
  (42308280,6591079547449,1), (44226000,13645194790624,0), (44439300,6016445662624,1), (44830800,8154906361999,1), (46162919,10564914373712,1), (47013419,2982573983087,1),
  (47411280,13688150153074,1), (48336419,6756894533087,0), (48979980,6891677219824,0), (49542300,13113516268249,0), (49542419,3715613790587,1), (49690919,11288325812462,1),
  (49818240,2464001242099,1), (49933800,1239811925749,1), (50446919,1434653233712,1), (51027840,5495589426724,0), (51297419,7864477884962,1), (54082980,13988747825449,1),
  (54186300,9489398270749,0), (56176200,4123893501124,0), (57140100,2817708996499,0), (58335480,8226169128574,0), (58614419,11581028222462,1), (58897800,435843135124,1),
  (59275919,13468188497462,1), (59289300,2574303834499,0), (59464919,3998687831837,1), (60126419,5885848106837,0), (60621419,7774613109962,1), (61732919,2462000179337,1),
  (63438480,1311074692324,1), (64000919,925312526837,0), (65724419,4317065891837,1), (66196919,1661561790587,0), (66552300,4075366522624,1), (67047419,8091386441837,0),
  (69252419,5040477330587,0), (69524280,11747071013074,1), (71655300,11172437128249,0), (73140840,3554510286724,0), (73923419,1208386568087,1), (74584919,3095546843087,0),
  (76195980,12047668685449,0), (76299300,7548319130749,0), (78459419,12147176304962,1), (78837419,7220340015587,1), (79309919,4564835914337,1), (81294419,10226316739337,0),
  (81402300,633224694499,0), (82144919,2643976348712,1), (82711919,2259804435587,1), (85551480,13382160594199,0), (86964419,6384597608087,1), (88813919,12804793890587,1),
  (90150840,8528525582974,0), (93295919,4430038751837,1), (94044240,12594008003974,0), (94159800,11369818687624,1), (96740280,2890897436824,1), (97170419,13481668213712,0),
  (98020800,3468779291374,1), (98020919,5899327823087,1), (98658000,9945012679999,0), (98893919,2861256536837,0), (99506340,9863017491724,0), (100216919,6635577086837,0),
  (100402200,241735221124,1), (102561480,4344010848574,1), (103123800,10565849896999,1), (103177919,7743160438712,1), (103515300,12704310596374,1), (104609340,2947923055474,0),
  (106469100,6032621322124,1), (106801740,9318436955224,1), (107664480,11441081454199,1), (111572100,13129691927749,0), (112006919,5764530660587,0), (112195919,10307195036837,1),
  (112767480,4525987017949,0), (112857419,12194355311837,0), (115314419,1188166993712,0), (115881300,7290278848249,0), (116157240,10652928863974,1), (116731919,7233819731837,1),
  (117582419,13663644383087,0), (118853280,949818296824,1), (119778419,387728604962,0), (120133919,4928788253087,1), (120417419,11742784817462,0), (120771000,8003933539999,1),
  (120984419,11358612904337,1), (121260240,3737834427724,0), (122833919,3766644144962,0), (123105780,9199404641824,0), (125236800,8624770756999,0), (126722340,1006843915474,0),
  (130731300,3848137020124,0), (131568419,13528847220587,1), (132040919,10873343119337,1), (132063419,1405447181837,0), (132913919,7835271833087,0), (134875919,8952483553712,1),
  (137166419,11960065005587,1), (137994300,5349199708249,1), (138270240,8711849723974,0), (139339919,8152045164962,0), (139479840,11743437908599,1), (140966280,13020904198699,1),
  (141544919,5101136053712,0), (142300919,9259628516837,0), (142884000,6062854399999,0), (143373240,1796755287724,0), (143732340,5980859211724,1), (144514919,2421561030587,1),
  (150279419,851174087462,1), (150751919,12207835028087,1), (151890480,7558923174199,0), (152475419,1587423351212,0), (152736419,3857150811212,1), (152844300,1907057880124,0),
  (153586919,10286975462462,1), (153798419,5361743901212,0), (155004419,2320463158712,1), (155798100,9247533647749,1), (156003419,2310834789962,0), (156759419,6469327253087,0),
  (156993480,643828737949,1), (160255919,6435627962462,1), (160383240,6770770583974,0), (164076419,10185877590587,0), (164737919,12073037865587,1), (166741200,8430662842999,1),
  (167331780,5317246361824,1), (169249500,12371361604999,1), (170313419,5959986546212,0), (170948340,11136850677349,1), (171186419,2921915259962,0), (171658919,266411158712,1),
  (171844200,1515568406749,1), (172808100,209383902124,1), (174003480,5617844034199,1), (174619919,1373994510587,0), (176096700,9765154751749,1), (177911100,7306454507749,1),
  (179106480,12714914639824,1), (179385419,13825400978087,0), (181199700,2850060315499,1), (182163600,1543875810874,1), (183705840,7861279628599,0), (185192280,9138745918699,0),
  (185644919,131613996212,0), (187110000,2180696119999,1), (187599240,11926762049599,0), (189897419,4256407168712,0), (191575800,2801533336999,0), (192070919,448387328087,0),
  (193061340,9195771537349,0), (193425419,4979818607462,1), (194181419,9138311070587,0), (195031919,1555970679962,1), (196465500,3515188028749,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 13955845698911, [
  (8232721,801370309972,1), (25616941,11994117900997,1), (26909820,22906646883236,1), (29087100,14065031400536,0), (29971620,13625862245111,0), (44396100,18104902360661,0),
  (52935120,7074720147611,1), (59296741,9592032465247,1), (60827641,311247827122,0), (91445641,16470731667622,1), (92976541,7189947029497,1), (96446700,11662945964786,1),
  (97331220,11223776809361,0), (100393020,1942992171236,0), (123356520,20613747149111,1), (126656341,4787861593747,1), (130704721,14995511521222,0), (131249041,2167404754747,0),
  (132235621,5714726883097,1), (133766521,21655839320347,1), (152443620,20722932850736,0), (163397941,9046103957122,0), (163806300,9260860529036,0), (165915421,3312641447347,0),
  (166868100,25201972966286,0), (167446321,19253753884597,0), (178468920,4891006115111,1), (189831600,18650830868786,1), (201126121,16851668448847,0), (234227700,22799887530536,1),
  (245828520,2488920679361,0), (257769421,1347298818097,1), (260253000,6967960794911,0), (261137520,6528791639486,0), (287400841,13959460530247,0), (288931741,4678675892122,1),
  (289918321,8225998020472,1), (290224620,6637977341111,0), (290462641,20619788329372,0), (291449221,24167110457722,1), (301587300,20397802094786,1), (313188120,86835243611,0),
  (322611541,2276590456372,0), (325129021,21765025021972,0), (327612600,4565875359161,0), (328190821,3203455745722,1), (330674400,20506987796411,1), (353637900,13955845698911,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 19217381758807, [
  (3306539,8257345721741,1), (12730079,22009891428641,0), (15791879,12729106790516,0), (16397640,1640910146107,0), (26270039,1706203624241,0), (38755379,6177964693016,0),
  (41817179,22119077130266,0), (48546540,8519609348482,1), (50077440,24460721785732,0), (53139240,5899152509482,1), (57126179,937051015016,1), (83151479,10327021354766,0),
  (83757240,22058636349982,1), (85288140,12777851711857,1), (86213279,1046236716641,0), (86819040,3497067073732,1), (88349940,19438179510982,1), (93384900,7971254491432,0),
  (96691439,15245230625741,1), (112238579,10436207056391,0), (120498840,1094981637982,0), (122029740,17036094075232,1), (125533800,14849953693807,1), (128595600,21510281492932,0),
  (135202079,3885064958891,1), (153572879,23866048356266,0), (162275400,19108196057182,0), (163806300,9827411419057,0), (167112839,3562360551866,0), (179598179,8034121620641,0),
  (193138139,12952330891616,0), (209291040,17691208284982,1), (210821940,8410423646857,0), (212352840,24351536084107,0), (219163439,22342301231366,0), (231648779,1592165224766,1),
  (246032640,21949450648357,0), (246957779,5632036184891,1), (257435939,19831030093991,0), (260497739,10550245455866,0), (272983079,15022006524641,1), (279712440,19547365212607,1),
  (283461239,3999103358366,0), (299008379,24411976864391,0), (302070179,15131192226266,0), (314923140,7864495138732,0), (318427200,5678354757307,1), (321489000,12338682556432,0),
  (323019900,3057897918307,1), (353637900,19217381758807,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 18486888975787, [
  (413219,13886452119656,0), (1530900,9206104337662,1), (2789640,18950321620462,0), (3475019,4605667481531,1), (6876900,19233857823412,1), (8407800,9953073185287,1),
  (15824279,3324555249131,0), (19090199,15284029100456,1), (20246760,2077144574737,1), (29500319,13995637821281,1), (34399199,19323900060581,1), (34938540,607123747462,0),
  (36741600,22745131339162,0), (38000340,7267451546587,1), (40556700,16831772387662,0), (41261519,3167189190281,1), (41849579,12714525588881,1), (45149400,14211315548662,0),
  (57702780,3685813912012,1), (67359600,13682718104287,1), (68890500,4401933466162,1), (70149240,14146150748962,1), (70348619,3276374891906,1), (70421400,20343045903412,1),
  (70834619,2203582045781,0), (73211040,20806478548087,1), (73896419,18144694483031,1), (77298300,21090014751037,0), (77560859,5515894949681,0), (92913480,17224840913512,0),
  (96373919,12666345231656,1), (100524359,24186649927556,1), (103586159,14905865289431,1), (104101200,17940960467662,1), (106147379,19593224791256,0), (107508060,2732258784487,0),
  (109209179,10312440153131,0), (112509000,9407144677162,0), (115536899,12991129366331,0), (125947019,11702738087156,1), (129611459,24295835629181,1), (130845899,17031000326456,0),
  (132172679,3761298055631,0), (137708219,874289456156,0), (139656960,9610957986862,0), (144249660,6990501147862,1), (153809399,10479858228956,0), (156871199,1199073590831,0),
  (160671719,19545044434031,1), (167621400,3183559684537,1), (169152300,19124672121787,0), (174867660,23149984988362,0), (179834699,19869828568706,0), (181705680,8599170485137,0),
  (183236580,24540282922387,1), (189758819,19654230135656,1), (193306619,9300652651406,0), (193909259,5952637756181,0), (202594079,17300325057131,0), (202832100,16722586686037,0),
  (204363000,7441802047912,1), (205067819,23694101095781,1), (205655879,8019540419006,1), (208615619,13340523611531,0), (213854580,15477869687512,1), (218447280,12857412848512,1),
  (226573200,6913204603537,1), (227831940,16657421886337,1), (229362840,7376637248212,0), (231093119,7862174360156,1), (232424640,14036965047337,1), (234640919,22730493951281,1),
  (236511900,14320501250287,0), (249065280,3794999613637,0), (253317899,24128070932081,0), (263314800,11171446966912,0), (263728019,22839679652906,0), (264330659,19491664757681,1),
  (264845700,1890662328787,1), (266104440,11634879611587,0), (267392459,10210880119556,0), (279343199,8296144196456,1), (285806880,8053241977012,0), (286691519,16288537555406,1),
  (289753319,7007752917281,1), (290355959,3659738022056,0), (295978979,24288209961131,0), (301514519,21401201361656,1), (303463260,220987647112,1), (324478019,14850059264156,1),
  (325066079,24397395662756,1), (328365900,12355158621037,1), (334081260,16380471487612,1), (334752059,7808794683806,1), (335612160,7099686849487,0), (337143060,23040799286737,1),
  (338673960,13760014648612,1), (342450180,17770769421637,0), (343436879,19156481984756,1), (353637900,18486888975787,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 25592812635079, [
  (5443081,1967276740808,0), (10594800,19840632576454,0), (11056381,40800991285433,0), (13922161,8957819074583,1), (14628481,8190861733433,0), (15309000,9760885899454,0),
  (17350200,24464560384954,1), (23352300,27665607859579,0), (25004700,37566844579954,0), (25903800,4008705840829,0), (29231161,19330460728958,1), (34019881,35341706204183,0),
  (36061081,22712560049558,1), (36885661,3498533993333,0), (37319821,29637359881508,1), (40313700,21734917844329,0), (41212800,30213274230829,1), (41674381,19509779468558,1),
  (43375500,1753934446954,1), (43715581,6880633313933,0), (45927000,20133527553829,0), (51370081,33085201703933,0), (55622700,5902991108704,0), (56351700,41180371371829,1),
  (61236000,4301600818204,0), (64176300,27483631690204,0), (67503661,24243817302083,1), (71660700,25348444636204,1), (71830800,40585915885204,0), (73993500,12126576101329,1),
  (75498361,27325280436833,0), (75762421,22989163827008,1), (76763700,20071135724329,1), (81648000,25228860296329,1), (83246821,18718789719008,0), (86969700,9516517900579,0),
  (87139800,24753989149579,1), (89642581,37998558277058,1), (90807361,37697922091208,1), (90901321,2886862983383,0), (92072700,4239208988704,0), (94794300,37856273344579,0),
  (98555821,29091431373383,1), (99727200,17341493183704,0), (104951581,6334704805808,0), (106210321,13259504637758,1), (106380421,1697952010133,1), (107381700,30443777378704,1),
  (110103300,22024346608954,0), (115036200,1509566448079,0), (116858700,26648274417454,1), (121425361,16406710274333,1), (121519321,23632146292133,0), (127575000,19769575215079,0),
  (129079861,574783538708,0), (130345200,27714134838079,1), (135569581,27079988114558,1), (136734361,26779351928708,1), (136828321,34004787946508,1), (140551200,17159517014329,1),
  (146747581,29982941292683,0), (152307421,32815876973258,1), (159697861,21320066847458,0), (159961921,16983950237633,0), (160963200,38086776492454,0), (167352361,5488140111833,0),
  (167446321,12713576129633,1), (167616421,1152023502008,1), (171169200,27532158668704,0), (173453281,22388469157433,1), (175270921,27356591892008,0), (181107781,6556542421808,1),
  (201058200,2627420059954,1), (205888921,6065380075133,0), (205990981,32757644599058,1), (207060300,5828467534579,1), (207983581,29437012784558,1), (215638081,13605086048933,0),
  (221197921,16438021729508,1), (223292581,39809654438933,1), (230947081,23977727703308,0), (231676200,13000061714329,0), (237678300,16201109188954,0), (245332800,29303393383954,1),
  (246985200,39204630104329,0), (251211661,22606031777708,0), (251917981,21839074436558,0), (254639700,10270419173704,1), (259572481,6007147700933,0), (260641800,13471466648329,0),
  (262294200,23372703368704,1), (267907500,21771313078204,0), (271309381,6953423781683,1), (277603200,7540776633079,0), (281829661,1314819960833,0), (282535981,547862619683,0),
  (290190481,26752431009683,1), (292912200,33745345023079,0), (297138661,11687461615208,1), (298525500,32143954732579,0), (304793161,37892030005208,0), (308221200,17913418287454,0),
  (311623081,41274129325808,0), (312447661,22060103269583,0), (313834500,16312027996954,0), (315875700,31015702482454,1), (316774800,39494058868954,0), (317236381,38071348744808,0),
  (318937500,11034719085079,1), (323530200,2081491551829,1), (324429300,10559847938329,0), (324890881,22239422009183,1), (326932081,9610275854558,1), (329143500,480101261329,0),
  (331184700,15183775746829,1), (334246500,37239287475079,1), (336798000,13582385456329,1), (340199881,32612063663558,1), (342241081,19982917508933,0), (344452500,26684669651329,1),
  (347392800,7830205397704,1), (352107000,39786953846329,0), (355047300,20932489592704,1), (355508881,948210192308,0), (361802700,25556417401204,1), (362701800,34034773787704,1),
  (364864500,5575434003829,1), (367634700,13519993626829,0), (370186200,31899586733704,0), (372519000,18677718198829,1), (374023861,40427564631833,1), (374117821,5616505524008,0),
  (375289200,26622277821829,0), (377111700,9724490665579,1), (377840700,2965375803079,0), (380173500,31780002393829,0), (380513581,24896274082058,0), (385495200,16067659998079,1),
  (387779281,41495966941808,1), (387828000,2845791463204,0), (389332861,8763711160583,1), (389426821,15989147178383,1), (393149700,29169944193079,1), (393319800,2370920316454,0),
  (396987361,34968279550583,1), (398034000,34327668765079,0), (408628800,28575488706454,0), (412296361,3304426079333,0), (412560421,41004804595133,0), (418397281,20204755124933,0),
  (419950861,29508994469333,1), (420044821,36734430487133,0), (429964081,32712583833308,1), (430693200,17367489779329,0), (433706281,30577396779308,1), (433755000,39423001507579,0),
  (435353821,5070577015883,1), (438347700,30469773974329,0), (441360781,14745470043683,1), (442914361,24049709388083,0), (449015281,40950038433683,0), (454385700,7878732376204,1),
  (456669781,25118111698058,0), (458223361,34422351042458,1), (458487421,30086234432633,1), (460582081,11421372016433,0), (461311200,27740131433704,0), (464373000,7759148036329,1),
  (466141921,14254307697008,0), (468965700,40842415628704,1), (471978781,35490753352433,1), (473532361,2758497571208,1), (473898481,25114645485308,0), (488841361,13131139225583,0),
  (489207481,35487287139683,0), (496759921,34999591005758,0), (514163581,26707370243933,1), (514892700,35383130547454,1), (519825481,14196075322808,1), (522547200,6448919616829,0),
  (529472581,37080011898308,0), (537856200,32653488006829,1), (544781581,5416158427058,1), (551512800,6920324550829,0), (553165200,16821561271204,1), (559167300,20022608745829,0),
  (560819700,29923845466204,1), (566821800,33124892940829,1), (569834881,20055707976683,1), (576128700,14091918730579,0), (579530581,33631130212058,1), (582130800,17292966205204,0),
  (584682300,35672559312079,1), (585143881,30428349631058,1), (589396500,25592812635079,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 32416022982016, [
  (173880,43431688577566,1), (10379880,27963714180691,1), (10436040,28448666970166,0), (10708200,26570299617766,1), (34182119,9299476698233,0), (35542919,4603558317233,0),
  (42346800,28093300173766,0), (48745919,29718713815358,0), (56306880,40814031371941,1), (56635200,39420616809016,0), (58563119,35105875008233,1), (83257319,2243008182983,1),
  (85033919,14435826291608,1), (93331440,24360891172291,1), (98884800,27915767866891,1), (110386919,21182053952858,0), (112439880,38196374166316,0), (130393919,22817617545983,0),
  (132019319,53855804802983,1), (144811800,40766085058141,1), (149464440,21743233966666,0), (149509800,3106572301891,1), (149596319,48170993699858,1), (163296000,4811637904516,1),
  (183529919,43630447564733,0), (192034919,14280957683483,1), (195096600,18304848683641,0), (196732919,13774801744733,0), (205597440,19125576761041,0), (205642800,488915096266,0),
  (207343919,16422677215358,1), (209396880,28677620691316,0), (211150800,22680453455641,0), (211653119,1552269008858,1), (211891680,48106454173066,0), (212446919,53783784604733,1),
  (217711919,51320996007233,1), (219602880,13209646294441,0), (219931200,11816231731516,0), (231244319,41269897430483,0), (236347319,23660203501733,1), (238123919,35853021610358,0),
  (241023600,31155165874891,0), (251569800,13339232287516,1), (258373919,5238141882233,1), (265858200,24666548922766,1), (272889119,10119147136358,1), (273682919,7379861414108,0),
  (275562000,54547124811391,1), (275735880,10591989088816,1), (280006319,37911892732358,0), (283483919,44234812864733,1), (285998040,50579768799541,1), (297156600,28537508669266,1),
  (297583319,32227081629233,0), (299359919,44419899737858,1), (319054680,23119726301191,0), (324712919,51166127399108,1), (331516919,27686535494108,0), (331868880,7974331883191,1),
  (331925040,8459284672666,1), (332197200,6580917320266,0), (340021919,53307846930983,1), (344719919,52801690992233,0), (345124919,35698153002233,0), (359640119,40579158256358,0),
  (360433919,37839872534108,0), (364240800,10544042775016,0), (364981680,35970043492441,0), (365698919,35377083936608,1), (382725000,29560396939516,1), (384334319,7716291431108,0),
  (401598119,5729944145108,0), (404319600,3550780797391,1), (421114680,33352386286816,0), (421669919,46406750661608,0), (423370919,40536852685358,0), (425979119,31536342455108,1),
  (450673319,53644276947983,0), (462834119,14296822272608,0), (470998800,38087991322516,0), (476506800,5308728363766,1), (484606919,49103730812858,1), (484785000,39793056925141,0),
  (484958880,50808722520691,1), (488008919,37363934860358,0), (495221040,35825700913291,0), (505427040,20357726516416,1), (506379600,13783440783016,1), (507627119,24635246185733,1),
  (511909319,7240353757358,0), (516585600,53286267704266,1), (518788919,1823477937233,0), (519847319,34818297852983,0), (527131800,35470334116891,1), (528277680,8365658414941,1),
  (551354040,33208043707666,0), (567910440,47205899512291,0), (571357919,24592940614733,1), (573463800,50760776206891,1), (578116440,31737925115416,0), (581083319,43385175980483,1),
  (583669800,35292801810016,1), (584560919,49708096112858,0), (597553200,44179993546516,0), (600436919,49893182985983,1), (620686919,19278303257858,1), (624043440,44588242306666,0),
  (624088800,25951580641891,0), (629596800,48143119001266,1), (630337680,18598318400566,0), (641098919,3810328860983,1), (648081000,12188671847641,1), (659896319,46267243004858,0),
  (664999319,28657549076108,1), (667834319,18874385782358,1), (682263119,26671201790108,0), (685729800,45525461795641,0), (694008000,25038989038891,0), (694181880,36054654634441,1),
  (694510200,34661240071516,1), (697572119,28812921321983,1), (698932919,24117002940983,0), (702675119,11203227393233,0), (707437919,49738314377858,1), (714650040,5603658630166,0),
  (715602600,54000174214891,1), (721953119,54619319631983,0), (727056119,37009625703233,0), (734173319,9831569981108,1), (746647319,21756452806733,0), (750314880,33436997428816,0),
  (753526919,16339576986608,0), (760520880,17969023031941,0), (763911119,19770105520733,1), (770783040,2986001424541,1), (773776919,40695498576608,0), (785683919,54577014060983,1),
  (787339440,16983857229166,0), (788292119,45576503830733,1), (795409319,18398448108608,1), (798886919,24721368240983,0), (806447880,30819340223191,1), (806776200,29425925660266,1),
  (814762919,24906455114108,0), (816710040,15836318615791,0), (826916040,368344218916,1), (830250119,10727289719483,0), (833311800,11197512755641,1), (843472440,14366200023541,0),
  (849766680,43347077435566,1), (850662119,50230116640733,0), (852022919,45534198259733,0), (855424919,33794402307233,1), (860122919,33288246368483,0), (875043119,21065713632608,0),
  (883049040,52721488331416,0), (889104600,10927814740516,0), (894634319,5812540736108,1), (944965967,17287140156098,0), (945577800,5962198344391,1), (946873919,8777456170358,0),
  (955783800,45465025265641,1), (959537880,18682929542566,0), (960973319,51740526252983,0), (988102919,15708770704733,1), (991164600,21160474726141,0), (996562440,2229789342916,1),
  (1015670880,16065272336941,0), (1025876880,597297940066,0), (1027312319,42697710451733,0), (1052695440,54582933455416,1), (1058248800,3167008831891,0), (1062901440,39114959058541,1),
  (1064988119,25243388768858,1), (1069195680,13125035152441,0), (1074853919,46168781824733,1), (1082338200,51557027489641,1), (1086760919,5079495990983,1), (1089369119,51049787078858,1),
  (1092272040,37967420445166,0), (1096486319,23871731356733,1), (1108828440,51965276249791,1), (1108873800,33328614585016,1), (1108960319,35796614182358,0), (1114063319,18186920253608,0),
  (1115122680,25975352343691,1), (1115839919,30379738362233,1), (1122660000,35033680187641,1), (1126224119,33810266896358,1), (1131327119,16200572967608,1), (1132866000,19565705790766,1),
  (1136089919,54735659952233,0), (1154460600,48526890966766,0), (1155708119,42006971277608,1), (1162825319,14828915555483,0), (1165006800,30710957379391,1), (1178793000,32416022982016,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 41632001550452, [
  (243000,34266299456702,1), (826081,24398292146854,1), (1701000,69474355464827,1), (1768921,40290530984329,0), (2381281,57160935059854,1), (2449321,14923052973454,1),
  (4150321,70607760802204,0), (4228081,56365439233729,1), (5103000,45756794722952,0), (6804000,73599148637327,1), (9253321,78857347147204,0), (10206000,49881587895452,1),
  (10449000,42515885801702,1), (10954321,55139786405329,1), (11907000,77723941809827,0), (12150000,70358239716077,0), (15309000,54006381067952,1), (15376921,9354582190579,1),
  (15552000,46640678974202,1), (19219561,40017508960054,1), (22112881,36124489880104,1), (22113000,6571259584202,1), (23814000,34413613498577,0), (24057000,27047911404827,0),
  (24322561,48267095305054,0), (25515000,62255967412952,0), (25683361,76934407853929,1), (26023561,24549534563179,0), (27216000,10696052756702,1), (28576681,73041388773979,1),
  (29160000,31172704577327,1), (29425561,56516681650054,1), (29597281,74691306042979,1), (30277681,49323828032104,1), (30617881,76341223311979,0), (31103881,46878414936979,1),
  (32318881,52623662570104,0), (32562000,7455143835452,0), (34020000,42663199843577,1), (34188361,37748872715179,0), (34263000,35297497749827,1), (35380681,57573414377104,1),
  (36206881,55128001281979,0), (37422000,18945639101702,1), (37489921,18635366828704,0), (37590361,69716019802054,0), (37665000,11579937007952,1), (39122881,37155688173229,0),
  (39123000,46787993016077,0), (39949081,34710275078104,0), (40824000,74630346930452,0), (41572321,25235035904704,0), (43351081,66677422164979,1), (44226000,50912786188577,0),
  (44293921,3167392431829,0), (45927000,78755140102952,1), (45994921,58852100260579,0), (46412881,71627173971979,1), (47695921,35134539518704,0), (47871000,19829523352952,1),
  (48113881,47909613230104,0), (48376321,9767061507829,0), (51030000,3477664704827,1), (51273000,75514231181702,1), (51778321,41734208594704,1), (52798921,43384125863704,1),
  (54432000,59162372533577,1), (54499921,19666565121829,1), (56376000,236755783577,0), (57834000,35444811791702,0), (58342561,50329491891304,1), (59535000,63287165706077,0),
  (59778000,55921463612327,0), (61235881,46436472811354,0), (61236000,11727251049827,1), (62937000,39569604964202,1), (63445561,58579078236304,0), (64881000,60046256784827,0),
  (65146561,34861517494429,1), (66339000,15852044222327,0), (66582000,8486342128577,1), (66847561,11143956752554,1), (68039881,30968498414479,1), (68040000,43694398136702,0),
  (68548561,66828664581304,1), (69400681,59635810963354,1), (69741000,71536752051077,1), (70421281,61285728232354,0), (71950561,19393543097554,1), (73386000,40453489215452,1),
  (73651561,75078250926304,0), (74843881,15500524017604,0), (75012361,24343294904554,0), (75087000,68295843129827,0), (75352561,51360690184429,1), (76544881,71185231846354,1),
  (76545000,24101630567327,0), (76713361,625734162679,0), (77030881,41722423471354,0), (78489000,44578282387952,1), (78731881,18004862729479,0), (78926281,22100193093604,0),
  (79947000,384069825452,1), (81307681,52417422911479,1), (81648000,28226423739827,1), (83416921,13479375363079,0), (84175081,53271844354354,1), (85730281,6632218696729,1),
  (85876081,29554283612479,1), (86751000,32351216912327,1), (86994000,24985514818577,1), (87236881,58221596161354,0), (87431281,62316926525479,1), (88519921,21728961708079,1),
  (88695000,52827868732952,0), (89200321,75763752267829,0), (89278081,61521430699354,0), (90220921,77413669536829,1), (91854000,36476010084827,0), (92097000,29110307991077,0),
  (93555000,64318363999202,0), (94303321,4611070042204,0), (95256000,12758449342952,0), (96004321,60295777870954,1), (96082081,46053456302479,0), (97200000,33235101163577,1),
  (97705321,36578217129079,0), (98658000,68443157171702,0), (100359000,16883242515452,0), (102303000,37359894336077,1), (104269561,45173500425679,1), (104509321,21110242732204,0),
  (105462000,21008035687952,0), (105705000,13642333594202,1), (105970561,21455939683804,0), (107163000,48850389602327,1), (109107000,69327041422952,1), (110808000,17767126766702,1),
  (112265881,49530067690729,1), (112266000,52975182774827,0), (112774561,5987965286929,0), (113967000,1415268118577,0), (114210000,73451834595452,0), (115327681,54479819497729,1),
  (117028681,30762258755854,1), (117368881,57779654035729,0), (117369000,57099975947327,0), (117537361,66622424922679,0), (118049281,32412176024854,1), (118729681,7044698013979,1),
  (119313000,77576627767952,0), (119578561,69922259460679,0), (120430681,62729405842729,0), (120771000,33382415205452,1), (120939361,19187303438929,1), (121256881,60283992747604,0),
  (121451281,64379323111729,0), (122471881,66029240380729,0), (122640361,74872011267679,0), (122957881,36566432005729,0), (124172881,42311679638854,1), (124416000,2299152369827,0),
  (124658881,12848871263854,1), (125533681,70978992187729,0), (126554281,72628909456729,0), (126700081,16148705801854,1), (127575000,65349562292327,0), (127642921,32040944639329,0),
  (127818000,57983860198577,0), (129444361,59404036870804,0), (129519000,6423945542327,1), (130977000,41632001550452,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 54225943990457, [
  (8514601,23531041595539,1), (10691881,49987950273739,0), (31478101,66113465229289,0), (70863541,76293385454764,0), (77405101,25168827119914,0), (87601381,90516642853114,1),
  (91854000,13281305881082,1), (116790541,35348747345389,1), (129105900,89856877954082,1), (133528381,49572004743739,0), (153090000,70057870726082,0), (157585500,12172117801082,1),
  (161696941,76584547325764,0), (167217901,107640427080664,1), (190181401,24113365337539,1), (208644541,79568956503514,1), (229635000,14919091405457,1), (234130500,83142823857332,1),
  (237289500,22016162011082,0), (239160481,119341668082114,0), (244944000,29113232616707,0), (248345881,10265152158739,0), (253550941,120804756483889,0), (254571541,38624318394139,1),
  (259071901,25751150861914,1), (262123981,35814606338989,1), (271309381,52847575792489,0), (276514441,37277694740764,0), (282035401,68333574495664,0), (282195900,105688804689707,1),
  (294272881,95429999426239,0), (304998901,110915998129414,1), (313834500,92986868067332,0), (321489000,100083938672957,1), (331014481,37452391863364,1), (350819100,93248567129957,1),
  (353977981,80034815497114,0), (358740900,50550025369082,1), (386126881,13540723207489,1), (390379500,37848088746707,0), (396852901,29026721910664,0), (414295441,40553265789514,0),
  (427364100,38109787809332,0), (432053881,98705570474989,0), (435285900,121520731425332,0), (442779901,114191569178164,0), (491758981,83310386545864,1), (503909100,109080493865582,1),
  (511563600,116177564471207,0), (513191581,123053981937364,0), (519485400,73479022710332,0), (536155081,39526920194239,0), (551124000,60777086087957,0), (599686740,100732235997632,1),
  (605045581,41164705718614,1), (607742881,22145596359364,1), (630706381,64728019993114,1), (631216681,23637800948239,1), (635323500,12735377372957,0), (650972581,220067609239,1),
  (653669881,107310443626864,0), (656999100,124912420601207,0), (676231740,45593456677007,0), (676633381,23783381883739,1), (677143681,108802648215739,1), (696899581,85384914876739,0),
  (700107181,25275586472614,0), (723070681,67858010106364,1), (730103220,89403150705107,0), (746034181,110440433740114,1), (749120400,34172170125332,1), (752776740,116564162733257,0),
  (756774900,41269240730957,0), (764633520,65370164602982,0), (791961181,69495795630739,0), (806648220,34264371384482,0), (814302720,41361441990107,0), (821837340,68498190529007,1),
  (825398100,28829003171207,1), (836976240,68522454018257,0), (841178520,10231385282357,0), (860341381,112223800199989,0), (874586041,53364388113514,1), (883815181,113716004788864,1),
  (890847720,112332148046357,0), (901943100,99799709227457,0), (905866740,6286604092007,0), (906036840,20456481814007,1), (913521240,13383674697632,1), (917519400,64198238072207,0),
  (950018101,3877615303039,0), (966440041,97584597271639,0), (970940401,84711429739414,1), (972981601,46460038936789,1), (974927340,84330117264632,1), (975047220,64290439331357,0),
  (978488100,44660929906832,1), (988382941,96237973618264,0), (994064400,9059458751582,1), (995945101,89042462570539,1), (999677700,98336967446957,0), (1007332200,105434038052582,0),
  (1012367041,56639959162264,0), (1016867401,43766791630039,0), (1029104881,70863216560614,0), (1034309941,55293335508889,0), (1036283220,121067004176357,0), (1041872101,48097824461164,1),
  (1043937720,2054589405107,0), (1051472340,29191337944007,0), (1058294041,15695321052889,0), (1059126840,36288408549632,1), (1062794401,2822153520664,1), (1065846481,12885608997739,1),
  (1066781340,43385479155257,1), (1070609400,80030164807832,1), (1070813520,97034018074232,1), (1078468020,104131088679857,1), (1081257541,58277744686639,0), (1086122520,111228159285482,1),
  (1104221041,100860168320389,0), (1108721401,87987000788164,1), (1120482720,73025295461357,0), (1126163941,99513544667014,1), (1127184541,17333106577264,1), (1128137220,80122366066982,0),
  (1133726101,92318033619289,1), (1135671840,107259114605882,0), (1139232600,67589927248082,1), (1143326340,114356185211507,0), (1143922381,31556363975614,0), (1149127441,15986482923889,1),
  (1152767700,114168894182582,0), (1160422200,121265964788207,1), (1162667520,56089379964857,0), (1168076700,2253550016957,0), (1172090941,58568906557639,0), (1177611901,89624786312539,1),
  (1189849381,116721211243114,0), (1195054441,101151330191389,0), (1200575401,6097724569414,0), (1204682220,24983586746357,0), (1219871340,59217405890882,1), (1223903520,112865944809857,1),
  (1227355740,52144598774507,1), (1229312700,59030114861957,0), (1235010240,59241669380132,0), (1235776381,75776573133739,1), (1246502401,91262571836914,1), (1264965541,20608677626014,0),
  (1269465901,7735510093789,1), (1281227220,95954292802607,1), (1288761840,123091041341507,1), (1296416340,4078626570257,1), (1308103020,64824236094857,0), (1315392901,92900357361289,0),
  (1315757520,71921306700482,0), (1318444981,102963812838364,1), (1332835441,104426901240139,0), (1339877581,16597922852989,1), (1357772220,40815513481982,0), (1365306840,67952262020882,0),
  (1366996500,124633390474832,0), (1374651000,5620975703582,1), (1385804581,101762770120489,0), (1388100240,75073596115757,0), (1390057200,81959112203207,0), (1392302520,16782527379857,0),
  (1410298981,21074536619614,1), (1424689441,22537625021389,1), (1431731581,60818132011114,1), (1434428881,41799022651864,1), (1449506340,19910553305882,1), (1451196000,76591681759832,1),
  (1454695081,103400555644864,1), (1456225981,106239383887114,0), (1476502020,94850304041732,1), (1480355881,854384542489,0), (1503829681,2346589131364,0), (1520086500,14355831833582,1),
  (1526051340,90881259362132,1), (1526282881,86019231809989,0), (1526793181,44929012765114,1), (1533705840,97978329967757,1), (1535395500,28549973044832,1), (1558456200,111985180150082,1),
  (1592476081,106676126693614,1), (1611940500,99520679101082,1), (1629592020,110682230777357,0), (1679923668,87884315278817,0), (1684850101,105420317814289,1), (1686795840,113810256703382,0),
  (1687027381,5767741115614,1), (1688485500,44381899780457,1), (1691644500,109364723311082,1), (1711546200,1707621508832,0), (1757376000,108255535231082,0), (1763936881,46296433694989,0),
  (1768189500,54225943990457,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 24506115893377, [
  (2347380,67117655714227,0), (8675100,6526870359127,1), (15321960,73574285744077,1), (54043319,125683703412326,0), (77006819,109305848168576,0), (90274619,21374963126576,1),
  (91513919,38106372070826,0), (96364199,85784821689626,0), (97637519,16924345955576,0), (103508399,19035962762876,0), (108183600,74767933874752,0), (119478359,50670006804476,1),
  (123050459,17295577341101,1), (124819380,102603008742352,1), (126471899,2658107519126,1), (137440919,5350661583326,1), (140128380,122802363542977,1), (142291199,53029111202126,1),
  (143564519,110278120844951,0), (160404419,115082291716451,0), (160744500,47435113234627,1), (165405359,17914296316976,1), (166041900,24799010870752,0), (168977459,110649352230476,0),
  (172398899,96011882408501,1), (188368859,1536441073226,1), (191940959,94271496986726,0), (201751560,72943435023577,1), (203269619,92917594286576,1), (225688680,49332518093977,0),
  (237867959,61515786499226,1), (245964600,4343156326627,1), (249196619,60161883799076,0), (262600380,32178231194227,0), (283216500,82920466262752,0), (285563880,125532006083602,0),
  (295488000,68085075692752,0), (296946119,83751309701,1), (298538460,5879150736577,1), (310797000,88284430493377,1), (318087119,11028318067826,1), (324223560,108428788051702,1),
  (324550800,49182084460627,0), (339859800,69381439261252,0), (348160680,84817871122102,1), (362496060,95872432364827,1), (362823300,36625728773752,1), (363469680,105017225922727,1),
  (375532319,22503215376701,0), (379070399,74720670591626,0), (385072380,67663584222352,0), (390039419,77413224655826,1), (398046960,74120214252202,0), (403331400,22615296838252,0),
  (405688500,118405819290877,1), (411763619,44303960467826,0), (419126519,39853343296826,1), (421010460,41364503764702,0), (424997399,41964960104126,1), (426294900,115969071727627,1),
  (462004560,38004010503577,0), (462331800,104866792289377,0), (463780199,75958108543376,1), (465053519,7097632809326,0), (470924399,9209249616626,0), (484968060,5248300016077,1),
  (485941680,14393093573977,0), (508905180,107746868463352,0), (513429959,117200494327976,0), (522853380,123348292051102,0), (524758619,115846591627826,0), (543469500,47981041742752,0),
  (545816880,90592581563602,1), (552144600,30001796208502,0), (555741000,33145651172752,0), (558791460,97049211593452,1), (566433000,15225331255252,0), (582203819,1212003559826,0),
  (593649119,66713025896576,1), (628130819,94565778449201,0), (646686180,37322090915227,1), (651094319,78187923205451,0), (651653100,98242859724127,1), (664362119,116366523540326,1),
  (677595899,114027523176626,0), (681263460,6425079244702,0), (683597880,20167804015477,1), (687325619,99988668296576,0), (696572460,26624434045327,0), (700559399,97649667932876,1),
  (704214000,70910039084002,1), (716378699,21911186239001,1), (723522899,81271812689126,1), (734491919,83964366753326,0), (739342199,5533330995251,1), (746486399,64893957445376,0),
  (762456359,96528001486976,0), (766028459,63153572023601,0), (769158180,72807443943352,1), (792413399,32138246957876,0), (808383359,63772290999476,1), (809019900,116515000235752,1),
  (811955459,30397861536101,0), (812397600,121171857065377,0), (819044460,62109787073452,1), (826686000,106395392112127,0), (841995000,485261535877,0), (846247619,12666103592201,1),
  (854266500,111759356342752,1), (892174619,106019878481576,0), (906939180,2382666395227,0), (916960619,62319601235951,0), (934869600,30547724716627,1), (938101619,73264167994076,1),
  (941516460,97595140101577,0), (946800900,46090222687627,0), (966814380,78582154384852,1), (969764400,13334512200127,0), (985851119,13186035504701,1), (987430500,3214904076502,0),
  (1005474060,61478936352952,0), (1010053919,13539589205201,0), (1018626959,9106649719226,0), (1022048399,120578665274126,0), (1033017419,123271219338326,1), (1037867699,44840183580251,0),
  (1060831199,28462328336501,1), (1060981859,9725368695101,0), (1062104519,85711337979326,0), (1064553959,102460424608601,0), (1072650600,86232432545377,1), (1079297460,27170362553452,0),
  (1085068019,69333482735576,0), (1095614100,53476722057877,1), (1106908859,103079143584476,0), (1114519500,76819931822752,0), (1137483000,44064221335252,1), (1144773119,51972956177201,0),
  (1190155680,60797016764602,0), (1192522619,118004309064701,1), (1202218319,63447853486076,1), (1224732960,29900005094077,0), (1225181819,47069998242326,0), (1236991500,112305284850877,1),
  (1240041960,50099359894702,0), (1261413119,68870743333451,0), (1271225459,81169212791726,0), (1289017800,60646583131252,0), (1291739519,48042270918701,0), (1304326800,80845937931877,0),
  (1327936680,116481724593352,0), (1332903600,51293008025377,0), (1336393199,84147036165251,0), (1354506419,20090731302701,1), (1359507359,49032221280101,0), (1362513960,85584712922827,0),
  (1363079459,15657791816726,0), (1366500899,1020321994751,1), (1367798400,34079795508877,0), (1370155500,3760832584627,1), (1382470859,32654366036351,0), (1385477460,52829002435327,0),
  (1397371619,124035519249701,1), (1397736000,9124796815252,0), (1406557019,92262480076826,1), (1426471560,49468509174202,0), (1426798800,116331290960002,0), (1428397859,126008140925726,1),
  (1443298619,91279808762201,1), (1449435060,16712798686702,0), (1449762300,83575580472502,0), (1472011380,114613435921102,0), (1490270400,69565148537002,0), (1500294960,15159935374702,1),
  (1546670819,69998995583576,0), (1549270800,25707158611252,0), (1559938619,108177595918451,0), (1573172399,105838595554751,0), (1584141419,108531149618951,1), (1619099399,73082885067251,1),
  (1630068419,75775439131451,1), (1630408500,94930893441502,1), (1635069359,104716929108851,1), (1642062899,56705029823501,0), (1645730460,17889577915327,1), (1651014900,92494145878252,0),
  (1657989000,100294857672127,1), (1661604959,54964644401726,1), (1680845699,90698178262751,1), (1680952500,67539147184627,1), (1680996359,71961218621351,1), (1682119019,21837702528701,1),
  (1686724560,14529084654202,1), (1710661680,117027653101477,1), (1718860619,20855031214076,1), (1733625180,84271942613977,1), (1747573380,99873366201727,0), (1768189500,24506115893377,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 28579143488296, [
  (4981381,9253463485067,1), (8504881,80371483583192,0), (13486381,54808164551942,1), (23813881,11038563051317,0), (28795381,111584729396942,0), (44104381,42251808865067,0),
  (49328881,21593180875067,0), (54431881,124591692741317,1), (65933881,62491602814442,0), (69740881,55258772209442,0), (79946881,9036825188192,0), (81242881,119268167659442,1),
  (82668600,106210177343671,1), (96551881,49935247127567,1), (104101200,70288081509046,0), (106244460,28863026312521,0), (111860881,106711811972567,1), (114453000,48648515310796,0),
  (125873881,53257034346317,1), (142478881,94155456285692,1), (150028200,29343443399671,0), (152171460,114027873580021,1), (157787881,24822535753817,1), (160380000,7703877201421,1),
  (161774820,762092926996,0), (174522600,24320901124921,1), (187109881,28144322972567,1), (195955200,114508290667171,1), (206307000,92868724468921,0), (207701820,85926940194496,1),
  (218918700,30981228924046,1), (220449600,109485748392421,1), (244025460,32138597361271,0), (253628820,44982302085121,1), (266988960,74721020995021,1), (286288020,122358569303371,0),
  (289952460,117303444628771,0), (295852381,79132312525067,0), (299555820,4037663975746,1), (311161381,9799391993192,0), (312915960,33776382885646,0), (326470381,66575956838192,0),
  (334975381,112130657905067,0), (350284381,42797737373192,1), (356699700,34256799972796,0), (360611881,125137621249442,1), (367051500,12617233774546,1), (368446320,5675449500121,0),
  (378142020,40469293084621,0), (387422881,119814096167567,1), (391409820,48257873133871,0), (401105520,83051716718371,0), (401435881,66359318541317,0), (406538881,43248345030692,1),
  (411520381,17685025999442,0), (418040881,107257740480692,1), (432053881,53802962854442,0), (433349881,37924819948817,1), (437336820,7313235024496,0), (447032520,42107078608996,0),
  (447362881,110579527699442,1), (450696960,37051953934396,1), (458905500,56837442932671,1), (460300320,49895658658246,0), (462671881,41246607167567,1), (463967881,25368464261942,0),
  (477980881,98023172012567,1), (479276881,82145029106942,0), (481382881,40579361213192,0), (490033800,55709190682546,1), (506227320,8951020548871,1), (512000881,28023005526317,1),
  (523907881,16133895793817,0), (526459381,67633151726942,0), (527309881,84799570371317,0), (528160500,125208489426421,1), (535960800,14764552573171,0), (541768381,124409716571942,1),
  (542550960,81272163092521,1), (542618881,15466649839442,1), (557077381,55076796040067,0), (557927881,72243214684442,1), (558924300,57346976206921,1), (581844060,36433234958521,0),
  (581887800,99929399840671,1), (586723381,22901676188192,1), (604851300,16402338097546,0), (620014500,43319213207671,1), (650778300,101567185365046,0), (651482881,68906984912567,1),
  (665941500,2374575098296,0), (666791881,125683549757567,1), (673698060,80653444116646,1), (687082381,30787310194442,1), (712718881,43794273538817,0), (717700381,18230954507567,0),
  (719625060,39708806007271,1), (724220881,107803668988817,1), (736127881,95914559256317,1), (742632300,19677909146296,1), (743336881,31237917851942,1), (754838881,95247313301942,1),
  (765552060,124873653274771,1), (766745881,83358203569442,0), (770147881,25914392770067,0), (771573600,122588032587421,0), (780759000,89177207890171,1), (788515560,41346591531646,1),
  (794537100,39060970844296,1), (802871881,97901854566317,1), (803722500,5650146147046,1), (811479060,83929015165396,1), (814778881,86012744833817,1), (818180881,28568934034442,0),
  (826686000,48232569780796,1), (830087881,16679824301942,0), (834442560,401953422271,0), (845396881,73456389146942,1), (847948381,124955645080067,0), (848798881,16012578347567,0),
  (863427600,40698756368671,0), (864107881,72789143192567,1), (886391100,83281180002421,1), (908212381,80224169541317,1), (918540000,92452778938921,1), (923521381,10891249009442,1),
  (938830381,67667813854442,1), (964467000,51508140829546,0), (969448381,55111458167567,1), (972223560,3677524471021,0), (1022555208,90093358218901,0), (1024172100,86556751051171,0),
  (1045604700,50634655216546,0), (1047747960,9209600020021,0), (1055956500,28995089018296,0), (1068568200,93217078850296,0), (1078920000,71577512652046,1), (1088234881,14571211545692,0),
  (1101883500,114159936285796,1), (1105649881,29782108496942,1), (1120958881,86558673341942,1), (1124847000,30632874542671,1), (1126241820,23691090268246,0), (1137458700,94854864374671,0),
  (1139601960,53429809178146,1), (1139669881,85891427387567,1), (1149205320,66273513901996,1), (1151576881,74002317655067,0), (1154128381,125501573588192,1), (1154978881,16558506855692,0),
  (1162565460,96012232811896,1), (1166885881,4669397123192,1), (1183385700,53910226265296,0), (1200055381,43612297369442,1), (1200905881,60778716013817,1), (1218095820,67911299426371,1),
  (1220467381,77277888703817,0), (1229312700,12965588155921,1), (1241059320,110493723060121,1), (1251085381,64721533016942,1), (1264022820,26966661316996,1), (1300346460,99287803860646,1),
  (1308555000,119073292858921,0), (1319645520,20815866792121,0), (1342609020,63398290425871,1), (1355876820,71186870475121,0), (1362646800,34417978865671,1), (1363796881,27673495740692,1),
  (1365572520,105980714059621,1), (1379105881,84450060585692,1), (1385610300,77000402499421,1), (1401803820,30242232365746,1), (1411499520,65036075950246,0), (1429690381,12494372406317,1),
  (1460308381,126047502096317,1), (1475617381,56714581564442,0), (1490926381,113491146409442,1), (1496029381,90380172898817,0), (1501132381,67269199388192,0), (1503353520,109256285108371,1),
  (1506113881,41705880356942,0), (1521422881,98482445201942,1), (1531750381,54712843701317,0), (1546311060,59362232299771,0), (1561518000,23665786915171,1), (1573870381,106165883464442,0),
  (1592238060,18417594190396,1), (1598259600,16131973503046,0), (1604488381,93609527777567,0), (1654820029,46935225590327,0), (1669976881,28219424248817,1), (1676335500,110468419707046,0),
  (1684092060,62637803348521,1), (1685285881,84995989093817,1), (1700594881,15663068561942,1), (1722262500,69523781597671,0), (1730019060,21693165239146,0), (1731212881,3106712875067,0),
  (1768189500,28579143488296,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 66954831368779, [
  (867481,187473687777083,0), (882720,180599867047954,0), (9372481,208097653639583,1), (11832361,232413418512983,0), (12379201,78816814677308,1), (12562920,67718027227204,0),
  (14475481,220472033157083,1), (14704200,63609165795529,0), (14969761,22988502938108,1), (17877481,228721619502083,1), (18527760,81302346075304,1), (20337361,14830578663608,0),
  (23474761,43612468800608,0), (27335160,102567946431304,0), (31273920,90404389675954,0), (31485481,23513159170208,0), (31714200,84233131658029,1), (31979761,64236434663108,0),
  (33904681,39966500824958,1), (36603720,223910195359204,0), (37082761,76610814180608,0), (39778801,203487051493433,0), (40713120,160077384192079,0), (41139601,63862802604308,0),
  (42262920,156662972065954,1), (42409681,60590466687458,1), (42450361,68452889906108,0), (44881801,215861431010933,1), (48283920,111028355538454,0), (49309801,173664142127183,0),
  (49644601,84486768466808,0), (52731000,130889125542529,1), (59272920,177286937928454,0), (61891801,18902557024058,1), (62917801,206662487507183,1), (64522681,114212777929958,1),
  (67435200,127543459969279,0), (71757601,138109079709308,1), (73262160,158252654260054,1), (76434120,203387712503329,1), (77983920,199973300377204,0), (79927801,9703613520308,1),
  (80262601,158733045571808,1), (86640120,215762092020829,1), (88452000,174199453853779,1), (89969760,167923002697804,1), (92396401,204037023916433,0), (96352200,162604201935529,1),
  (100019761,229228161563108,0), (100901401,224660989778933,0), (105462000,194823419716279,1), (105934201,67473633452933,0), (108030481,209128851932708,0), (108524761,11645321713733,1),
  (108983160,201562982571304,1), (109406401,7078149929558,1), (112003920,3014426390329,0), (118251720,84698425787329,1), (118995361,15861776956733,1), (119725920,197649012160954,1),
  (122132761,44643667093733,0), (125040481,12169977945833,0), (129931920,210023391678454,1), (130637761,65267632956233,1), (130714920,25700788839079,1), (132073200,205914530246779,1),
  (135715320,121752817786954,0), (138436801,204518249786558,0), (142700760,231857296871554,1), (148642920,232709754127204,1), (149083200,226538496109279,0), (149572681,82245630843083,1),
  (149613361,90108054061733,0), (154675681,94620010360583,1), (155333401,118447565587058,1), (158077681,102869596705583,0), (159710760,14274457022179,0), (159894000,22613304764404,0),
  (160776720,136258340443579,1), (161714160,27290471033179,1), (163180681,115243976223083,0), (163838401,139071531449558,1), (164977801,215943272145308,0), (166093200,8955656259904,1),
  (170415601,139140278002433,0), (170982720,148632719961079,1), (171436320,165063146098204,1), (173482801,236567238007808,0), (176904000,43237270626904,0), (178421760,36960819470929,1),
  (178724160,47914436895679,1), (178920601,159764243864933,0), (180190681,156491907948083,0), (182479201,14882520503558,0), (184804200,31642018708654,0), (185951401,192693842692058,0),
  (188627760,49335198988429,0), (190147320,187749508546954,0), (193080481,177161704845833,0), (196087201,47880865883558,1), (197435160,70600799344429,0), (201373920,58437242589079,0),
  (201585481,197785670708333,1), (204592201,68504831746058,0), (207182761,12676520006858,1), (210813120,128110237105204,1), (212625000,86547598938154,1), (213097201,89128797608558,0),
  (218383920,79061208451579,1), (219166920,132945411324079,1), (222831000,98921978455654,0), (223486801,172551102699683,1), (223698481,13201176238958,0), (223713720,212567014134829,0),
  (224192761,53924451731858,0), (231152760,100895113644679,1), (232697761,74548417594358,0), (234663361,58140906974858,0), (235393920,99685174314079,0), (236074320,5227410663829,0),
  (237800761,86922797111858,1), (240496801,213799034424683,1), (242878320,13476997008829,1), (245599801,226173413942183,1), (246305761,107546762974358,0), (248230681,83276829136208,1),
  (249001801,234423000287183,1), (250027801,183976125058433,1), (250166160,134535093518179,0), (253084320,25851376526329,1), (254104801,8590574092808,1), (254545200,116200278744904,0),
  (255465601,107173130915558,0), (256740120,183794944933954,1), (258552000,142232306766904,1), (260069760,135955855610929,0), (265093920,188630119152829,0), (267529201,221122179128558,0),
  (271001401,160726695605183,1), (271114920,142995502625329,0), (271795320,48537738975079,0), (273256200,138886641193654,1), (277079760,156579821473429,0), (279083160,169595835484429,1),
  (280645801,20015596451558,1), (283462200,151261020711154,0), (288805320,69161704837579,0), (290266200,159510607056154,1), (292461120,227105273245204,1), (293114401,214349006847683,0),
  (294089760,177203787335929,0), (295155720,60980865045454,0), (296093160,190219801346929,0), (300814920,231940447464079,0), (305815320,89785670700079,1), (306835920,186305830936579,0),
  (308748481,219440834863958,0), (309471120,9522433395829,0), (312165720,81604830907954,0), (314345761,34331684162483,1), (314804160,212906163795679,0), (317041801,161207921475308,0),
  (317253481,1857995014583,1), (325987200,202820935367404,0), (330649801,194206266855308,0), (330876720,104291193356704,0), (331355761,75579615887483,0), (333321361,59172105267983,1),
  (336193200,215195314884904,0), (339154801,214830232717808,0), (339860761,96203581749983,1), (341785681,71933647911833,1), (341826361,79796071130483,0), (346820760,2931275797804,0),
  (350331361,100420036992983,1), (352762920,3783733053454,0), (354904200,237881677333654,1), (356051401,128759548518308,1), (358795681,113181579636833,1), (362202120,73456727569579,0),
  (362628601,128828295071183,0), (365531760,25617638246554,1), (365695801,226255255076558,1), (366030601,137077881416183,1), (367535160,38633652257554,0), (369659401,161757893898308,1),
  (370555920,78291901788454,1), (370798801,422828882183,0), (371914200,20298837484279,1), (372403681,146179925016833,1), (374692201,4570537572308,1), (379303801,21046794744683,0),
  (380913120,96143090018329,0), (383197201,25194503434808,1), (383607720,168225487530454,1), (384545160,59257618120054,1), (389266920,100978264237204,0), (392931000,66954831368779,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1, [
  (50331648,336306354311656,1), (100663296,78660889983586,0), (150994944,1788023351950291,1), (201326592,139661722504396,1), (251658240,467225664305401,1), (301989888,1380591789529681,1),
  (352321536,1488393351646111,1), (402653184,968382292988566,0), (452984832,698321508213421,0), (503316480,1412987640614551,0), (553648128,2067600183376456,0), (603979776,651910593309886,1),
  (654311424,150863934606841,0), (704643072,423290641127446,0), (754974720,1779982036908076,0), (805306368,136456414972606,1), (855638016,649184822161786,1), (905969664,422025636192616,0),
  (956301312,1341416503180846,1), (1006632960,360458557559101,1), (1056964608,961440346519381,0), (1107296256,1363202168729311,1), (1157627904,574117102119016,1), (1207959552,251533950947371,0),
  (1258291200,1325125835908876,0), (1308622848,1190940430983031,1), (1314805079,156561226659338,1), (1318032119,138612483797288,1), (1318349639,2005191388838138,1), (1319295719,828985009640288,0),
  (1343524439,2071806798574013,1), (1345831319,319779292495163,0), (1348650119,45804637416038,1), (1374408119,1090703136435413,1), (1376041079,2114806785303713,0), (1376449319,226971446113913,0),
  (1379585639,1819575696075638,0), (1380531719,643369316877788,1), (1380628919,1521036915560663,1), (1404760439,1886191105811513,1), (1407067319,134163599732663,0), (1457398967,1358165533538678,1),
  (1507730615,1990947266120768,0), (1558062263,601534168565558,1), (1608393911,140236857512798,0), (1658725559,1249692188482238,1), (1709057207,1205521637083628,0), (1759388855,1611478339734218,1),
  (1809720503,239905575690008,1), (1860052151,2126848193421998,1), (1864030439,494073410092763,1), (1864296119,1749638845742288,1), (1865929079,629881243203713,0), (1868650679,1622100240848588,1),
  (1869156119,611932500341663,1), (1870419719,1302305026184663,0), (1894648439,401265563711513,1), (1896547079,537073396822463,1), (1899774119,519124653960413,1), (1925266439,308457717330263,0),
  (1925532119,1564023152979788,1), (1929886679,1436484548086088,0), (1930392119,426316807579163,0), (1955884439,215649870949013,0), (1956150119,1471215306598538,0), (1957783079,351457704059963,1),
  (1960504679,1343676701704838,0), (1962370919,1901549085723788,1), (1988401079,258649857678713,1), (1988809319,514675769895788,1), (1991122679,1250868855323588,0), (1992988919,1808741239342538,0),
  (2017120439,30034178186513,0), (2021740679,1158061008942338,1), (2022563639,2014472173476263,1), (2023606919,1715933392961288,1), (2047738439,2081087583212138,1), (2048004119,1192791767454788,0),
  (2098335767,1832104269058928,0), (2148667415,710817705035393,1), (2198999063,490783471883933,0), (2249330711,1393761502635548,1), (2299662359,164459104797488,1), (2349994007,1679460372603878,0),
  (2400325655,331348778648843,0), (2450657303,129154879008383,1), (2500988951,1236511587137873,1), (2507008439,688969887493388,0), (2511628679,1816996718249213,1), (2512134119,806828977742288,0),
  (2513397719,1497201503585288,0), (2542246679,1724188871867963,0), (2542752119,714021131361038,1), (2544112919,138200004480038,1), (2568244439,503354194730888,1), (2570143079,639162027841838,0),
  (2573687639,343930938613763,0), (2574633719,1311585810822788,0), (2598862439,410546348349638,1), (2601169319,802380093677663,1), (2603482679,1538573179105463,1), (2604305639,251123092232513,0),
  (2629746119,1573303937617913,1), (2634100679,1445765332724213,0), (2660098439,224930655587138,0), (2660364119,1480496091236663,1), (2661997079,360738488698088,1), (2665224119,342789745836038,1),
  (2666487719,1033162271679038,1), (2690716439,132122809205888,0), (2690982119,1387688244855413,0), (2693023319,523956554533913,1), (2743354967,383683146535553,1), (2793686615,1211361356518268,1),
  (2844018263,406637691164933,1), (2894349911,1699408676717798,1), (2944681559,1639485143283488,1), (2995013207,231039250080503,0), (3045344855,831892430131718,1), (3095676503,45009098289383,1),
  (3146008151,1542158761220123,1), (3151885079,1019674198004963,0), (3152293319,1275700110222038,0), (3180604439,791058518512763,1), (3182503079,926866351623713,1), (3185224679,1919085349268588,1),
  (3186047639,631635262395638,0), (3187090919,333096481880663,0), (3211488119,1953816107781038,0), (3213529319,1090084417459538,1), (3215842679,1826277502887338,1), (3216348119,816109762380413,1),
  (3216665639,538827416014388,1), (3217611719,1506482288223413,0), (3217708919,240288635499413,0), (3241840439,605442825750263,1), (3242106119,1861008261399788,1), (3244147319,997276571078288,0),
  (3247283639,446019569633138,1), (3248326919,147480789118163,1), (3272458439,512634979369013,1), (3274357079,648442812479963,1), (3274765319,904468724697038,1), (3277584119,630494069617913,1),
  (3278847719,1320866595460913,0), (3303342119,1675392568637288,0), (3307696679,1547853963743588,0), (3308519639,260403876870638,0), (3309465719,1228058749079663,0), (3309562919,2105726347762538,1),
  (3333960119,1582584722256038,0), (3335593079,462827119717463,0), (3385924727,1374994689682478,0), (3436256375,1501045581022943,0), (3486588023,1164073461431108,0), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1728283073451281, [
  (8443440,599678771651306,1), (14968919,1921200251850553,0), (50203919,353484218216803,1), (61236000,1542667380688781,1), (111567648,271451925120086,1), (143502840,95010326995931,0),
  (152749919,640451971789303,1), (171120719,1470154118437678,1), (172675919,167868525454303,0), (204738840,2053255885640306,1), (213985919,547644125408053,1), (216464400,534479540904656,1),
  (247082400,441671694523406,0), (262294200,2076621856868906,1), (277700400,348863848142156,1), (292912200,1983814010487656,1), (293592719,1284538425675178,0), (323530200,1891006164106406,0),
  (336457919,362028432645553,0), (370234800,1164129218686781,0), (397693919,269220586264303,1), (431470800,978513525924281,1), (436149479,1409005041748978,1), (467713440,1351422327339431,1),
  (469339920,1515732481272356,1), (477300719,1006114886531428,0), (477640800,1995569671029281,0), (497385479,1316197195367728,0), (499957920,1422924634891106,1), (508258800,1902761824648031,1),
  (528949440,1165806634576931,1), (551124000,57741838588781,1), (559567440,1072998788195681,1), (561193920,1237308942128606,1), (569494800,1717146131885531,1), (582422519,1347029042238553,1),
  (591811920,1144501095747356,0), (600112800,1624338285504281,0), (608481720,1141613740526606,0), (620803440,887383095433181,0), (647753879,1755281428580353,0), (651421440,794575249051931,0),
  (669717720,955998047764106,0), (720049368,971099343039536,1), (766130519,1068605503094803,0), (770225879,1569665735817853,1), (785534879,474533148519103,1), (791781599,424684040935828,0),
  (798206400,914991711067781,0), (847716840,104291111634056,0), (853017599,331876194554578,0), (892198919,149306956178053,0), (897583799,1669752860054953,1), (905272200,127657082862656,1),
  (908006879,288917455756603,0), (953434919,56499109796803,1), (969242879,196109609375353,0), (994744919,436274709750553,0), (1014670919,2107552514822428,0), (1015351319,867845926827553,0),
  (1036725599,53452655410828,1), (1081291799,1391329320911203,1), (1091896319,1823766744554428,1), (1117216919,250659016988053,1), (1141309440,1453510958358806,0), (1142935920,1617821112291731,0),
  (1153132319,1730958898173178,1), (1159605720,1614933757070981,1), (1173553920,1525013265910481,1), (1178452919,157851170606803,0), (1190223720,1522125910689731,0), (1194102000,252638315989406,1),
  (1202545440,1267895265596306,1), (1214368319,1638151051791928,0), (1233163440,1175087419215056,0), (1251459720,1336510217927231,0), (1255338000,67022623226906,1), (1265407920,1246589726766731,0),
  (1282077720,1243702371545981,0), (1319295719,801937624492678,0), (1336840319,1452535359029428,1), (1347192000,1932460335490031,0), (1362160919,2023288882869928,1), (1398840840,577611128178431,1),
  (1429458840,484803281797181,0), (1441184400,1109888188468406,1), (1441767719,616321931730178,0), (1461852479,926404240566478,1), (1471802400,1017080342087156,1), (1502420400,924272495705906,0),
  (1517632200,415361406644531,0), (1563656400,738656802943406,1), (1579548719,1479434903075803,0), (1584324479,740788547803978,0), (1608125519,864428241056053,1), (1609486200,136937867500781,0),
  (1659817848,1594273095540836,0), (1660869479,1696709365530853,1), (1669361519,771620394674803,1), (1684670519,1820349058782928,0), (1688765879,177548040099103,0), (1695012599,127698932515828,0),
  (1702020719,1293819210313303,1), (1722105479,1603901519149603,0), (1730597519,678812548293553,0), (1750001879,84740193717853,0), (1763256719,1201011363932053,0), (1783341479,1511093672768353,1),
  (1807142519,1634733366020428,0), (1811237879,2135793598743478,0), (1817484599,2085944491160203,0), (1863819720,1624214541709106,1), (1868378519,1541925519639178,0), (1872473879,2042985752362228,1),
  (1878720599,1993136644778953,0), (1898316000,261919100627531,1), (1905813479,1325477980005853,0), (1923286799,1187152058872453,0), (1929614519,1449117673257928,1), (1939956599,1900328798397703,1),
  (1955673720,1345791002565356,1), (1959552000,76303407865031,1), (1990170000,2127356812890656,0), (1994945879,1857370059599728,0), (2001192599,1807520952016453,1), (2008297800,486631940103656,0),
  (2011200840,865315451960306,0), (2038915800,393824093722406,0), (2041818840,772507605579056,0), (2045758799,1001536366109953,1), (2056181879,1764562213218478,0), (2061067799,2050265030218078,1),
  (2068756200,888681423188906,0), (2072436840,679699759197806,0), (2122303799,1957457183836828,1), (2129992200,703065730426406,1), (2133672840,494084066435306,1), (2160610200,610257884045156,1),
  (2176939800,1132456699683656,0), (2178154919,344203433578678,0), (2178835319,1248358096990678,0), (2191228200,517450037663906,1), (2239390919,251395587197428,0), (2240071319,1155550250609428,1),
  (2290402967,1223839080752143,1), (2301307319,1062742404228178,0), (2306011799,1679033644693078,0), (2356343447,1990479032354668,0), (2406675095,1989767747775208,0), (2421543719,1275257641037053,1),
  (2428483799,1493417951930578,1), (2445561720,2004726711872231,1), (2476179720,1911918865490981,0), (2484334919,2024025453079303,1), (2525644919,259939801626178,1), (2559421800,959951956648031,0),
  (2568033720,1633495326347231,1), (2586880919,167131955244928,0), (2590039800,867144110266781,1), (2620657800,774336263885531,1), (2629269720,1447879633584731,0), (2648116919,74324108863678,0),
  (2666827800,1791392408990531,0), (2717159448,2079348772626836,0), (2728063800,1605776716228031,0), (2758681800,1512968869846781,1), (2809013448,631546369079336,1), (2840608440,590397987013181,1),
  (2850535800,1234545330703031,0), (2870280479,935685025204603,1), (2894081519,1059324718456678,0), (2901844440,404782294250681,0), (2952176088,2043402182222111,0), (2974721879,372444517499728,0),
  (2980968599,322595409916453,1), (3025534799,1660472075416828,1), (3042204599,229787563535203,1), (3086770799,1567664229035578,0), (3097193879,186828824737228,0), (3147525527,1329213796998943,1),
  (3158429879,94020978355978,0), (3164676599,44171870772703,0), (3171101400,153967370741531,0), (3202399800,1154848434048656,0), (3209242799,1382048536273078,0), (3225912599,2095225275798328,1),
  (3233017800,1062040587667406,0), (3270478799,1289240689891828,1), (3280901879,2052266537000353,0), (3326329919,1819848191040553,0), (3342137879,1959458690619103,0), (3342319319,1628870267153803,0),
  (3355489800,690809202142406,0), (3361114440,1156525849938806,0), (3362740920,1320836003871731,0), (3387565919,1727040344659303,1), (3391732440,1063718003557556,1), (3422350440,970910157176306,0),
  (3423976920,1135220311109231,0), (3432277800,1615057500866156,1), (3452968440,878102310795056,1), (3454594920,1042412464727981,1), (3462895800,1522249654484906,1), (3485212920,949604618346731,1),
  (3493513800,1429441808103656,1), (3514204440,692486618032556,0), (3515830920,856796771965481,0), (3536379000,1728283073451281,1)
])

private def orbList_0 : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10]
private def orbList_0_ok : PLift (∀ o ∈ orbList_0, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_1 : List Orbit := [orb11, orb12, orb13, orb14, orb15]
private def orbList_1_ok : PLift (∀ o ∈ orbList_1, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_2 : List Orbit := [orb16, orb17]
private def orbList_2_ok : PLift (∀ o ∈ orbList_2, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_3 : List Orbit := [orb18]
private def orbList_3_ok : PLift (∀ o ∈ orbList_3, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_4 : List Orbit := [orb19]
private def orbList_4_ok : PLift (∀ o ∈ orbList_4, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_5 : List Orbit := [orb20]
private def orbList_5_ok : PLift (∀ o ∈ orbList_5, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_6 : List Orbit := [orb21]
private def orbList_6_ok : PLift (∀ o ∈ orbList_6, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_7 : List Orbit := [orb22]
private def orbList_7_ok : PLift (∀ o ∈ orbList_7, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_8 : List Orbit := [orb23]
private def orbList_8_ok : PLift (∀ o ∈ orbList_8, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_9 : List Orbit := [orb24]
private def orbList_9_ok : PLift (∀ o ∈ orbList_9, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9)))))))))

set_option maxRecDepth 4096 in
private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok.down (forall_append orbList_1_ok.down (forall_append orbList_2_ok.down (forall_append orbList_3_ok.down (forall_append orbList_4_ok.down (forall_append orbList_5_ok.down (forall_append orbList_6_ok.down (forall_append orbList_7_ok.down (forall_append orbList_8_ok.down (orbList_9_ok.down)))))))))

private def list_0 : List ℕ := [1497279, 1498275, 1498373, 1498665, 1506143, 1506855, 1507725, 1515675, 1516179, 1516305, 1517273, 1517565, 1517595, 1525043, 1525755, 1666793, 1666875, 1667379, 1668219, 1668375]
private def rows_ok_0 : PLift (checkRows orbitTable list_0 [
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,11,1),(18,168,3),(8,65,2),(16,176,19),(20,117,69),(13,16,3),(5,135,144),(6,90,99),(9,153,4),(10,182,34),(19,13,177),(21,179,134),(12,101,31),(11,146,96),(17,126,152),(22,26,90),(24,39,118),(23,0,27),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,30,3),(18,156,171),(8,64,5),(16,81,129),(20,137,88),(15,20,90),(5,103,127),(6,147,22),(9,159,11),(10,17,70),(19,56,12),(21,181,135),(12,55,194),(11,20,149),(17,15,42),(22,128,197),(24,126,190),(23,0,28),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,74,65),(18,27,41),(8,124,61),(16,27,76),(20,46,189),(14,0,39),(4,19,28),(3,7,13),(9,71,116),(10,62,111),(19,191,147),(21,99,36),(12,130,70),(11,131,88),(17,96,116),(22,12,78),(24,6,88),(23,0,29),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,53,1),(18,33,49),(8,55,1),(16,97,154),(20,47,192),(15,74,47),(5,87,108),(6,71,93),(9,177,40),(10,167,18),(19,20,186),(21,157,106),(12,179,124),(11,22,152),(17,39,67),(22,31,98),(24,0,80),(23,0,30),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,78,14),(18,77,126),(8,174,140),(16,63,111),(20,39,184),(14,13,2),(4,29,4),(3,47,25),(9,90,141),(10,48,108),(19,15,184),(21,186,147),(12,58,23),(11,94,61),(17,38,72),(22,54,142),(24,168,41),(23,0,31),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,51,19),(18,86,133),(8,155,125),(16,124,180),(20,2,154),(15,52,35),(5,20,99),(6,4,86),(9,43,96),(10,183,44),(19,160,90),(21,74,15),(12,184,155),(11,80,52),(17,74,99),(22,82,166),(24,14,95),(23,0,32),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,15,40),(18,43,94),(8,80,46),(16,78,138),(20,190,146),(15,67,49),(5,48,136),(6,117,58),(9,128,188),(10,114,162),(19,61,18),(21,182,139),(12,80,48),(11,10,176),(17,103,133),(22,30,110),(24,128,196),(23,0,33),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,43,44),(18,139,56),(8,7,6),(16,137,190),(20,120,79),(15,15,1),(5,101,97),(6,106,102),(9,53,115),(10,139,6),(19,105,59),(21,27,185),(12,97,96),(11,6,3),(17,22,65),(22,162,60),(24,139,2),(23,0,34),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,76,71),(18,114,23),(8,98,99),(16,169,30),(20,36,188),(13,10,7),(5,17,22),(6,28,32),(9,97,160),(10,165,41),(19,23,189),(21,183,145),(12,149,150),(11,127,129),(17,88,124),(22,19,116),(24,43,130),(23,0,35),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,35,54),(18,144,63),(8,169,170),(16,118,182),(20,74,20),(15,93,87),(5,105,106),(6,120,125),(9,7,75),(10,81,144),(19,165,99),(21,78,21),(12,5,8),(11,74,76),(17,158,179),(22,178,79),(24,16,99),(23,0,36),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,41,40),(18,148,69),(8,153,159),(16,14,83),(20,170,127),(14,47,43),(4,32,35),(3,40,44),(9,13,79),(10,45,115),(19,1,166),(21,104,49),(12,169,174),(11,117,121),(17,57,94),(22,4,107),(24,10,94),(23,0,37),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,21,71),(18,157,75),(8,92,97),(16,89,167),(20,171,129),(15,65,53),(5,119,130),(6,13,24),(9,122,190),(10,153,27),(19,35,196),(21,160,121),(12,22,27),(11,0,9),(17,4,36),(22,24,123),(24,4,87),(23,0,38),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,88,47),(18,107,24),(8,135,142),(16,70,133),(20,23,175),(15,68,58),(5,139,2),(6,3,18),(9,138,10),(10,32,105),(19,183,129),(21,1,171),(12,170,178),(11,107,110),(17,71,104),(22,138,40),(24,183,60),(23,0,39),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,45,83),(18,25,151),(8,3,31),(16,55,123),(20,162,124),(14,8,6),(4,41,8),(3,28,3),(9,32,102),(10,33,112),(19,29,192),(21,189,159),(12,104,136),(11,77,104),(17,2,41),(22,49,164),(24,172,46),(23,0,40),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,20,87),(18,34,167),(8,181,15),(16,112,185),(20,134,94),(15,45,43),(5,49,121),(6,95,19),(9,170,59),(10,166,50),(19,171,116),(21,81,28),(12,29,66),(11,64,97),(17,27,77),(22,75,195),(24,18,105),(23,0,41),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,90,32),(18,71,115),(8,33,134),(16,174,193),(20,89,100),(14,46,11),(4,42,12),(3,30,5),(9,166,5),(10,19,55),(19,93,115),(21,9,25),(12,35,139),(11,134,44),(17,32,159),(22,117,66),(24,194,101),(23,0,51),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,72,26),(18,74,119),(8,50,157),(16,57,82),(20,107,114),(15,38,64),(5,47,112),(6,81,145),(9,163,195),(10,20,56),(19,198,7),(21,57,76),(12,60,159),(11,70,153),(17,149,63),(22,127,70),(24,163,58),(23,0,52),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,6,54),(18,45,87),(8,146,40),(16,79,109),(20,17,31),(13,22,34),(5,107,38),(6,2,80),(9,14,49),(10,54,90),(19,98,120),(21,2,16),(12,108,3),(11,192,100),(17,3,122),(22,179,136),(24,68,176),(23,0,53),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,94,1),(18,52,97),(8,24,130),(16,67,92),(20,151,168),(13,29,41),(5,118,50),(6,123,55),(9,92,121),(10,110,140),(19,83,96),(21,69,84),(12,49,151),(11,23,115),(17,168,90),(22,10,161),(24,195,102),(23,0,54),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,25,57),(18,36,81),(8,144,42),(16,183,24),(20,40,56),(15,34,62),(5,77,14),(6,62,144),(9,20,56),(10,91,122),(19,172,185),(21,3,18),(12,62,164),(11,63,154),(17,100,13),(22,88,41),(24,156,52),(23,0,55),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_1 : List ℕ := [1668765, 1676243, 1676829, 1677825, 1685693, 1685775, 1687119, 1687275, 1695143, 1695225, 1695729, 1696569, 1697145, 1705179, 1705305, 1706019, 1706595, 1714043, 1715469, 1715723]
private def rows_ok_1 : PLift (checkRows orbitTable list_1 [
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,49,54),(18,88,136),(8,139,39),(16,5,51),(20,150,165),(15,83,11),(5,63,145),(6,135,64),(9,44,72),(10,43,78),(19,114,136),(21,178,188),(12,183,89),(11,67,160),(17,121,31),(22,184,141),(24,32,150),(23,0,56),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,74,65),(18,131,41),(8,47,180),(16,172,2),(20,145,158),(14,21,38),(4,17,14),(3,17,16),(9,139,176),(10,116,152),(19,104,130),(21,12,30),(12,67,190),(11,125,68),(17,120,40),(22,18,177),(24,197,106),(23,0,57),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,86,87),(18,106,17),(8,165,93),(16,74,116),(20,87,103),(13,43,13),(5,51,45),(6,118,112),(9,173,29),(10,143,186),(19,106,135),(21,4,22),(12,132,59),(11,187,113),(17,87,5),(22,76,46),(24,71,178),(23,0,58),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,9,91),(18,99,16),(8,164,95),(16,181,28),(20,109,119),(15,76,16),(5,26,27),(6,35,37),(9,183,38),(10,174,25),(19,178,188),(21,5,24),(12,85,13),(11,56,182),(17,173,106),(22,183,154),(24,159,56),(23,0,59),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,58,3),(18,20,138),(8,69,25),(16,164,10),(20,3,25),(14,42,12),(4,49,18),(3,8,31),(9,113,161),(10,7,63),(19,113,143),(21,14,34),(12,88,41),(11,119,91),(17,1,131),(22,115,95),(24,198,110),(23,0,60),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,39,1),(18,21,142),(8,89,44),(16,45,91),(20,21,41),(15,28,72),(5,73,137),(6,21,83),(9,103,155),(10,10,65),(19,6,21),(21,65,88),(12,105,68),(11,51,11),(17,109,26),(22,122,102),(24,165,64),(23,0,61),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,62,71),(18,6,128),(8,52,20),(16,59,100),(20,81,101),(13,24,45),(5,147,68),(6,65,136),(9,33,84),(10,95,145),(19,92,126),(21,72,93),(12,93,61),(11,2,159),(17,139,66),(22,3,185),(24,199,111),(23,0,62),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,90,32),(18,160,115),(8,177,141),(16,177,36),(20,164,177),(15,21,70),(5,109,37),(6,5,79),(9,152,15),(10,75,128),(19,182,194),(21,6,29),(12,107,73),(11,46,12),(17,68,188),(22,83,65),(24,160,59),(23,0,63),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,41,40),(18,79,69),(8,83,75),(16,160,17),(20,76,96),(14,14,41),(4,30,25),(3,48,45),(9,82,142),(10,103,155),(19,122,154),(21,17,39),(12,111,100),(11,111,105),(17,85,12),(22,13,8),(24,201,114),(23,0,64),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,23,36),(18,83,72),(8,107,96),(16,38,94),(20,91,110),(15,73,25),(5,18,143),(6,138,115),(9,73,135),(10,104,157),(19,10,34),(21,67,91),(12,131,120),(11,41,31),(17,184,125),(22,22,15),(24,166,70),(23,0,65),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,56,63),(18,55,44),(8,186,182),(16,71,127),(20,1,27),(13,35,15),(5,76,65),(6,60,52),(9,118,178),(10,133,196),(19,124,157),(21,8,33),(12,172,166),(11,166,157),(17,53,175),(22,72,69),(24,76,185),(23,0,66),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,46,8),(18,62,54),(8,74,68),(16,53,105),(20,139,161),(13,44,23),(5,88,74),(6,40,26),(9,196,65),(10,177,51),(19,103,142),(21,75,97),(12,119,113),(11,189,186),(17,14,156),(22,103,101),(24,202,115),(23,0,67),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,67,40),(18,50,47),(8,30,27),(16,171,33),(20,186,5),(15,22,78),(5,55,52),(6,38,29),(9,164,36),(10,193,60),(19,58,79),(21,38,70),(12,0,195),(11,137,132),(17,24,162),(22,194,193),(24,12,141),(23,0,68),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,39,1),(18,118,142),(8,8,29),(16,64,136),(20,73,98),(13,11,42),(5,25,72),(6,34,88),(9,94,162),(10,24,102),(19,137,168),(21,10,37),(12,193,17),(11,155,184),(17,136,73),(22,172,182),(24,79,188),(23,0,69),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,0,81),(18,145,12),(8,81,109),(16,12,88),(20,104,125),(15,95,59),(5,110,21),(6,124,31),(9,2,76),(10,134,8),(19,52,73),(21,119,136),(12,57,84),(11,98,114),(17,194,138),(22,139,152),(24,54,171),(23,0,70),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,29,44),(18,122,154),(8,91,116),(16,46,114),(20,196,26),(13,17,0),(5,34,89),(6,8,66),(9,165,47),(10,80,150),(19,111,152),(21,80,103),(12,141,167),(11,181,15),(17,101,34),(22,1,14),(24,204,120),(23,0,71),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,52,75),(18,109,143),(8,43,77),(16,163,41),(20,60,82),(15,69,32),(5,142,59),(6,6,72),(9,130,12),(10,86,154),(19,65,86),(21,40,77),(12,19,51),(11,128,158),(17,113,52),(22,94,106),(24,13,144),(23,0,72),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,7,14),(18,28,100),(8,117,171),(16,148,29),(20,185,15),(14,9,44),(4,43,31),(3,32,19),(9,23,107),(10,88,160),(19,141,173),(21,20,51),(12,153,6),(11,102,144),(17,50,186),(22,9,37),(24,206,124),(23,0,73),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,13,81),(18,11,80),(8,111,167),(16,40,120),(20,68,97),(13,37,28),(5,120,100),(6,126,107),(9,133,25),(10,161,58),(19,121,161),(21,82,112),(12,165,18),(11,170,33),(17,174,129),(22,99,129),(24,207,125),(23,0,74),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,84,3),(18,40,120),(8,79,136),(16,101,186),(20,66,95),(14,23,5),(4,11,6),(3,29,24),(9,167,63),(10,188,79),(19,94,145),(21,138,165),(12,37,102),(11,133,1),(17,176,130),(22,59,89),(24,50,170),(23,0,75),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_2 : List ℕ := [1716045, 1723493, 1723575, 1865243, 1866669, 1866825, 1867215, 1876119, 1876275, 1876695, 1884143, 1884729, 1885823, 1886115, 1893593, 1894305, 1895019, 1895273, 1903125, 1904469]
private def rows_ok_2 : PLift (checkRows orbitTable list_2 [
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,37,14),(18,2,73),(8,63,127),(16,159,48),(20,118,143),(15,12,86),(5,82,69),(6,122,109),(9,105,189),(10,170,69),(19,68,97),(21,42,85),(12,38,106),(11,120,185),(17,192,142),(22,191,23),(24,15,146),(23,0,76),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,88,47),(18,89,24),(8,131,16),(16,145,37),(20,58,90),(14,32,25),(4,20,36),(3,18,36),(9,187,88),(10,171,74),(19,149,181),(21,23,59),(12,177,65),(11,95,169),(17,134,79),(22,105,148),(24,1,131),(23,0,77),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,70,44),(18,92,29),(8,150,32),(16,20,110),(20,77,108),(15,5,84),(5,138,32),(6,53,89),(9,174,77),(10,172,76),(19,27,53),(21,73,111),(12,191,81),(11,17,101),(17,30,177),(22,112,156),(24,169,83),(23,0,78),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,38,91),(18,135,162),(8,168,118),(16,66,107),(20,174,65),(14,22,26),(4,21,39),(3,21,38),(9,131,180),(10,159,16),(19,14,88),(21,50,143),(12,115,69),(11,151,109),(17,164,185),(22,171,48),(24,24,174),(23,0,88),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,42,63),(18,116,140),(8,156,113),(16,157,0),(20,48,135),(13,1,6),(5,64,113),(6,97,0),(9,57,106),(10,52,109),(19,4,77),(21,110,184),(12,128,82),(11,37,190),(17,98,128),(22,62,144),(24,25,175),(23,0,89),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,69,22),(18,101,130),(8,72,26),(16,80,135),(20,136,6),(15,79,88),(5,29,75),(6,39,92),(9,172,41),(10,35,89),(19,57,164),(21,43,137),(12,133,90),(11,81,36),(17,20,56),(22,145,25),(24,184,140),(23,0,90),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,93,19),(18,149,15),(8,66,22),(16,96,158),(20,44,133),(15,30,42),(5,11,66),(6,104,15),(9,3,60),(10,181,42),(19,26,102),(21,7,109),(12,56,12),(11,84,43),(17,46,76),(22,43,120),(24,72,8),(23,0,91),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,24,1),(18,7,70),(8,172,160),(16,152,6),(20,111,191),(13,26,30),(5,5,128),(6,70,48),(9,24,87),(10,141,9),(19,8,85),(21,114,187),(12,148,134),(11,29,21),(17,172,11),(22,163,55),(24,29,177),(23,0,92),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,55,57),(18,163,60),(8,88,76),(16,77,143),(20,187,84),(15,24,44),(5,115,90),(6,7,132),(9,146,16),(10,126,185),(19,64,174),(21,44,142),(12,156,145),(11,75,62),(17,110,145),(22,42,137),(24,187,143),(23,0,93),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,48,32),(18,166,64),(8,129,120),(16,72,128),(20,159,49),(15,80,94),(5,122,96),(6,68,50),(9,185,58),(10,148,15),(19,179,49),(21,86,167),(12,25,14),(11,177,162),(17,189,18),(22,52,149),(24,49,192),(23,0,94),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,4,65),(18,82,19),(8,190,11),(16,58,121),(20,105,180),(14,16,30),(4,33,45),(3,0,12),(9,74,143),(10,149,23),(19,25,112),(21,56,156),(12,163,173),(11,135,150),(17,132,165),(22,167,71),(24,31,179),(23,0,95),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,20,87),(18,57,167),(8,108,123),(16,165,34),(20,34,130),(13,36,5),(5,81,125),(6,63,101),(9,114,181),(10,178,59),(19,28,118),(21,46,151),(12,21,32),(11,194,19),(17,97,135),(22,36,143),(24,112,53),(23,0,96),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,82,57),(18,93,31),(8,163,178),(16,11,84),(20,166,63),(14,27,40),(4,3,15),(3,49,14),(9,34,101),(10,61,132),(19,3,80),(21,168,52),(12,43,72),(11,183,8),(17,69,102),(22,27,135),(24,84,23),(23,0,97),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,61,87),(18,102,39),(8,102,122),(16,87,170),(20,167,64),(15,19,48),(5,42,83),(6,49,94),(9,140,19),(10,164,46),(19,37,134),(21,11,123),(12,103,127),(11,69,90),(17,10,48),(22,38,147),(24,77,17),(23,0,98),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,84,3),(18,141,120),(8,13,51),(16,52,126),(20,156,59),(14,37,3),(4,9,48),(3,42,26),(9,48,123),(10,47,127),(19,32,128),(21,58,161),(12,181,26),(11,126,178),(17,9,55),(22,64,189),(24,33,181),(23,0,99),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,59,8),(18,150,129),(8,185,35),(16,108,187),(20,131,16),(15,96,37),(5,116,71),(6,129,87),(9,193,78),(10,179,71),(19,175,51),(21,149,31),(12,109,157),(11,116,165),(17,43,83),(22,96,20),(24,91,36),(23,0,100),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,89,71),(18,124,103),(8,0,45),(16,142,21),(20,30,128),(13,19,33),(5,39,146),(6,11,119),(9,157,50),(10,130,12),(19,16,109),(21,120,193),(12,189,34),(11,14,65),(17,150,180),(22,157,80),(24,34,182),(23,0,101),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,64,91),(18,155,134),(8,176,23),(16,4,90),(20,28,126),(14,48,19),(4,37,23),(3,41,27),(9,0,83),(10,147,36),(19,5,89),(21,170,60),(12,74,123),(11,173,30),(17,151,182),(22,118,45),(24,85,28),(23,0,102),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,50,36),(18,35,51),(8,41,126),(16,119,9),(20,35,138),(15,60,4),(5,53,70),(6,84,103),(9,6,98),(10,138,29),(19,131,19),(21,113,192),(12,20,98),(11,53,118),(17,197,45),(22,170,109),(24,200,155),(23,0,103),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,73,8),(18,14,26),(8,17,101),(16,132,25),(20,99,183),(13,40,12),(5,126,10),(6,130,17),(9,127,31),(10,21,118),(19,24,123),(21,122,197),(12,11,92),(11,5,89),(17,21,78),(22,53,196),(24,37,186),(23,0,104),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_3 : List ℕ := [1912493, 1912575, 1913079, 1914075, 1914465, 1921943, 1922025, 1922655, 2064279, 2064405, 2073143, 2073729, 2074569, 2074823, 2075145, 2082675, 2083305, 2084019, 2084175, 2084273]
private def rows_ok_3 : PLift (checkRows orbitTable list_3 [
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,52,75),(18,91,143),(8,38,152),(16,39,144),(20,86,178),(14,33,7),(4,22,2),(3,22,4),(9,175,89),(10,28,135),(19,41,153),(21,66,166),(12,24,137),(11,112,28),(17,170,23),(22,61,17),(24,40,189),(23,0,105),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,34,71),(18,96,147),(8,59,173),(16,113,16),(20,106,195),(15,6,57),(5,140,80),(6,54,143),(9,169,80),(10,30,136),(19,139,33),(21,116,196),(12,39,152),(11,42,139),(17,81,137),(22,68,29),(24,203,158),(23,0,106),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,66,1),(18,66,123),(8,151,57),(16,149,54),(20,14,123),(13,8,31),(5,56,7),(6,121,78),(9,28,124),(10,67,158),(19,42,155),(21,54,162),(12,91,1),(11,167,86),(17,147,191),(22,126,77),(24,121,62),(23,0,107),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,84,3),(18,58,120),(8,149,62),(16,61,162),(20,37,140),(15,0,56),(5,33,131),(6,41,140),(9,35,129),(10,98,2),(19,82,197),(21,55,163),(12,40,161),(11,35,140),(17,33,93),(22,35,187),(24,193,154),(23,0,108),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,11,1),(18,108,3),(8,145,56),(16,75,178),(20,148,57),(15,54,8),(5,12,117),(6,105,61),(9,55,151),(10,49,151),(19,47,167),(21,19,132),(12,168,87),(11,38,142),(17,62,112),(22,133,87),(24,82,26),(23,0,109),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,37,14),(18,152,73),(8,54,191),(16,31,147),(20,142,50),(14,4,36),(4,1,7),(3,10,15),(9,148,69),(10,124,37),(19,46,162),(21,68,172),(12,45,187),(11,106,54),(17,60,115),(22,160,132),(24,42,191),(23,0,110),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,18,8),(18,158,76),(8,78,18),(16,103,23),(20,160,71),(15,50,10),(5,78,94),(6,23,36),(9,144,61),(10,125,38),(19,148,40),(21,118,0),(12,71,4),(11,32,163),(17,163,16),(22,165,140),(24,205,162),(23,0,111),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,10,19),(18,164,84),(8,34,179),(16,93,7),(20,113,7),(15,36,91),(5,86,104),(6,43,56),(9,108,22),(10,68,169),(19,187,71),(21,154,45),(12,176,117),(11,99,40),(17,92,153),(22,186,159),(24,96,45),(23,0,112),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,0,81),(18,4,12),(8,194,10),(16,68,130),(20,197,157),(13,18,14),(5,0,24),(6,96,113),(9,136,9),(10,142,13),(19,132,74),(21,90,35),(12,52,63),(11,34,45),(17,61,190),(22,93,97),(24,152,132),(23,0,122),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,56,63),(18,30,44),(8,73,82),(16,18,85),(20,32,181),(15,9,99),(5,92,111),(6,46,59),(9,54,117),(10,53,123),(19,50,9),(21,174,133),(12,112,125),(11,161,171),(17,127,59),(22,56,58),(24,133,100),(23,0,123),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,64,91),(18,85,134),(8,112,147),(16,151,26),(20,132,93),(14,17,15),(4,34,10),(3,2,33),(9,70,145),(10,5,87),(19,138,78),(21,98,48),(12,9,42),(11,164,13),(17,169,114),(22,125,146),(24,65,47),(23,0,124),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,80,19),(18,59,110),(8,14,48),(16,62,140),(20,70,24),(13,39,38),(5,91,35),(6,67,9),(9,111,184),(10,39,120),(19,140,81),(21,92,41),(12,76,114),(11,27,71),(17,146,80),(22,190,11),(24,153,135),(23,0,125),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,68,63),(18,65,121),(8,100,137),(16,43,117),(20,194,155),(13,46,47),(5,98,46),(6,47,137),(9,179,68),(10,92,163),(19,119,69),(21,146,108),(12,15,64),(11,50,93),(17,108,47),(22,16,39),(24,66,48),(23,0,126),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,45,83),(18,98,151),(8,70,115),(16,104,184),(20,193,153),(14,28,29),(4,5,40),(3,1,37),(9,26,104),(10,113,192),(19,91,54),(21,191,164),(12,95,142),(11,18,59),(17,111,51),(22,175,0),(24,127,98),(23,0,127),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,92,91),(18,53,111),(8,49,103),(16,161,44),(20,54,4),(15,26,29),(5,67,19),(6,45,139),(9,147,42),(10,100,173),(19,67,36),(21,124,83),(12,99,146),(11,195,47),(17,119,64),(22,108,134),(24,86,63),(23,0,128),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,31,26),(18,146,67),(8,143,12),(16,22,106),(20,0,169),(15,18,27),(5,114,123),(6,110,116),(9,37,119),(10,101,184),(19,22,195),(21,140,107),(12,46,121),(11,87,143),(17,161,107),(22,34,63),(24,27,7),(23,0,129),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,23,36),(18,153,72),(8,107,175),(16,3,94),(20,152,122),(15,97,7),(5,124,133),(6,134,141),(9,186,81),(10,40,129),(19,55,30),(21,175,144),(12,160,28),(11,141,25),(17,89,25),(22,50,86),(24,136,109),(23,0,130),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,53,1),(18,127,49),(8,114,183),(16,35,122),(20,67,22),(13,20,25),(5,43,54),(6,16,27),(9,150,52),(10,175,77),(19,125,76),(21,150,117),(12,33,116),(11,39,108),(17,183,140),(22,113,153),(24,69,51),(23,0,131),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,82,57),(18,112,31),(8,28,110),(16,166,60),(20,144,112),(15,13,23),(5,1,23),(6,98,111),(9,85,168),(10,156,57),(19,193,163),(21,94,47),(12,50,129),(11,82,145),(17,118,70),(22,192,33),(24,20,3),(23,0,132),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,28,22),(18,159,78),(8,85,166),(16,99,188),(20,61,18),(14,49,1),(4,38,44),(3,43,46),(9,191,86),(10,3,96),(19,100,63),(21,194,169),(12,122,192),(11,7,83),(17,187,141),(22,73,111),(24,129,104),(23,0,133),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_4 : List ℕ := [2084565, 2084595, 2092043, 2092125, 2092755, 2093723, 2094045, 2101493, 2102079, 2102205, 2103075, 2103465, 2111025, 2112369, 2112623, 2112915, 2112945, 2120475, 2120979]
private def rows_ok_4 : PLift (checkRows orbitTable list_4 [
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,6,54),(18,165,87),(8,21,104),(16,179,73),(20,62,19),(15,66,75),(5,134,8),(6,20,42),(9,109,194),(10,119,11),(19,158,101),(21,53,13),(12,175,47),(11,85,148),(17,144,86),(22,92,130),(24,116,93),(23,0,134),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,77,32),(18,117,38),(8,71,148),(16,155,50),(20,116,80),(15,71,81),(5,9,30),(6,14,30),(9,120,17),(10,187,83),(19,70,43),(21,126,87),(12,126,196),(11,188,72),(17,0,155),(22,5,44),(24,89,67),(23,0,135),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,33,65),(18,32,169),(8,138,36),(16,141,42),(20,53,10),(14,10,20),(4,46,16),(3,35,6),(9,8,110),(10,189,93),(19,151,95),(21,102,64),(12,54,154),(11,147,57),(17,143,91),(22,121,169),(24,73,55),(23,0,136),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,16,63),(18,37,0),(8,161,53),(16,13,115),(20,72,33),(15,61,77),(5,57,132),(6,85,12),(9,1,99),(10,190,94),(19,31,0),(21,141,115),(12,75,171),(11,78,168),(17,44,193),(22,131,176),(24,30,11),(23,0,137),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,5,71),(18,42,9),(8,121,19),(16,194,98),(20,11,179),(15,46,63),(5,62,141),(6,100,33),(9,156,62),(10,131,31),(19,60,38),(21,176,153),(12,180,86),(11,130,49),(17,167,123),(22,150,2),(24,138,113),(23,0,138),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,12,57),(18,46,13),(8,106,9),(16,95,192),(20,121,92),(14,24,31),(4,13,47),(3,34,9),(9,158,67),(10,97,0),(19,108,72),(21,195,173),(12,144,44),(11,191,103),(17,75,19),(22,173,32),(24,134,108),(23,0,139),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,60,65),(18,8,137),(8,86,187),(16,150,56),(20,173,141),(15,14,33),(5,95,41),(6,133,73),(9,95,192),(10,84,180),(19,75,48),(21,127,89),(12,147,53),(11,179,92),(17,84,28),(22,104,158),(24,90,74),(23,0,140),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,17,3),(18,95,90),(8,158,84),(16,131,49),(20,115,85),(14,34,45),(4,26,24),(3,23,20),(9,171,91),(10,85,194),(19,156,110),(21,105,71),(12,79,7),(11,136,79),(17,17,171),(22,21,84),(24,75,57),(23,0,141),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,31,26),(18,68,67),(8,60,189),(16,47,156),(20,51,13),(13,9,21),(5,61,60),(6,128,127),(9,21,125),(10,117,26),(19,159,117),(21,95,62),(12,143,77),(11,196,123),(17,181,148),(22,81,151),(24,157,147),(23,0,142),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,85,8),(18,104,105),(8,133,67),(16,189,102),(20,83,52),(15,89,17),(5,3,6),(6,75,77),(9,126,45),(10,22,137),(19,66,45),(21,177,158),(12,2,138),(11,122,73),(17,54,6),(22,47,114),(24,142,119),(23,0,143),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,48,32),(18,61,64),(8,58,192),(16,153,69),(20,75,38),(15,2,31),(5,36,44),(6,44,51),(9,27,132),(10,146,66),(19,2,180),(21,96,63),(12,94,30),(11,66,193),(17,82,37),(22,188,57),(24,22,9),(23,0,144),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,72,26),(18,113,119),(8,50,188),(16,175,82),(20,176,149),(15,55,82),(5,16,28),(6,108,114),(9,51,154),(10,107,14),(19,169,133),(21,57,26),(12,16,159),(11,70,4),(17,105,63),(22,85,155),(24,122,103),(23,0,145),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,79,36),(18,161,22),(8,184,154),(16,1,125),(20,182,163),(15,51,85),(5,85,4),(6,25,91),(9,137,64),(10,168,99),(19,39,11),(21,148,125),(12,118,83),(11,60,24),(17,7,166),(22,124,6),(24,35,19),(23,0,146),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,2,8),(18,132,10),(8,162,128),(16,15,146),(20,45,12),(13,32,4),(5,13,84),(6,76,146),(9,66,182),(10,64,176),(19,150,107),(21,155,130),(12,110,78),(11,16,175),(17,29,195),(22,7,91),(24,78,61),(23,0,147),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,77,32),(18,170,38),(8,132,105),(16,86,8),(20,42,8),(14,18,35),(4,27,0),(3,11,39),(9,100,30),(10,82,4),(19,127,87),(21,198,180),(12,186,158),(11,174,138),(17,35,196),(22,168,51),(24,137,117),(23,0,148),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,56,63),(18,5,44),(8,73,37),(16,173,85),(20,43,9),(15,98,39),(5,102,40),(6,82,10),(9,18,134),(10,195,121),(19,176,146),(21,61,32),(12,36,10),(11,58,26),(17,178,154),(22,181,67),(24,123,107),(23,0,149),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,27,40),(18,125,1),(8,119,87),(16,139,65),(20,102,78),(15,3,41),(5,129,58),(6,74,1),(9,39,149),(10,72,191),(19,84,62),(21,129,100),(12,188,162),(11,156,124),(17,49,8),(22,100,180),(24,92,81),(23,0,150),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,62,71),(18,48,128),(8,4,193),(16,191,134),(20,55,29),(15,92,40),(5,31,15),(6,142,131),(9,112,46),(10,73,1),(19,44,17),(21,152,128),(12,140,135),(11,55,48),(17,95,58),(22,28,119),(24,38,21),(23,0,151),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,94,1),(18,18,97),(8,94,90),(16,32,168),(20,172,147),(13,2,27),(5,93,79),(6,69,57),(9,153,93),(10,106,34),(19,170,144),(21,101,79),(12,185,182),(11,180,172),(17,157,117),(22,74,174),(24,161,151),(23,0,152),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rows_ok_0.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_1.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_2.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_3.down) (checkRows_sound orbitTable_ok rows_ok_4.down))))

end A249609CertH2

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 :=
  A249609CertH2.all_rows
