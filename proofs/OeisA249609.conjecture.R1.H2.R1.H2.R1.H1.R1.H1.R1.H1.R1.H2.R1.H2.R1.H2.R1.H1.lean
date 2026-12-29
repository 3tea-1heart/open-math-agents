import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
# Shared-orbit binary long-division parity certificate for `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1`

Verifies all 99 column-22 residue rows in `H1` via folded `2^22`-bit
block binary long division along shared `<2>`-orbits modulo divisors of `2143861251406875`.
-/

namespace A249609CertH1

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
private def orb3 : Orbit := (359286283125, 185673701984, [
  (6237000,219891443234,1), (6476400,51360426734,0), (7592461,319216721518,0), (9860461,246115183393,1), (11056500,344319593234,1), (12713400,85578167984,1),
  (12996900,283107856109,1), (18636361,307568864143,1), (19233900,317325597359,1), (20633461,168347589643,1), (20904361,234467326018,0), (22038361,18273415393,0),
  (22901461,95246051518,0), (23814000,250998480734,1), (24053400,82467464234,1), (25470900,351543338609,0), (25754400,189786743609,1), (30051000,285216221984,0),
  (30290400,116685205484,1), (30334500,123459626984,0), (31677361,156699732268,0), (33945361,83598194143,1), (34808461,160570830268,0), (35079361,226690566643,0),
  (35942461,303663202768,1), (41107500,84575830109,0), (41391000,282105518234,0), (43331400,220893781109,0), (45852361,148922972893,1), (46986361,292015345393,0),
  (47628000,316323259484,1), (47867400,147792242984,0), (47911500,154566664484,1), (48120361,75821434768,1), (48132961,45474791518,1), (48983461,152794070893,0),
  (58684500,115682867609,1), (58893361,357340124143,0), (59756461,75026477143,0), (60039961,110799570268,1), (60310861,176919306643,0), (60908400,252000818609,0),
  (61173961,253891942768,0), (65488500,185673701984,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 174625264853, [
  (25200,130176764603,0), (4536000,78193448603,1), (5595361,209631525181,0), (7945261,63808646056,1), (9646261,171127925431,1), (10131361,16767892681,0),
  (10514700,131732116478,1), (12399361,279622359556,0), (13608000,244616099228,1), (15025500,79748800478,1), (15050700,35300300228,0), (18434761,66919349806,0),
  (19561500,342603267353,0), (19586700,298154767103,0), (20695500,138852171728,0), (22970761,233342000431,1), (25231500,42420355478,0), (29767500,305274822353,1),
  (31185000,140407523603,0), (31192261,332884520431,1), (31210200,95959023353,0), (31759261,129133424806,1), (33945361,82092671431,0), (34027261,32701608556,0),
  (35721000,43975707353,1), (36213361,344947138306,1), (38481361,248515322056,0), (44818200,165949857728,0), (45001861,240738562681,0), (46784761,298666779181,1),
  (49052761,202234962931,0), (49354200,69518041478,1), (49537861,47874930181,0), (51805861,310729397056,0), (51905700,60185930228,0), (56441700,323040397103,1),
  (57841261,98026387306,1), (60027361,50985633931,0), (60952500,271057081103,1), (60977700,226608580853,1), (62377261,264449037931,0), (62395200,61741282103,0),
  (62862361,110089005181,0), (65488500,174625264853,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 301009372703, [
  (30240,175813915778,1), (151081,206051088706,1), (301140,117159868403,1), (1718640,311578852778,0), (1799161,212625042631,0), (1852081,313370368081,0),
  (1920481,174731733331,0), (2754900,69785331578,0), (2778181,279982147831,0), (3621481,282051012706,0), (4178700,312973238078,0), (4188481,78299917081,0),
  (4634161,271728413881,0), (4705081,52342822456,0), (4800600,97154586953,1), (5301961,71675599381,0), (6254640,215147036528,1), (6335161,19761410131,1),
  (6456481,341154383956,1), (6973081,315197289331,0), (7290900,332639798453,0), (8939700,161857224953,1), (9072000,108145740203,1), (9102240,342236566403,1),
  (9336600,722770703,0), (9733381,175877262331,0), (10640581,209161792456,1), (12908581,112729976206,1), (13267681,283092851581,0), (13608000,11713923953,0),
  (13872600,263577237578,1), (14378400,226875870953,1), (14893200,259844393078,1), (15025500,206132908328,0), (15123661,274839117631,0), (15176581,16298159956,0),
  (15194581,55453526206,0), (15535681,186661035331,0), (15802200,110777494328,1), (18029581,114556897456,0), (18174240,149372933903,0), (18521881,71668686706,0),
  (18914400,130444054703,0), (19213981,247833271456,0), (19561500,109701092078,0), (19659661,81975485131,0), (19780981,44082175831,0), (19862640,285137870903,1),
  (20071681,353083685956,0), (20338200,14345678078,1), (20725740,140040822653,1), (20894461,37457858131,1), (21481981,151401455206,0), (23057881,238091337331,1),
  (23162461,300312325006,0), (23965081,271375867456,1), (23965200,66980760578,1), (24097500,13269275828,1), (24362100,265132589453,0), (24874200,277200144953,0),
  (25231500,168804463328,0), (25325881,141659521081,0), (25666081,19408863706,1), (26233081,174944051206,1), (26516700,57648649328,0), (26950140,179373943403,0),
  (27986400,296866705328,0), (28293181,93339922831,0), (28448161,337053192631,1), (28501081,78512234956,0), (28519081,117667601206,1), (28860181,248875110331,0),
  (28898100,168700773203,0), (29410200,180768328703,0), (29767500,72372647078,0), (30149161,85086188881,1), (30270481,47192879581,1), (30716161,240621376381,1),
  (30787081,21235784956,1), (30827700,15901029953,0), (31052700,320503116203,0), (31128181,152443294081,0), (31185000,266791631453,1), (31383961,40568561881,1),
  (33055081,284090251831,0), (33651961,303423028756,1), (33946200,84336512453,0), (34114381,37450945456,1), (34218961,99671933131,0), (36022140,345796594028,0),
  (37058400,104003072828,0), (38937661,340163896381,1), (39104100,131372328203,0), (39349681,251985814081,1), (39609900,94670961578,0), (40124700,127639483703,1),
  (40257000,73927998953,0), (40558140,249364777778,0), (41617681,155553997831,0), (41843581,179881676206,1), (42440461,199214453131,1), (43011900,201990240953,0),
  (43405740,17168024528,0), (43594981,109406954581,1), (43640100,34940511953,1), (43885681,59122181581,1), (44111581,83449859956,1), (44603881,40561649206,0),
  (44793000,336782465828,0), (44823240,211587008903,0), (45094140,152932961528,0), (45563400,192658129703,0), (45569700,241427051828,1), (45741661,50868447631,0),
  (46153681,321976648456,1), (46976461,6350820631,1), (47941740,280022491403,1), (49139881,206984299831,1), (49196700,294062134328,1), (49244461,269205287506,0),
  (49630140,56501145278,1), (50105700,144995235578,1), (50493240,270690380153,0), (51047640,250920129653,0), (51523200,339414219953,0), (52333081,182992379956,0),
  (52674181,314199889081,0), (53732700,197630318078,1), (53865000,143918833328,0), (53963161,150410967631,1), (54601081,86560563706,0), (55029240,174258563903,0),
  (56059200,242982403703,1), (56284200,188298206828,1), (56352481,16085842081,0), (56446740,9391265153,0), (56869081,349415030581,0), (57210181,121336256581,1),
  (58032961,164996711881,1), (58401000,47487017078,0), (58620481,278940308956,0), (58665600,299350330703,0), (59171400,262648964078,0), (59565240,77826747653,1),
  (60196381,6343907956,1), (60300961,68564895631,1), (60595200,146550587453,0), (61253640,213591684653,1), (63201600,202918514453,1), (63707400,166217147828,0),
  (64732381,172766558581,1), (65072581,50515901206,1), (65356200,354720857453,0), (65488500,301009372703,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 188348591818, [
  (1208819,1211273834,1), (1625519,140990499959,1), (1693919,315254099084,1), (1742699,251379007034,0), (2268000,115247053693,0), (2778300,323353134568,0),
  (2778419,10133562209,0), (3628800,71386130818,1), (3912300,107159223943,1), (4139219,167846242334,1), (4479419,117452841584,1), (5046300,250251596443,1),
  (6158999,142780882784,0), (7729319,232958703209,1), (8146019,13451646209,1), (8263199,123840153284,1), (8546699,321369841409,0), (10032120,314103975418,1),
  (10376219,202063983584,0), (10978499,267209032784,0), (11449620,133683157918,1), (11491200,177253748443,0), (11726820,304391667043,1), (11774700,213026841568,1),
  (11859300,146141773318,1), (12265319,159857165084,0), (12300120,241002437293,1), (12564900,123399072568,0), (12848400,159172165693,1), (12860820,88197756418,1),
  (12908700,356119214068,1), (12993300,289234145818,1), (13082699,248268303284,0), (13144320,123970849543,0), (13698900,266491445068,1), (13966319,267176444459,1),
  (14167919,24403298459,0), (14383019,47669387459,1), (14451419,221932986584,0), (14783699,355587582659,0), (15309000,323664204943,0), (15819419,114342137834,1),
  (17498999,139670179034,1), (18785819,32318311334,0), (20688419,256150727834,1), (21716219,198953279834,1), (22056419,148559879084,0), (23356620,199007936668,1),
  (23681700,278351620318,0), (23766300,211466552068,0), (24207120,306327216043,0), (24490620,342100309168,0), (24755400,224496944443,1), (24900300,354558924568,1),
  (25051320,189295628293,1), (25306319,264065740709,1), (25439519,206315278709,0), (25507919,21292594709,1), (25949700,205250082193,1), (26034300,138365013943,0),
  (26123699,352476878909,0), (26185320,332388000793,1), (26875919,272988029084,0), (27499500,65475793693,1), (27953219,233171021084,1), (28555499,298316070284,1),
  (28860300,21614870818,1), (29994300,164707243318,1), (30125819,29207607584,1), (31128300,307799615818,1), (31826819,136526886959,0), (32028419,253040024084,0),
  (32243519,276306113084,1), (33112919,307205770334,1), (35673300,276791330818,0), (36114120,12365711668,1), (36362819,63425348834,1), (36662400,289821723193,1),
  (36722700,127482488443,1), (36779519,203204574959,1), (36807300,60597420193,0), (37180199,151836487034,1), (37512900,37854719443,1), (37796400,73627812568,0),
  (37856700,270574860943,0), (37941300,203689792693,1), (38265419,287257765334,1), (38548919,125501170334,1), (38597699,61626078284,0), (38930400,216720185068,1),
  (39009719,32530629209,0), (39226320,181518868918,1), (40124700,197473322818,1), (40360320,324611241418,1), (40540500,273892944943,1), (41312999,204994957784,1),
  (42808500,200791406818,1), (43016519,237422316209,1), (43300019,75665721209,0), (43417199,186054228284,0), (44452919,304095066584,0), (45246719,66748370459,1),
  (45530219,264278058584,0), (46153919,52128062834,1), (47549999,239212699034,1), (49438620,256555956043,0), (49537019,109883462459,1), (49605419,284147061584,1),
  (49763700,335899639693,1), (49820519,307413150584,1), (49848300,269014571443,1), (49999320,103751275168,0), (50837400,282044963818,0), (50897700,119705729068,0),
  (50973419,176556212834,1), (51265800,88593753943,1), (51706620,183454417918,1), (52031700,262798101568,0), (52267320,30649737043,1), (52369499,4354565909,1),
  (52447500,339217723693,0), (53165700,46604190943,0), (53401320,173742109543,1), (53939819,94532386334,1), (54356519,234311612459,1), (54715500,266116185568,1),
  (54757199,182943524534,0), (55842419,318364802834,0), (55849500,49922274943,1), (56076300,222255262693,1), (56125919,156608207834,1), (56359800,258028355818,0),
  (56458199,290262803909,1), (56586719,63637666709,0), (57210300,6061352068,1), (57210419,210773954084,0), (58606499,38572307159,1), (58889999,236101995284,0),
  (60460319,326279815709,0), (60593519,268529353709,1), (60877019,106772758709,1), (61345620,321880734793,1), (62362919,190825949084,0), (62823719,97855407959,1),
  (63172800,153918532693,0), (63878400,131175831943,1), (64174320,95974515793,0), (64222200,4609690318,1), (64306800,297010905193,1), (64747620,32585286043,1),
  (65012400,274268204443,1), (65126999,270319736534,0), (65410499,108563141534,0), (65488500,188348591818,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 494060347124, [
  (119,637543521787,0), (16200,588341333924,0), (22680,837793111499,0), (38880,932074098299,0), (68040,466561725974,0), (68159,623794211212,0),
  (106920,904575477149,1), (113400,95330340449,0), (136080,439063104824,1), (158879,252562825687,0), (174960,877076855999,0), (226919,238813515112,1),
  (243000,849578234849,0), (272160,384065862524,0), (294840,727798626899,0), (311040,822079613699,0), (317520,12834476999,1), (317639,926279043862,0),
  (333720,107115463799,0), (362880,700300005749,0), (385560,1044032770124,0), (385679,912529733287,1), (401760,79616842649,0), (430920,672801384599,0),
  (453600,1016534148974,0), (469800,52118221499,1), (476280,301569999074,1), (476399,541298347762,0), (498960,645302763449,1), (521640,989035527824,0),
  (537840,24619600349,0), (544439,527549037187,0), (567000,617804142299,0), (589680,961536906674,0), (605880,1055817893474,0), (612360,246572756774,0),
  (635040,590305521149,1), (635159,156317651662,1), (657720,934038285524,1), (680400,219074135624,1), (696600,313355122424,0), (703199,142568341087,1),
  (748440,191575514474,1), (771120,535308278849,0), (793800,879041043224,1), (793919,830033869837,0), (810000,973322030024,1), (816480,164076893324,0),
  (832680,258357880124,0), (839160,507809657699,1), (861840,851542422074,1), (861959,816284559262,0), (900720,230859258974,0), (929880,824043800924,1),
  (952679,445053173737,0), (968760,203360637824,1), (975240,452812415399,1), (991440,547093402199,0), (1020600,81581029874,1), (1020719,431303863162,0),
  (1043280,425313794249,0), (1088640,54082408724,0), (1111439,60072477637,0), (1127520,492096159899,0), (1179479,46323167062,0), (1195560,464597538749,1),
  (1224720,1057782080699,1), (1247400,342817930799,0), (1263600,437098917599,1), (1270080,686550695174,1), (1270199,733788695812,1), (1286280,780831681974,1),
  (1338120,659052074024,0), (1338239,720039385237,0), (1383480,287820688499,1), (1399680,382101675299,0), (1428959,348807999712,1), (1451520,260322067349,0),
  (1490400,698335818524,1), (1496999,335058689137,1), (1519560,232823446199,1), (1542240,576556210574,0), (1558440,670837197374,0), (1587600,205324825049,0),
  (1587719,1022524217887,0), (1626480,643338576224,0), (1649160,987071340599,0), (1655759,1008774907312,0), (1678320,521558968274,0), (1694520,615839955074,1),
  (1746360,494060347124,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 112206875162, [
  (9720,143216147687,0), (1360681,291177647524,0), (2721481,350903159524,1), (4602420,244002949187,1), (5103000,224192210162,1), (5112720,255201482687,0),
  (8043181,892432243774,0), (8164800,291383411162,0), (8893681,929760688774,1), (9015181,627133652524,1), (9705420,355988284187,1), (13267800,403368746162,1),
  (13883281,430181666524,0), (14808420,467973619187,1), (16431660,257227883987,1), (17179981,985486724524,1), (18030481,1022815169524,0), (19221181,1075074992524,0),
  (22963500,616140882662,1), (22973220,647150155187,0), (23109300,3421121162,1), (23238781,840794561524,0), (24324181,221186813149,1), (24834481,243583880149,0),
  (26875681,333172148149,1), (29189160,537191221487,0), (31857181,859769854399,0), (31978681,557142818149,1), (32488981,579539885149,1), (32668920,859922291687,0),
  (33339481,616868330149,0), (33444781,210877052149,1), (33558181,934426744399,1), (34530181,669128153149,1), (35730720,927113492687,1), (36377100,294582992162,0),
  (39395160,761161891487,1), (39511681,117867010024,1), (39633181,893098823149,1), (40969800,395369793662,1), (41212681,192523900024,0), (41334300,1019288088662,0),
  (42184681,1005084158149,0), (45936720,73225313312,0), (47166181,453823015024,1), (47797981,173593045774,1), (48648481,210921490774,1), (48753781,882789062149,1),
  (48867181,528479905024,1), (50529420,174012114812,0), (51030000,154201375787,0), (51039720,185210648312,1), (54091800,221392576787,1), (55112400,243789643787,0),
  (55452481,509549050774,0), (57255660,75251714612,0), (58830300,787318466162,1), (58854481,658862830774,0), (59340600,798516999662,1), (59810281,290199997774,0),
  (61338060,164839982612,0), (62596681,823107988774,1), (63787500,434164713287,0), (63797220,465173985812,0), (64176181,122533065649,1), (64443600,910502334662,1),
  (65148181,935093323774,1), (68900220,577159320812,0), (69036300,1011289136162,1), (70016281,738141337774,1), (71717281,812798227774,0), (72802681,193190479399,1),
  (74163481,252915991399,1), (75116160,467200387112,1), (75119281,962112007774,0), (75354181,305175814399,1), (78075900,747723651287,1), (78595920,789931457312,1),
  (79198560,556788655112,0), (79485181,794445075649,0), (80335681,831773520649,1), (80457181,529146484399,1), (82158300,837311919287,1), (82304100,224592157787,0),
  (83008681,641131819399,0), (83178900,859708986287,0), (84301560,668773990112,0), (87026281,406851388399,1), (87261300,949297254287,0), (88111681,865102489399,0),
  (88621981,887499556399,0), (90663181,977087824399,1), (91854000,1050084055787,1), (91863720,3234478937,0), (95061600,504555495287,0), (96276481,145596712024,0),
  (97059060,948737327612,0), (98317681,235184980024,1), (101039400,173798809412,1), (102162060,1060722662612,1), (102335281,904549024,0), (103182660,5260880237,0),
  (103299181,761782686274,1), (103420681,459155650024,0), (105121800,263387077412,0), (106142400,285784144412,0), (107265060,94849148237,0), (108288781,262203664024,1),
  (109714500,364173878912,0), (109860300,829312966787,0), (111075181,795111655024,0), (112368060,206834483237,0), (112435981,854837167024,0), (113626681,907096990024,0),
  (114963300,941298301787,0), (115943281,598159669024,1), (118608181,355835846899,1), (118729681,53208810649,1), (119419920,607955287937,1), (120090481,112934322649,0),
  (123128100,42615988412,1), (123597781,934115674024,1), (124002900,677732816912,0), (126384181,389164815649,1), (127575000,756122551412,0), (127720800,143402789912,1),
  (127744981,448890327649,0), (127963681,766448741899,1), (128231100,154601323412,1), (129105900,789718151912,0), (131252281,192212829649,1), (132678000,868107886412,0),
  (132823800,255388124912,1), (133917181,1027747856899,0), (137781000,980093221412,1), (138906781,528168834649,0), (143272681,360501902524,1), (145581300,535351462412,0),
  (145945800,81410908037,0), (146561281,864124839649,0), (149109660,1013128895237,1), (149226181,621801017524,1), (149347681,319173981274,0), (150548220,213206982062,1),
  (150813781,1050767064649,0), (150927181,696457907524,1), (151899181,431159316274,0), (152069400,215793310037,1), (153192060,24858313862,0), (154215781,122221995274,0),
  (155787300,759322132412,0), (156297600,770520665912,0), (158295060,136843648862,0), (158468281,308864220274,1), (160063981,789512388274,1), (160243920,425979118562,0),
  (161867160,215233383362,1), (164535181,215854178149,0), (164656681,991085991274,1), (165166981,1013483058274,0), (165346920,537964453562,0), (166122781,644820225274,0),
  (167208181,25212476899,0), (168399000,574146382037,1), (168568981,84937988899,0), (169055100,1050484003412,1), (169929900,607741982537,1), (170449920,649949788562,1),
  (173502000,686131717037,1), (173511720,717140989562,1), (173647800,73411955537,0), (173777281,980776230274,1), (173890681,626467073149,1), (174012300,697330250537,1),
  (174158100,84610489037,0), (174741181,663795518149,1), (174862681,361168481899,1), (176155560,528792321362,0), (176223481,420893993899,0), (178605000,798117052037,1),
  (180475981,607536218899,1), (182517181,697124486899,1), (183207420,929913126062,1), (184096681,1074408413149,0), (184830660,719167390862,1), (186769800,977293588037,0),
  (188913060,808755658862,0), (189086281,574829390899,1), (189933660,831152725862,1), (190050181,257848678774,1), (190681981,1055477558899,1), (191508300,465360628037,0),
  (192018600,476559161537,1), (195036660,943138060862,1), (196465500,112206875162,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 2378045072026, [
  (328860,819458065126,0), (4852559,659601530438,1), (9955559,1947432882938,0), (17648820,1729007103601,0), (21870119,1936275825488,0), (26380620,1824816779101,1),
  (26973119,3224107177988,1), (31683960,2633309421751,0), (34417019,1869129063113,0), (42468300,2256105485026,0), (45813600,1788877781776,0), (53910360,1995304082626,1),
  (59795939,1160075250338,1), (68640059,589610696063,0), (70001939,502161407213,0), (71442000,2867980912651,1), (81534600,417057428026,0), (83559719,1336843212863,0),
  (85657619,1866284991113,1), (86807819,2156558089613,0), (89302500,2182070735776,1), (90760619,3154116343613,0), (97013700,1762747870276,0), (97524119,1627427381738,1),
  (102627119,2915258734238,1), (107163000,1496160558901,0), (107491860,3171150100126,1), (113377439,1747998259088,1), (113683500,475849728901,0), (113910300,2746041325651,0),
  (117118559,3123278900438,1), (120986460,2437335085501,1), (128686439,2377915768463,1), (131544000,3023516100151,1), (131770800,2060131148776,0), (135116100,1592903445526,0),
  (137141219,1924766221613,0), (138846960,1751424908626,1), (139239119,2454207999863,0), (142672320,161212413601,0), (143212860,1799329746376,0), (144342119,508462804238,0),
  (145492319,798735902738,0), (149445119,1796294156738,1), (149631300,1374220971901,0), (150595200,2938593887776,0), (151404120,257022089101,1), (152976600,906993268651,1),
  (155698319,140822059613,0), (156208619,269605194863,0), (177164939,1678007424713,0), (178072139,1906955220713,1), (178605000,1986096399526,0), (178933860,427509392626,0),
  (187125120,2118778283476,1), (187370939,1020093581588,0), (188697600,2768749463026,0), (190722719,2512689230363,1), (192428460,2927270926126,1), (192820619,3042131008613,1),
  (195825719,566944034738,1), (196465500,1300186222651,0), (197923619,1096385812988,0), (199073819,1386658911488,1), (200928719,1854775387238,0), (203026619,2384217165488,0),
  (209279819,728745068363,0), (210288960,2241360749251,0), (214326000,614276045776,1), (214382819,2016576420863,1), (220846500,2827541763901,1), (221073300,1864156812526,0),
  (222037200,194953180276,1), (231653639,2494878229463,1), (236756639,549133033838,1), (239897700,2742619551526,1), (240952439,1608016590338,1), (242279100,711018932401,1),
  (250375860,917445233251,1), (254510219,2442698395988,0), (256608119,2972140174238,1), (257758319,28836724613,0), (267964319,2604499429613,0), (271706519,315332539988,1),
  (274428000,769811233276,0), (276427620,1922803947226,0), (278000100,2572775126776,1), (281730960,2731296589876,0), (285768000,1104211886401,1), (289883459,1453453127438,0),
  (292515300,2354092653151,0), (294288120,1236893770351,0), (294533939,2195939599088,0), (295441139,2424887395088,0), (299591460,2045386413001,1), (300544139,479142199463,1),
  (303416820,455173917976,0), (303957360,2093291250751,0), (310375800,1668182476276,1), (311339700,3232555392151,0), (313194719,1084876209113,1), (318297719,2372707561613,1),
  (321277320,3002840289226,1), (326648819,1246677242738,1), (330391019,2191086901238,1), (331581600,515044596151,1), (335312460,673566059251,1), (335494019,245341705613,1),
  (343919639,1724979051338,0), (345870000,1259747073901,1), (347060700,1860735038401,1), (347869620,2412739787851,1), (354125639,1067065208213,1), (356998320,1631019935476,1),
  (357538860,35560720126,0), (359228639,2354896560713,0), (359511059,2857313729813,1), (363730500,573836897026,1), (363957300,2844028493776,1), (376982219,1014885374738,0),
  (381591000,3121503268276,1), (381817800,2158118316901,0), (382085219,2302716727238,0), (382781700,488914684651,0), (383590620,1040919434101,1), (383972519,2779009909988,0),
  (392719320,259199581726,1), (393259860,1897316914501,0), (393498119,1949385219863,0), (394178519,2121096066863,0), (397046459,2629299144938,1), (406754460,1163501899876,0),
  (407252459,1971385301813,1), (407707139,1654988216963,0), (410579820,2806865952976,1), (410791500,2769993744526,1), (411120360,1211406737626,1), (412355459,25640106188,0),
  (413092559,211660190438,1), (418195559,1499491542938,1), (418502700,2350670879026,0), (436363200,1664760702151,0), (437172120,2216765451601,0), (442657019,1421187723113,1),
  (446300820,1435045599226,1), (447079619,2537308228613,0), (447760019,2709019075613,0), (452182619,591563032988,1), (455730959,1271476958063,1), (457285619,1879394385488,0),
  (457966019,2051105232488,1), (465936959,613563114938,0), (466391639,297166030088,1), (471039959,1901394467438,0), (471494639,1584997382588,1), (471777059,2087414551688,1),
  (472084200,292940348401,1), (472893120,844945097851,1), (478196460,1653437740501,0), (478241939,54220067213,0), (481983059,1429500708563,0), (482021820,63225245476,1),
  (489248219,244986196613,1), (489944700,2840606719651,0), (496056960,967527563626,0), (499882320,2610891616726,1), (500094000,2574019408276,1), (501341519,63365536238,0),
  (506444519,1351196888738,1), (507805200,2154696542776,1), (511547519,2639028241238,1), (516650519,693283045613,1), (517742820,1924981439851,0), (517954500,1888109231401,0),
  (519518459,1201486123688,1), (524475000,867798401401,0), (524621459,2489317476188,1), (524701800,3137989998151,1), (525665700,1468786365901,0), (526474620,2020791115351,0),
  (529724459,543572280563,0), (530461559,729592364813,0), (531823439,642143075963,0), (536926439,1929974428463,0), (540667559,71678521688,0), (542335500,181888224526,0),
  (544335120,1334880938476,0), (554004360,2191278418876,0), (557685119,1348352816738,0), (560196000,2729554595776,0), (564448619,3055240402988,0), (569551619,1109495207363,1),
  (571536000,3063955248901,0), (574654619,2397326559863,0), (578202959,3077240484938,1), (578283300,1080259467526,0), (581628600,613031764276,1), (589396500,2378045072026,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 1623828298562, [
  (5556600,1386481602437,0), (8361360,1112698196387,1), (8690101,2842500124249,1), (9087001,344916083374,1), (12421080,2721056463287,0), (14190001,106947246499,0),
  (15788941,3071945632849,1), (17860500,2015776971062,0), (26221860,1504646868887,0), (30281580,3113005135787,0), (31393861,443101744024,0), (33762960,951563742137,0),
  (38412241,2987023420474,1), (42664860,1660182056387,0), (45046260,634583030012,1), (45363780,2006838882287,1), (48142080,271377260162,1), (49809060,1816961525387,1),
  (52065601,2436553284874,0), (54061441,2903967630349,1), (57565501,2934576955249,0), (60525360,2052130728887,1), (62906760,1026531702512,0), (63224280,2398787554787,0),
  (69483960,1735461087137,0), (69666361,275123741524,1), (71442000,3191622988562,0), (74319541,280888912474,0), (81084780,2790736227287,0), (83080501,1744732770874,0),
  (83863080,1055274605162,0), (93014341,764114520724,0), (98627760,1810429047512,0), (103390560,2992807542887,1), (108963241,3084566202349,1), (114066241,2846597365474,1),
  (115524360,230813683262,1), (125023500,1133892457937,0), (128054941,1070207769724,1), (130580100,896545761812,0), (131286841,596136518224,0), (131559001,1100817094624,1),
  (133157941,832238932849,0), (137444580,2231120622662,0), (148313041,1680705599974,0), (149556661,2908956606649,1), (150678241,985285557349,1), (152209260,2986275065012,0),
  (156972060,935077012262,0), (164331601,434815421749,1), (169434601,196846584874,0), (170069760,144647189387,1), (170387280,1516903041662,0), (176533441,426292093474,0),
  (182956741,1250806341724,1), (186966360,1798608373262,0), (187829161,2740978604149,0), (191688541,1274758760599,0), (194053741,579338717974,0), (194507460,1245525246512,1),
  (202022100,2464340451812,0), (203409360,1954143560762,0), (205280341,1995953205724,0), (212367960,1637473919012,1), (221269860,2346092233262,0), (225307861,1101015587149,0),
  (226332241,844859502349,1), (226747080,957287437037,0), (229961041,1106780758099,1), (230410861,863046750274,1), (231204661,2335031764774,0), (232186500,252007944812,1),
  (236307661,2097062927899,0), (237429241,173391878599,1), (237743100,14661248687,0), (238325101,1834632109249,0), (239130360,2738040905762,1), (241511760,1712441879387,1),
  (241829280,3084697731662,1), (243552841,1827975203224,1), (245423941,2064077617849,0), (248088960,2421371264012,0), (260579041,2912544284974,0), (261822661,907218743524,0),
  (269707741,438912662974,1), (273464100,798558593687,0), (281700601,1428685269874,1), (282097501,2164677777124,0), (286803601,1190716432999,0), (291324600,1190507266187,1),
  (294129360,916723860137,1), (295410780,1026967201037,0), (299301361,2500832274649,0), (299856060,837089844137,1), (303628500,1819802634812,1), (303954541,2506597445599,1),
  (306319741,1811177402974,1), (311989860,1308672532637,1), (312953760,46660021262,1), (325473001,1758730937749,1), (327071941,1490152775974,1), (329850360,1700621205137,0),
  (330814260,438608693762,1), (332174941,1252183939099,0), (342676861,2094885435274,1), (343701241,1838729350474,1), (347330041,2100650606224,0), (347779861,1856916598399,1),
  (348573661,95325064774,1), (349695241,1405230563599,1), (353437560,2012935861637,1), (356091001,330917916499,0), (357210000,2995648652312,0), (366535260,1222506038762,1),
  (366852780,2594761891037,1), (369631080,859300268912,0), (373112460,1931435423387,1), (375550441,846237099724,0), (381973741,1670751347974,0), (382014360,2640053737637,1),
  (384713280,2986710563537,0), (386052361,1688938595899,1), (387076741,1432782511099,1), (387491580,1251248941412,1), (389158560,2796833206637,1), (390972960,2323384095887,0),
  (393070741,999283724224,0), (398487600,308622753062,0), (399069601,2422555117999,0), (399874860,3032002410137,0), (401292360,34839347012,0), (402256260,2006403383762,0),
  (404297341,2415898211974,1), (408833460,2715332768387,0), (409400341,2177929375099,1), (410791500,937918121687,1), (417735360,190374534512,0), (419152860,426788019512,1),
  (421323541,266890745599,0), (422567161,1495141752274,0), (423688741,2805047251099,0), (428652000,1329866794187,1), (430452241,1026835671724,0), (434208600,1092520098062,0),
  (437013360,818736692012,0), (437342101,2254577115499,0), (442740060,739102676012,1), (444440941,2484022624099,0), (446512500,1721815466687,1), (447672841,2009951372599,0),
  (449543941,2246053787224,1), (455837760,3182249401262,0), (456155280,1320928705412,1), (460600560,1131051348512,1), (460839661,1327163749774,1), (462414960,657602237762,0),
  (464699041,3094520454349,1), (465942661,1089194912899,1), (476794080,3210992303912,0), (485820601,1610661439249,0), (486217501,2346653946499,1), (487816441,2078075784724,1),
  (489177360,1758169224512,0), (490594860,1994582709512,1), (491876280,2104826050412,1), (498135960,1441499582762,1), (498318361,2920777280899,1), (499342741,2664621196099,1),
  (504215161,921216910399,1), (509419260,1124518870637,0), (515996460,1833448255262,1), (516835501,918840925249,1), (517954500,56033608562,0), (521666341,176191511974,0),
  (523511100,3052263460562,1), (526315860,2778480054512,0), (527279760,1516467543137,0), (530375580,1153261773287,1), (541371600,210635584937,0), (541693861,2514830441524,1),
  (542718241,2258674356724,1), (542758860,2934015242012,1), (545457780,47095519787,1), (546796861,2276861604649,1), (547821241,2020705519849,1), (551450041,2282626775599,0),
  (553815241,1587206732974,1), (554711101,14870415499,0), (559938841,8213509474,0), (560211001,512894085874,0), (561809941,244315924099,1), (577092600,994532929937,1),
  (578208661,2321033597899,0), (582068041,854813754349,0), (583957080,2329107790787,0), (584433241,159393711724,0), (585624060,641115507887,1), (589396500,1623828298562,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 12092077915403, [
  (4887000,12859458904778,1), (5103119,3164303213314,0), (5726819,2319125004439,1), (6139739,6118915799239,0), (7654500,5358959648528,1), (8505000,3053928169778,1),
  (9355500,748896691028,0), (9503939,6230797444114,1), (10206119,10261373818939,1), (10597619,389407339564,1), (10829819,9416195610064,1), (11242739,13215986404864,0),
  (12235979,1905836904214,0), (13041000,4772591991653,0), (13392000,3821309159153,0), (13918079,8967860247589,0), (14606939,13327868049739,0), (15309119,3346279382689,1),
  (16159500,10332974944778,0), (19021079,2052765811339,1), (19731719,11365362579814,1), (21546000,9746607287903,1), (22396500,7441575809153,0), (22441979,2087813073589,1),
  (22747500,6490292976653,1), (24664500,1294825199153,1), (25515000,13001958762278,0), (26365500,10696927283528,1), (27839819,378045864439,0), (28252739,4177836659239,1),
  (30051000,708457542278,0), (30901500,12415591105403,0), (31252500,11464308272903,0), (32275919,3708113480314,1), (33355739,11274907264864,0), (34020000,3963809016653,0),
  (34471800,12080780629403,1), (36719939,11386788909739,1), (36741719,2327212834189,0), (37813619,5545398805189,1), (39930419,7347636867814,1), (41134079,111686671339,0),
  (41844719,9424283439814,0), (42711239,12609399173614,0), (42976800,3042630883778,0), (44554979,146733933589,0), (47911500,8351456656028,1), (49952819,12449131766314,0),
  (51481800,8016646180028,0), (52332300,5711614701278,0), (52420500,10143296080403,1), (53729939,2348639164114,0), (54432119,6379215538939,0), (54823619,10519414101439,0),
  (55055819,5534037330064,0), (56416500,13325471952278,0), (57267000,11020440473528,1), (58832939,9445709769739,0), (58854719,386133694189,0), (59535119,13476286144564,0),
  (59926619,3604319665189,1), (60837300,10685629997528,1), (61564979,5120749229839,0), (63247079,12182772573214,1), (63957719,7483204299814,0), (65772000,1982290727903,0),
  (66667979,12217819835464,1), (67263300,7282001644403,0), (68350079,5267678136964,1), (70281000,3774130152278,1), (73426500,9261337502903,0), (75768300,12256016940653,0),
  (76023479,13552311744214,0), (76545119,4438136398939,0), (76996800,8926527026903,0), (77168819,3592958190064,1), (78786000,8748145448528,0), (82039619,1663240525189,0),
  (82782000,11930321320403,1), (83677979,3179670089839,0), (85198439,1742051932864,0), (85360079,10241693433214,1), (86352300,11595510844403,1), (87147900,97826396153,0),
  (87291000,13722160744778,0), (87998400,11804959959278,1), (88141500,11417129266028,0), (90301439,8839122538489,1), (90463079,3326598996964,1), (93033479,4514161998589,0),
  (93511919,4799970496564,1), (95707800,252329620028,0), (95796000,4684010999153,1), (98614919,11897041102189,1), (100642500,5561155392278,0), (102984300,8555834830028,1),
  (103761119,9594127864564,1), (104152619,13734326427064,0), (104212800,5226344916278,0), (104384819,8748949655689,1), (105008400,7740825509903,0), (105151500,7352994816653,0),
  (105858900,5435794031153,0), (107311439,13813137834739,1), (108221400,13045093854278,0), (109050239,6786161753614,0), (109147500,10535170688528,1), (109255619,6819231990814,0),
  (110638800,1822716563153,0), (112414439,6898043398489,1), (112717800,10200360212528,1), (113286719,10698116625439,0), (114363900,10409809327403,0), (116828579,9635106201964,0),
  (117576900,1701912629903,1), (119143800,6796731859403,0), (119994300,4491700380653,0), (120249479,9670153464214,0), (120727919,9955961962189,0), (121222800,1162210466903,0),
  (121311000,5593891846028,1), (121394819,13722964951939,1), (121931579,2720011765714,1), (122018400,3676691060528,0), (122161500,3288860367278,1), (125830919,3040867525939,1),
  (126265619,11793247287064,0), (128499300,9465715676903,0), (130666500,8262875663528,1), (131163239,4845082613614,0), (131368619,4878152850814,0), (135399719,8757037485439,0),
  (135437400,9344911743653,1), (135621119,13127739195814,0), (136080000,7603332404153,1), (136266239,11942153219239,1), (137004300,427565931278,1), (139028400,13624721653028,0),
  (139652219,2994458788564,0), (140332619,2072446197064,1), (142840919,8014882822189,1), (143091900,2611793476778,0), (143507819,11781885811939,1), (143942400,306761998028,0),
  (144044579,778932625714,0), (146359800,3096549748778,0), (147465479,813979887964,1), (147943919,1099788385939,1), (148610819,4866791375689,0), (151389000,8149260912278,1),
  (151596900,7585808773028,1), (152447400,5280777294278,0), (153090000,3539197954778,1), (153276239,2904003473614,0), (153713819,11963861981314,1), (153940500,1234166476028,1),
  (154864800,8070565045028,1), (156888900,7255555724903,0), (157032000,6867725031653,0), (157126500,6611610422903,1), (157342619,7046461493314,0), (157739400,4950524246153,0),
  (157977000,4306578944153,1), (159894000,13123276208528,1), (160744500,10818244729778,1), (160952400,10254792590528,0), (161743439,10112955724114,1), (161765219,1053379648564,1),
  (162445500,6208181772278,0), (162445619,131367057064,0), (162837119,4271565619564,1), (163369800,13044580341278,0), (163482239,3085979642989,1), (164475479,5787995184214,0),
  (164953919,6073803682189,0), (166244400,9924539542403,0), (169249500,1780094984153,1), (170723819,2925712235689,0), (171260579,5934924091339,0), (174749400,886389796778,1),
  (174987000,242444494778,1), (175159919,6255779851564,1), (175826819,10022782841314,0), (175837500,11949578057903,1), (177962400,6190658141153,1), (178812900,3885626662403,1),
  (179455500,2144047322903,0), (183492000,5216459791028,1), (183856439,8171876584114,1), (184342500,2911428312278,1), (184950119,2330486479564,0), (185595239,1144900502989,1),
  (187317900,8859641958653,1), (188811000,4813031140403,1), (191997000,10190475087278,1), (192169919,11229795147814,0), (192847500,7885443608528,1), (196465500,12092077915403,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 13261253958349, [
  (628679,6833279591837,0), (3763260,11764774373749,0), (3976560,4136025245749,1), (4368060,6274485945124,1), (5205179,729856641212,0), (6550679,9048446295587,0),
  (6948540,11807729736199,0), (7662179,3735833364962,0), (8517240,5011256802949,1), (8866260,4849679937499,0), (9471060,13371556550749,0), (9930179,2199145712462,1),
  (10803179,13173239468087,1), (11653679,5590899077462,1), (12976679,9365219627462,1), (13620240,12108327408574,1), (14182679,6323938884962,0), (14331179,13896650906837,1),
  (15087179,4042978328087,0), (15181679,6314310516212,0), (16677360,937288579624,0), (17010000,4223104212724,1), (19002179,10064560144337,0), (22113000,11320174818349,0),
  (22472100,1492113700474,0), (23254679,177188274962,0), (23916179,2064348549962,0), (25261679,10382938204337,0), (25876260,9823695233749,0), (26373179,5070325273712,0),
  (26481060,4333406805124,0), (27223679,11500149924962,1), (28641179,3533637621212,1), (29061540,9866650596199,0), (30630240,3070177662949,1), (31584060,11430477410749,1),
  (31687679,10699711536212,1), (32678100,1674089869849,0), (32893679,7658430793712,0), (33892679,7648802424962,0), (34648679,11807294888087,0), (35733240,10167248268574,0),
  (35836560,5667898713874,1), (36082260,10005671403124,1), (37713179,11399052053087,1), (37826460,302393944249,0), (38374679,13286212328087,1), (40548060,10626508620124,1),
  (43099679,743336357462,1), (43893360,6093280045249,1), (45088740,11501740177324,0), (45934679,12834641833712,1), (46146179,7909410272462,1), (48351179,4858501161212,0),
  (48478500,3616516981474,1), (49107179,9016993624337,0), (51174540,7925571456199,1), (53092260,967521657499,1), (53581500,10713587587099,1), (54210179,5559446406212,1),
  (54791100,13745175771724,1), (54836460,5276409240499,0), (56277540,1010477019949,1), (57085679,608539194962,0), (57558060,1588358874499,1), (57936179,7038363846212,1),
  (59939460,12373479846124,0), (60903360,11067295341499,1), (61810679,2077828266212,0), (62661060,8685429480124,1), (63052560,10823890179499,1), (64384679,11899406282462,0),
  (65496179,6586793351837,1), (66913679,12632446089962,1), (67818179,10351485533087,0), (67912679,12622817721212,1), (71733179,2360902307462,1), (71801100,4707026026099,1),
  (75694500,8772508447099,1), (76647179,8372855754962,0), (76836179,12915520131212,1), (76904100,11804096631724,0), (76949460,3335330100499,1), (77497679,790515364337,0),
  (77992679,2679280367462,0), (78390540,13081562921824,1), (82052460,10432400706124,0), (83016360,9126216201499,0), (84207179,7921285260587,1), (84418679,2996053699337,1),
  (85165560,8882811039499,1), (85624679,13966937998712,0), (86259600,13138588540474,0), (86623679,13957309629962,0), (87474179,6374969239337,0), (88119360,2211121765249,0),
  (89663760,7458005031874,1), (93222360,9308192370874,1), (93914100,2765946886099,0), (95400540,4043413176199,1), (95830679,7051843562462,1), (96208679,2125007273087,0),
  (97318260,11097528419374,0), (100503540,11140483781824,0), (100933679,3594296344337,0), (101784060,11718365636374,1), (102910500,13928499912724,1), (103129679,4330545608087,1),
  (103269600,4100438794849,1), (103980179,10760370259337,1), (106887060,4803271200124,0), (107278560,6941731899499,1), (109155179,5029886124962,1), (110232360,270042625249,0),
  (110667179,13346871051212,1), (111427740,5678502757324,0), (111990060,11900341805749,1), (115335360,7367113230874,0), (115392179,803995080587,0), (117115679,4195748445587,0),
  (117376679,6465475905587,0), (118794179,12511128643712,1), (120549179,2647827696212,0), (120643679,4919159884337,1), (126869040,3436825944949,1), (128716679,12794202684962,1),
  (129567179,5211862294337,0), (130228679,7099022569337,1), (130485600,9256430260474,1), (131381460,13647313031749,0), (131972040,10533896550574,0), (133540740,3737423617324,1),
  (134103179,2138486989337,1), (134494560,12097723365124,1), (136299179,2874736253087,0), (137149679,9304560904337,1), (137505179,13845620552462,1), (137788679,6647452074962,0),
  (138355679,6263280161837,1), (138643740,10834494222949,1), (139354679,6253651793087,1), (140110679,10412144256212,0), (140205179,12683476444337,1), (141700860,13675620435874,1),
  (142033500,2949271027099,0), (143175179,10003901421212,1), (146803860,6760525999624,1), (147136500,10046341632724,1), (148278179,6546354203087,1), (148982040,1495746804949,0),
  (150285179,2739939090587,0), (150899760,8549862048124,1), (151113060,921112920124,1), (151396679,11439491201837,1), (151504560,3059573619499,0), (153494460,11706233891749,1),
  (154085040,8592817410574,1), (155653740,1796344477324,0), (155860679,10639052813087,1), (156002760,1634767611874,0), (156216060,8018183525749,0), (156607560,10156644225124,0),
  (156711179,3056712422462,1), (157701600,400256684224,1), (157746960,5943655194874,1), (158821679,11746636164962,1), (158916179,5803311212,1), (163398179,5643213214337,1),
  (163813860,11734541295874,1), (165859740,1978320646699,0), (167272679,682677634337,0), (168996179,4074430999337,0), (169249500,8105262492724,0), (169846679,10504255650587,0),
  (170107679,12773983110587,0), (170958179,5191642719962,1), (171525179,4807470806837,1), (172375679,11237295458087,1), (173226060,12992198821999,1), (173374679,11227667089337,0),
  (174711600,5374271980474,0), (178115760,13705853513749,0), (178383179,5498787683087,1), (178720560,8215565085124,1), (179859960,4002576054874,1), (182298179,11520369499337,1),
  (183218760,6790759077499,0), (185926860,9793462155874,0), (187972740,37241506699,0), (188557679,11838747559337,1), (189030179,9183243458087,0), (189669179,6526134628712,1),
  (190236179,6141962715587,0), (190519679,12955959279962,1), (191029860,2878367719624,1), (191362500,6164183352724,1), (191991179,10290826809962,0), (196465500,13261253958349,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 22797461181611, [
  (1768921,18436074296872,0), (3061800,13516676543486,1), (4830721,25096402095997,0), (5817301,3421827148972,1), (7348201,19362939586222,0), (26025300,6965534445986,1),
  (36979621,6753204222997,1), (39497101,1019741713222,1), (40449780,11444574561536,1), (43511580,2163789923411,1), (52050600,16355504785736,0), (70421400,11114591107736,0),
  (92092021,529619230372,1), (110871180,24983601563036,0), (136896480,9151674827411,1), (148497300,14062605051611,1), (159451621,20947345434247,1), (162921780,18541645167161,0),
  (163500001,5933098286347,0), (164044321,18326888595247,0), (165030901,21874210723597,1), (166868100,8821691373611,0), (192893400,18211661713361,0), (197179801,3531012850597,0),
  (197724121,15924803159497,1), (200241601,10191340649722,1), (201772501,910556011597,0), (204256080,6749589391661,1), (233343180,6858775093286,1), (233921401,7789255213972,0),
  (235452301,23730367651222,1), (256306680,307632995786,1), (283216500,9258434180111,1), (284985421,16579917369247,1), (286516321,7299132731122,1), (312303600,9367619881736,1),
  (320196121,4897047295372,0), (323257921,11557375094497,0), (323666280,23127444635411,0), (324244501,15104697222847,1), (326728080,13846659997286,1), (327612600,13407490841861,1),
  (352753380,23236630337036,0), (353637900,22797461181611,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 6068778991391, [
  (20949721,10154968523932,1), (24011521,16815296323057,1), (25542421,7534511684932,0), (28848960,15026859222491,1), (31910760,5746074584366,1), (57691321,14413210887307,0),
  (57936060,15136044924116,1), (71027161,15398308550857,0), (72558061,6117523912732,1), (96446700,3775879257266,1), (106237861,3715438476982,1), (109299661,10375766276107,0),
  (125295660,12733959488366,0), (140842800,7924935919016,1), (144510361,23914793277607,0), (148014421,21728652896182,1), (148259160,6182817390866,0), (151320960,22123929828116,0),
  (163806300,1373793821516,0), (166868100,17314906258766,0), (177346260,6292003092491,1), (180163321,3385455023182,0), (183225121,10045782822307,0), (184756021,764998184182,1),
  (189831600,10763764161266,1), (216904921,7643697386557,0), (218435821,23584809823807,0), (218680560,19721844392366,1), (219966721,14304025185682,1), (221742360,10441059754241,0),
  (231771661,24569907487357,1), (234227700,14912820823016,0), (265451461,22167822051607,0), (268513261,3606252775357,0), (286278300,8470864427141,1), (301587300,12510735387266,0),
  (302193061,1204167339607,0), (303723961,17145279776857,1), (304649100,3229950749141,1), (315127260,17428944658241,0), (330674400,12619921088891,0), (335872861,24023978979232,1),
  (338090760,10877802560741,0), (353637900,6068778991391,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 23167236757781, [
  (3664440,10538437224431,1), (9287460,5945012088131,1), (12349260,21886124525381,0), (14623621,13709407942462,1), (15240841,23259170689987,1), (16771741,13978386051862,0),
  (18370800,17926323079781,1), (33985980,3382787623331,1), (37786500,21728758466531,1), (40848300,12447973828406,1), (44396100,2094396344156,1), (48060540,14687493886181,1),
  (48920641,20857085254237,0), (50451541,11576300616112,0), (53513341,18236628415237,1), (56745360,813284111756,0), (56949480,22053542601206,0), (66873600,21837944168156,0),
  (66946381,7022390305162,0), (68477281,22963502742412,1), (69736021,7485822949837,1), (70421400,11484366683906,0), (73823281,7769359152787,1), (74085840,24077464225931,1),
  (75354181,23710471590037,0), (76885081,14429686951912,0), (79708860,19484039089631,0), (89438461,3904185315262,0), (92500261,10564513114387,0), (100111140,8245537490306,0),
  (101884921,14364522152212,0), (102157081,20561417306662,1), (103415821,5083737514087,1), (103687981,11280632668537,0), (104946721,21024849951337,0), (105218881,1999848030412,1),
  (105734160,3652112354006,1), (108207900,10045888392656,0), (109033981,21308386154287,1), (110564881,12027601516162,0), (111755700,24914207983781,0), (112095781,2746816878037,0),
  (118481940,3004623812306,0), (123118261,1502099879512,0), (126180061,8162427678637,0), (130432680,1089887889206,1), (134233200,19435858732406,1), (137295000,10155074094281,0),
  (137367781,8878547232787,1), (137781000,9082281248156,0), (138626521,18622764515587,0), (140157421,9341979877462,1), (141445440,21675378790181,0), (145775581,344731442287,1),
  (147306481,16285843879537,1), (150130260,7801169015756,0), (153396180,19760642867081,0), (160258500,3603931996781,1), (163806300,18472251587906,0), (167470740,5843452054556,1),
  (173093760,1250026918256,1), (174454441,16489657189237,1), (176155560,17191139355506,1), (197792280,23909699528831,0), (204654600,7752988658531,0), (208134241,14087571753487,0),
  (211196041,20747899552612,0), (211866840,9992508716306,1), (217489860,5399083580006,1), (220755780,17358557431331,1), (223817580,8077772793206,1), (227690881,16193989241662,1),
  (230679900,17142958998281,0), (231165900,16070166152156,0), (234567781,16940958089287,1), (243344941,2404701679612,1), (243515160,14789053919756,1), (244875841,18345814116862,1),
  (246406741,9065029478737,0), (246576960,5508269281631,0), (247937641,25006141915987,1), (248652061,22356568889887,1), (256705200,1311032262656,0), (257191200,238239416531,1),
  (260855640,12831336958556,1), (262629421,23536121088712,0), (262901581,4511119167787,1), (264432481,20452231605037,0), (275562000,20219222813906,0), (279226440,7590423280556,0),
  (280086541,6662944042987,1), (282331861,19954483454137,1), (285393661,1392914177887,0), (286924561,17334026615137,0), (295050481,11389818370162,0), (295565760,8347097523881,0),
  (296581381,2109033732037,1), (297840121,11853251014837,1), (298039500,14740873562531,1), (298112281,18050146169287,0), (301101300,5460088924406,1), (320264280,5784873059081,1),
  (320604361,14931941179387,1), (331277040,1148466884681,1), (334581721,16111493378212,1), (336112621,6830708740087,1), (336900060,21776938823756,0), (340199881,7114244943037,1),
  (343227780,24455628036956,0), (353637900,23167236757781,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 15157779151204, [
  (4884300,20315503723204,1), (6653221,39367019070758,0), (12538800,33417787918204,0), (16402381,4870229918933,0), (17860500,17705445522454,0), (18030600,32942916771454,0),
  (22963500,12428136610579,0), (27847800,17585861182579,0), (33169500,1873518786829,0), (33339600,17110990035829,1), (35502300,30688145377579,1), (37373281,2731576652183,0),
  (48478500,28078087176829,0), (52682281,13104218306558,0), (53581500,22800778264954,0), (55404000,5902991108704,0), (60336781,39308786696558,1), (63058500,19005275303704,0),
  (63787500,12246160441204,0), (67991281,23476859960933,0), (70713000,32107559498704,0), (75645781,7644933225308,1), (78367500,3173348568079,1), (79096500,38450728831204,0),
  (82593961,34616458956458,1), (87382681,8591209306058,1), (93676500,29377916958079,0), (97902961,2952605485208,0), (102691681,18963850960433,1), (113211961,13325247139583,0),
  (122642100,29849321892079,0), (125655181,13504565879183,1), (127696381,875419724558,0), (131949000,10816347681829,0), (133309681,39709134269183,1), (136175461,7865962058333,0),
  (137951100,14017395156454,0), (140964181,23877207533558,1), (144264121,18172861210883,1), (147258000,37020916071829,0), (150659881,37452629768933,1), (151484461,18238603712708,0),
  (154912500,8086705141204,0), (156273181,34249849187933,0), (158314381,21620703033308,0), (159573121,28545502865258,0), (160914600,11287752615829,0), (162567000,21188989336204,0),
  (174788161,31692708501833,0), (174882121,38918144519633,0), (176223600,37492321005829,0), (177876000,5357062600579,0), (181277881,16161417952058,1), (182442661,15860781766208,1),
  (182706721,11524665156383,0), (185530500,18459346795579,1), (188932381,329491216433,1), (190097161,28855030583,0), (190191121,7254291048383,0), (191532600,21660394270204,0),
  (197751661,26233423420583,0), (198015721,21897306810758,1), (200839500,2627420059954,1), (205406161,10401496684958,0), (208494000,15729704254954,1), (213060661,36606065074958,1),
  (213154621,1795005967133,0), (214107300,14128313964454,0), (216148500,28831988449954,1), (220715161,20774138339333,1), (220809121,27999574357133,1), (221761800,27230598159454,0),
  (224702100,8376133905829,0), (226816081,37674467384933,1), (229635000,29897848870579,0), (239112000,26102345909329,0), (242125081,6010613913683,1), (244725300,24500955618829,1),
  (246037381,34350369357683,0), (253691881,18518442622058,0), (257434081,16383255568058,0), (258987661,25687494912458,1), (260034300,8669028883204,1), (261346381,2686515886433,1),
  (262974600,31851059755204,1), (265088581,551328832433,0), (265137300,3391719971329,1), (266906221,5519451567008,0), (270629100,2916848824579,1), (272743081,26755897222433,1),
  (272791800,16494004166329,1), (274560721,31724019957008,0), (275343300,34873597273204,0), (275562000,24438563789329,1), (278283600,16019133019579,1), (283216500,37540847984329,0),
  (284309881,39263725930808,1), (285768000,13883945965579,0), (285938100,29121417214579,1), (290652300,19041670537579,1), (290871000,8606637053704,0), (293592600,187206283954,1),
  (299618881,7599872459558,1), (301077000,40088514355579,1), (301247100,13289490478954,1), (305280781,37125072664058,1), (306180000,34811205443704,1), (308901600,26391774673954,1),
  (312935281,21293145928433,1), (314927881,17972514113933,0), (316386000,24256587619954,0), (318670081,15837327059933,0), (320589781,5461219192808,1), (321489000,18979278708079,1),
  (328244281,31665787582808,1), (339349500,21526945079329,0), (341682300,8305076544454,1), (347004000,34629229274329,0), (354658500,5695018343704,0), (356991300,34509644934454,0),
  (358155961,11141533107083,0), (378253681,37525420236683,0), (388773961,31886816415833,0), (392202000,35929059055579,0), (393562681,5861566765433,1), (399856500,6994848124954,0),
  (401217181,32066135155433,0), (404082961,222962944583,0), (407511000,20097132319954,1), (411737461,26427531334583,0), (415165500,33199416514954,0), (416526181,402281684183,0),
  (418567381,29809630655183,1), (419391961,10595604598958,0), (424180681,26606850074183,1), (427046461,36800172988958,0), (433876381,40182272309558,1), (436476600,20568537253954,0),
  (438129000,30469773974329,0), (439489681,36979491728558,1), (444131100,33670821448954,1), (445783500,1535563043704,1), (450350161,8217782652458,1), (451785600,4736610518329,0),
  (453438000,14637847238704,1), (458098621,41647787060258,0), (459440100,17838894713329,0), (461092500,27740131433704,0), (464494381,18891060492683,1), (465659161,18590424306833,0),
  (465753121,25815860324633,0), (470107681,15688279911683,0), (473407621,9983933589008,1), (474749100,2006967977704,0), (476401500,11908204698079,0), (484056000,25010488893079,1),
  (491710500,38112773088079,0), (494723581,30031468271183,1), (495112381,39636343801433,0), (497323800,36511382797579,0), (499365000,9178562157454,1), (504195721,19167664270133,0),
  (505367100,12379609632079,0), (510421381,7972490330183,0), (511586161,7671854144333,1), (511680121,14897290162133,1), (511850221,3335737534508,1), (512632800,20679456061954,0),
  (521599381,10875443508308,0), (522328500,6448919616829,0), (525341581,8740256454308,0), (526989121,25269931816508,0), (527159221,13708379188883,1), (533044800,41606715540079,1),
  (534813721,39912947578883,0), (536908381,21248085162683,1), (537637500,32653488006829,1), (542468221,24081020843258,0), (548305081,3280971373058,1), (550905300,2117886785704,1),
  (552217381,31620726817058,0), (555959581,29485539763058,0), (558559800,15220170980704,0), (561500100,38402201852704,1), (563662800,9942862068829,1), (565431721,18621735762008,1),
  (566214300,28322455175704,1), (566433000,17887421691829,0), (567526381,41993368471433,1), (571268581,39858181417433,1), (581742000,2055494956204,0), (582835381,10329515000183,1),
  (584293500,20435088063079,1), (586626300,7213219528204,1), (589396500,15157779151204,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 11285823984233, [
  (5103000,48646931373608,0), (6879600,5868948164108,0), (9779281,26157820300516,1), (20280121,26978548377916,1), (20325481,8341886713141,0), (25833481,30533425072516,1),
  (26574361,988624471816,1), (34111681,10046952315766,0), (37675800,48802303619483,0), (44317681,49549779237016,1), (47541600,14756895357233,0), (62056800,19637900611358,0),
  (67159800,2028206682608,0), (76458481,5724229507516,0), (100680721,3461939098291,0), (110886721,42964766019541,0), (111839281,36390480286141,0), (128395800,10595084810108,1),
  (133887600,7349643149108,1), (135513000,38387830406108,1), (138990600,44710750538483,0), (146879881,14433888937141,0), (154866600,44895837411608,0), (187023600,28162473167858,1),
  (189129481,2929039995016,1), (195528600,53783784604733,1), (200631600,36174090675983,1), (212946721,53197426005166,0), (215940600,38315810207858,0), (223152721,37729451608291,0),
  (229548481,48558620145016,0), (235797361,41205357903691,1), (239709121,51727307412916,0), (252001800,23815575747608,1), (253540681,34795711350766,0), (273774600,3651682969733,0),
  (275135281,8786095208641,1), (277176600,46882688335358,0), (281485800,32012280128858,0), (283500000,22443918335483,0), (285681481,45940962939391,1), (286977600,28766838467858,1),
  (288603000,4834224406733,1), (291189481,13161699980641,1), (295887481,30472988542516,1), (301077000,16759107232358,0), (301395481,52664526901891,0), (310175881,41800305177766,1),
  (318340800,14772759946358,0), (331268281,6168438003016,1), (340113600,49579668486608,1), (348618600,20230178605358,0), (353316600,19724022666608,1), (356102881,54650622369016,0),
  (363133800,25111183859483,0), (365980561,40576062535066,1), (366308881,39182647972141,1), (369192600,19909109539733,0), (370251000,52903929455483,1), (392799121,39590896732291,1),
  (399093361,13600972826191,1), (409299361,53103799747441,0), (411907561,53426379726316,0), (412235881,52032965163391,1), (414957600,11187362804108,1), (421761600,42678572217233,0),
  (422113561,37958405329441,0), (422169721,38443358118916,1), (426864600,25068878288483,1), (429472800,16068368058233,0), (430266600,13329082335983,0), (436590000,43861113654233,0),
  (448932121,36973239526666,0), (454167000,38176302551108,1), (454485481,40528116221266,1), (455226361,10983315620566,1), (455943600,50369120659733,0), (466327800,53799649193858,0),
  (471430800,36189955265108,0), (472969681,4573669067641,0), (484358281,49002828640516,1), (491502600,21895960463483,1), (494564281,33534854243641,0), (494904481,31186895053141,0),
  (501303600,3780110595983,0), (510618481,37910459015641,0), (515403000,46743180678608,0), (516223800,46528379178233,1), (522282600,41326304858483,0), (523341000,19350323456108,0),
  (540491281,46385171434891,1), (550697281,30917197038016,1), (574851600,9124966217858,0), (582951600,51849815644733,1), (584577000,27917201583608,1), (621130561,38672311840066,1),
  (641190600,82150416608,0), (649290600,42806999843483,1), (651804721,47724142757041,0), (658155121,22219171640416,0), (663390000,30799268607983,0), (668493000,13189574679233,1),
  (670269600,25382392787858,1), (671986681,5287575578266,0), (706168800,50706054314483,1), (714288121,19601514434791,0), (719841481,23156391129391,0), (720582361,48582391846816,0),
  (724494121,4133540037916,0), (724539481,40467679691266,0), (728119681,2669918372641,0), (730047481,7688416732516,0), (730788361,33114417449941,1), (738325681,42172745293891,0),
  (750141000,6288478409858,1), (757020600,871602589733,0), (759920281,16163129151766,1), (772507800,41663238513233,1), (775974481,20538733923766,0), (777270600,25227524179733,0),
  (784426561,11067926762566,1), (789177600,39109039664108,1), (791785800,30108529433858,1), (792579600,27369243711608,1), (794458681,39555088088266,0), (794960881,49177339120891,1),
  (798903000,2930473711733,1), (802380600,9253393844108,0), (805847281,29013446343016,1), (816053281,13545471946141,1), (823359600,46799588106608,0), (840559561,8450269556941,1),
  (840887881,7056854994016,1), (850413600,47675917791608,1), (850765561,47953096478191,0), (850821721,48438049267666,0), (851093881,46559681915266,0), (858918600,18326427910358,0),
  (861027721,32970074870791,0), (877584121,46967930675416,1), (878536800,5597739235733,1), (879330600,2858453513483,1), (883878361,20978006769316,1), (884595600,395664915983,1),
  (885654000,33390484831733,0), (896692561,5832612351316,0), (897020881,4439197788391,1), (906954721,45820392062041,1), (917160721,30352417665166,1), (920494800,25719326442608,0),
  (923556481,41181586201891,1), (925257600,9283612109108,1), (933717121,44350273469791,1), (933762481,25713611805016,1), (939270481,47905150164391,0), (940011361,18360349563691,0),
  (940566600,11425331640983,0), (944875800,51525724752608,1), (945669600,48786439030358,1), (947548681,27418677407641,1), (950367600,48280283091608,1), (969570000,18662857927358,0),
  (971346600,30855676035983,1), (979349281,40911888186766,1), (981730800,34286204570108,0), (986833800,16676510641358,1), (989895481,23095954599391,1), (993475681,40268994598891,0),
  (995403481,45287492958766,0), (1003503600,14122311792233,1), (1003681681,24801020202016,1), (1006905600,2382515839733,1), (1011603600,1876359900983,0), (1030806000,27229736054858,1),
  (1035482281,38294230981141,1), (1037685600,21812860234733,1), (1038744000,54807680150483,0), (1059988561,33199028591941,1), (1068481800,9775414371983,0), (1070250721,18216006984541,1),
  (1073244600,48310501356608,1), (1078347600,30700807427858,0), (1090254600,44582322912233,1), (1092862800,35581812681983,0), (1097013121,16745888392291,0), (1099980000,8403756959858,0),
  (1103307361,45726765804316,1), (1103457600,14726677092233,1), (1105915561,46049345783191,1), (1116121561,30581371386316,1), (1117557000,2718945856733,0), (1119333600,14911763965358,1),
  (1148493481,33151082278141,0), (1149234361,3606281677441,0), (1151490600,53149201039733,1), (1153146121,14128231186666,0), (1156593600,35539507110983,0), (1178793000,11285823984233,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 10548738714827, [
  (1458000,45756794722952,0), (3159000,73599148637327,1), (3402000,66233446543577,1), (4860000,22039233981077,0), (7069561,79203044098804,0), (7921681,72010190480854,0),
  (8262000,77723941809827,0), (8505000,70358239716077,0), (9622681,48292629738979,0), (10471561,31767922615054,0), (11323681,24575068997104,0), (11663881,51592464276979,0),
  (11664000,54006381067952,1), (11832361,60435235163929,0), (13024681,857508255229,1), (13364881,27874903535104,0), (13365000,2446466411702,0), (13533361,36717674422054,1),
  (13608000,74483032888577,0), (13873561,63735069701929,1), (14045281,2507425524229,0), (15065881,4157342793229,1), (15234361,13000113680179,0), (16426681,32824655342104,0),
  (16767000,58131174240452,0), (17010000,50765472146702,0), (17447281,34474572611104,1), (18127681,9107094600229,0), (18711000,78607826061077,0), (21937921,25853754880579,1),
  (22113000,54890265319202,1), (22355881,38628828591979,1), (22550281,42724158956104,1), (23571000,10696052756702,1), (24056881,14911267850104,0), (24397081,41928663129979,1),
  (25272000,38538406671077,0), (25757881,70595975678854,0), (27040921,34103341225579,1), (30375000,42663199843577,1), (30860881,78845562023854,1), (31123321,40703010301579,0),
  (32076000,70505553757952,0), (32143921,42352927570579,0), (32319000,63139851664202,1), (32902081,2743127991229,0), (34525321,72670157388454,1), (35545921,74320074657454,0),
  (35721000,39422290922327,0), (36226321,48952596646579,0), (37246921,50602513915579,0), (38880000,23070432274202,0), (40581000,50912786188577,0), (41329321,57202182991579,0),
  (42282000,78755140102952,1), (44226000,19829523352952,1), (45683881,53654860863229,1), (45684000,55037579361077,1), (47385000,3477664704827,1), (48745681,58604612670229,1),
  (49086000,31320018619202,0), (49329000,23954316525452,1), (50786881,61904447208229,1), (51295561,18362344804429,1), (52487881,38186886466354,1), (52488000,7602457877327,1),
  (52996561,74047052633179,0), (53848681,66854199015229,0), (54188881,14469325724479,0), (54189000,35444811791702,0), (54432000,28079109697952,0), (55549681,43136638273354,1),
  (56058361,78996804440179,0), (56398561,26611931149429,1), (57591000,11727251049827,1), (57834000,4361548956077,1), (58099561,2894370407554,1), (58951681,75103785360229,1),
  (59291881,22718912069479,1), (59292000,39569604964202,1), (59460361,31561682956429,1), (59972281,76753702629229,0), (60993000,67411958878577,1), (61161361,7844122214554,1),
  (61478881,48940811523229,0), (62353681,27668663876479,1), (62937000,8486342128577,1), (63374281,29318581145479,0), (65075281,5601020403604,1), (65221081,28523085319354,0),
  (66096000,71536752051077,1), (66264361,16093708559554,1), (66922081,4805524577479,1), (68040000,12611135301077,1), (68623081,60490232406229,1), (69565921,76382471243704,0),
  (69983881,9755276384479,1), (70324081,36772671664354,1), (71199000,75661545223577,0), (71442000,68295843129827,0), (71684881,65439984213229,0), (71947321,27297432490954,0),
  (72025081,13055110922479,1), (73648321,3579871749079,0), (74668921,5229789018079,1), (76545000,72420636302327,1), (78070921,37196936104954,0), (79704000,56068777654202,0),
  (79947000,48703075560452,0), (80452321,67514165922829,1), (82153321,43796605180954,1), (83173921,45446522449954,1), (84807000,60193570826702,1), (85050000,52827868732952,0),
  (86508000,8633656170452,0), (88717561,52391888477554,0), (89910000,64318363999202,0), (90153000,56952661905452,1), (91610881,48498869397604,1), (93311881,24781308655729,1),
  (93555000,33235101163577,1), (95521561,36923914080679,1), (96882361,65591226629554,1), (98415000,44725596429827,1), (98658000,37359894336077,1), (98923561,68891061167554,1),
  (99775681,61698207549604,1), (100116000,72567950344202,0), (101817000,21008035687952,0), (101985361,73840812974554,0), (102497281,39630564076729,1), (102643081,62552628992479,1),
  (103177681,14263086065854,0), (103761000,41484687508577,1), (104026561,77140647512554,1), (105219000,76692743516702,0), (105387361,26405691490804,1), (105704881,67502380799479,0),
  (106920000,25132828860452,0), (107088361,2688130748929,0), (107405881,43784820057604,1), (107600281,47880150421729,1), (108621000,52975182774827,0), (108864000,45609480681077,0),
  (109106881,20067259315729,1), (109447081,47084654595604,1), (111002281,445028937979,1), (111148081,23367093853729,0), (112023000,29257622032952,0), (112266000,21891919939202,0),
  (113724000,57099975947327,0), (113791921,15541771949329,0), (114209881,28316845660729,1), (115425000,5540061291077,0), (115668000,77576627767952,0), (115910881,4599284918854,0),
  (116251081,31616680198729,0), (117126000,33382415205452,1), (117193921,47508919036204,1), (117874321,22141441025329,0), (118827000,61224769119827,0), (120528000,9664854463577,0),
  (122229000,37507208377952,1), (124678321,6673466628454,1), (125631000,13789647636077,1), (125874000,6423945542327,1), (126379321,62358174457204,0), (130977000,10548738714827,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 74655599930389, [
  (832799,65768547988382,1), (2522459,122449676442332,0), (4500360,61782432398164,0), (16737840,88878857328739,1), (20173979,7501742741732,0), (21942900,73308976277014,0),
  (23626199,72889882083257,1), (27463860,104364856031914,0), (44906400,115891399910764,0), (50427360,20837794288789,0), (67869900,32364338167639,0), (69843179,109602505505732,0),
  (73390860,63420217922539,0), (77377799,10629768667757,1), (79067459,67310897121707,0), (85032299,17726839273382,0), (96354360,106002641556289,1), (96718979,78472448797982,0),
  (100171199,17751102762632,1), (104373479,85569519403607,0), (113796900,117529185435139,0), (119317860,22475579813164,0), (122369940,32539035290239,0), (136760400,34002123692014,1),
  (142281360,65058003446914,1), (145333440,75121458923989,0), (154042679,61560796790732,1), (161577299,88697545329632,0), (163266959,19269188406707,0), (166766040,114865054315489,0),
  (168296940,117703882557739,1), (186327659,102704395511957,0), (191260440,34176820814614,0), (212693040,73920416206114,1), (235656540,116502839839864,0), (238122299,33558766009007,0),
  (239811959,90239894462957,0), (257463479,101401446139232,1), (258620040,32975778096739,1), (262872659,47565616191332,1), (265117979,108498516744857,0), (270527159,54662686796957,0),
  (316356959,35101115142332,0), (324011459,42198185747957,0), (327510540,34613563621114,0), (330718140,100613720593864,1), (347072159,125633392853207,0), (353171340,58176877895614,1),
  (373437540,119778410888614,0), (376645140,59669082484489,1), (392901959,106071821198582,0), (399098340,17232239786239,0), (399608640,102251506118239,1), (400556459,113168891804207,1),
  (411369959,59139300563582,1), (445025340,102397087053739,1), (468499140,103889291642614,0), (469446959,50933041877957,1), (477101459,58030112483582,0), (513915840,104034872578114,1),
  (536879340,20507810834989,0), (559842840,63090234468739,1), (560353140,22000015423864,0), (564459959,74971227299207,1), (572114459,82068297904832,0), (603592560,121798173058039,1),
  (609366359,32534384600957,0), (626556060,38271111314914,1), (630191459,73862039219207,1), (636752340,103618927048114,0), (637845959,80959109824832,0), (648659459,26929518584207,0),
  (649519560,80853534948664,1), (672483060,123435958582414,0), (677989559,20094147041207,1), (682679340,62674288938739,1), (685911359,103505090657207,0), (711868500,7506393431014,0),
  (717549959,90803154034832,1), (718410060,82491320473039,1), (734832000,50088817064764,1), (774533340,106894498096864,0), (801749459,42761445319832,1), (803722500,51726602589139,0),
  (810264060,602044254289,1), (825665400,50379978935764,0), (846655859,324602621582,0), (848628900,92962402569514,0), (849649500,10781964479764,1), (866387340,25005221878114,1),
  (880165440,50554676058364,0), (895576500,95946811747264,1), (900076860,83073644215039,0), (903128940,93137099692114,0), (912314340,110170069145614,1), (915279059,113993850438707,1),
  (926092440,9610037948989,0), (930855359,78392379283457,1), (941503500,55002173637889,1), (949055940,52192461582739,0), (954839459,58593372055457,1), (991824059,58855071118082,1),
  (993452040,8408995231114,0), (994982940,11247823473364,0), (999478559,65952141723707,1), (999745859,16156529357207,0), (1003402199,98548521965132,1), (1031384459,3454592734832,0),
  (1037857860,86349215263789,1), (1039038959,10551663340457,0), (1055300400,97875759142639,1), (1076290859,87127235413457,1), (1079947199,43409742644507,1), (1083784860,45404577154414,0),
  (1083945359,94224306019082,0), (1085306040,52629204389239,1), (1088513640,118629361361989,1), (1101227400,56931121033264,0), (1131233040,11684566279864,0), (1144914059,74686997853707,1),
  (1154196540,54266989913614,1), (1156492199,114380448700757,0), (1160490359,39085526698457,1), (1192128959,26383590076082,0), (1200123540,13322351804239,1), (1210363679,32080657351982,1),
  (1223087040,55904775437989,0), (1225552799,66314476496507,0), (1226294640,121904932410739,1), (1229113559,26645289138707,1), (1240691699,66338739985757,1), (1244893979,8047671249857,0),
  (1248747840,79468089712489,1), (1249258140,38377870667614,1), (1269014040,14960137328614,1), (1272221640,80960294301364,1), (1286908679,103051363408232,0), (1294563179,110148434013857,1),
  (1298004059,90518924589332,1), (1302097799,11175697175882,1), (1305658559,97615995194957,1), (1313580359,54917453434082,1), (1317236699,11199960665132,1), (1317638340,81105875236864,1),
  (1318148640,40015656191989,1), (1321234859,62014524039707,0), (1321438979,79018377306107,0), (1363565340,40161237127489,0), (1364075640,125180503459489,1), (1378642799,82146403232132,0),
  (1382203559,42477215874332,1), (1390125359,125888159490332,1), (1393781699,82170666721382,0), (1397779859,6875744719082,1), (1397983979,23879597985482,1), (1401436199,89267737327007,1),
  (1403393159,96153253414457,0), (1405638479,30976668591107,0), (1409492340,125326084394989,0), (1430278560,15342113973664,0), (1447653179,125980360749482,1), (1455187799,27007623911507,1),
  (1455419340,84381446285614,0), (1458748559,113447921930582,0), (1474324859,77846450775332,1), (1476205560,100506961241164,1), (1477981199,34128958006382,0), (1479938159,41014474093832,1),
  (1487592659,48111544699457,1), (1501346340,43436808176239,0), (1524198179,70841581428857,1), (1531852679,77938652034482,1), (1539387299,105075400573382,1), (1545096060,102144746765539,1),
  (1546871699,98002593457007,1), (1561518000,69742243357264,0), (1564137659,119082250755707,0), (1566382979,53905665932357,0), (1591023060,61200108656164,1), (1600743179,15702802108232,0),
  (1601219340,438439012489,1), (1607445000,28797605247889,0), (1608397679,22799872713857,0), (1619493059,10267433894957,1), (1623586799,57033691858382,1), (1624182840,43020862646239,1),
  (1629387900,27450981594514,0), (1636950060,20255470546789,1), (1640682659,63943471435082,1), (1657872360,101089284983164,1), (1677288179,86673508164482,0), (1693073340,44658648170614,1),
  (1716036840,87241071804364,1), (1719472979,69737592667982,0), (1721241900,71671190752639,1), (1722262500,115600238039764,1), (1745226000,32073176296639,0), (1768189500,74655599930389,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 41564612531501, [
  (22161481,71715586927102,0), (23114160,6449797646351,1), (43764181,34361945226727,0), (56738761,40818575256577,0), (60978420,81453095615951,0), (62023201,115423143219502,1),
  (68997301,123223855013377,1), (79689301,105303535095877,0), (106905420,48697385128451,1), (118423620,92927992924826,1), (131691420,4997107882826,1), (144633481,107200939955227,0),
  (152832420,15941674640951,1), (164909401,62211578187877,1), (194519761,96503283085327,0), (199804201,44998365671377,1), (200581920,81973027528451,0), (217470301,34878757547752,1),
  (229741801,20043366977752,1), (233357760,77893641742976,1), (252598500,113627175604001,0), (258477361,60387079336702,1), (258804601,1140375745627,0), (275562000,97249320360251,0),
  (275712660,78512360718851,1), (281440861,27631368849202,0), (281768101,94494150635002,1), (299798820,12010989382451,0), (302248260,28760076011726,0), (305377981,4020451919602,1),
  (319326181,19621875507352,1), (321639660,45756650231351,0), (339942301,70364110575877,1), (345239701,47728008212002,0), (352213801,55528720005877,0), (359503920,120759948200951,0),
  (382467420,104382092957201,0), (407253420,60681815711576,0), (439912620,115856990266076,1), (441798181,55107228535477,0), (448125901,120625928557252,1), (453180420,27926105224076,0),
  (454772761,61563858565327,1), (460057201,10058941151377,1), (477736261,28808148077827,0), (483020701,103412716040752,0), (485839620,83101279778576,1), (512341200,118940879749751,1),
  (512958301,78457717347127,0), (518730361,25447654816702,0), (531766620,50345569291076,0), (535304700,102563024506001,1), (551124000,26824542812126,0), (552397320,84073552454951,0),
  (569237220,88877723326451,1), (574238160,117819213303851,0), (577810260,84444783840476,0), (581231700,69807314018501,0), (600208261,64293501105952,0), (600773760,68066928596726,1),
  (602542681,78036225876727,0), (608870401,17445440521627,0), (612466801,20589295485877,1), (615517261,84492855906577,0), (620801701,32987938492627,1), (635430301,113943070375252,1),
  (664165861,28177297357327,1), (688102981,4566380427727,0), (726919920,110933235054701,0), (728742420,83610813052826,0), (731342401,52930793549752,1), (738438120,29054357474201,0),
  (743273701,68473291520752,0), (760939801,58353683397127,1), (761401620,12676502230451,1), (773211301,43518292827127,0), (774669420,50855102565326,0), (784365120,122408132363576,0),
  (787903200,48516102201626,0), (801946861,83862005186077,0), (802274101,24615301595002,1), (807445260,46775716779851,0), (821835720,34830801022076,1), (824910361,51106294698577,1),
  (825883981,60251088256477,1), (833830200,15760391714126,0), (844799220,18452945778326,0), (849800160,47394435755726,0), (867762720,2075090534576,0), (869123401,108615501378502,1),
  (872613000,49753540153376,0), (873886320,107002549796201,0), (885759181,10341090869227,0), (895683301,79003645855252,1), (896849820,90624694552451,0), (899299260,107373781181726,1),
  (906375301,61083325937752,1), (956706949,108775578912937,0), (979518420,56886312750326,0), (991595401,17991369029752,0), (998242261,85038784414702,1), (1002481920,40508457506576,1),
  (1008231181,45826443897352,1), (1021192801,23414258877127,0), (1021205761,52283073927202,1), (1026490201,778156513252,0), (1027267920,122917665637826,0), (1033464301,8578868307127,1),
  (1059927120,51983354815451,0), (1062199861,48922580666077,1), (1062527101,115785362451877,1), (1085490601,83029651964377,1), (1086136981,25311663736477,0), (1086428700,87822954786626,0),
  (1109392200,71445099542876,1), (1120361220,74137653607076,0), (1123048681,8157376836727,1), (1125211500,121816103225876,0), (1126484820,52955627491826,0), (1128934260,69704714121101,1),
  (1129376401,73676076858502,1), (1132355700,55067244299126,1), (1143324720,57759798363326,0), (1148325660,86701288340726,0), (1148962201,36263509541377,0), (1149448320,36577772248076,1),
  (1151897760,53326858877351,0), (1152339901,40920366371002,0), (1166628301,26143901417752,0), (1194102000,72682537494626,1), (1217216160,37567722609476,1), (1220788260,4193293146101,0),
  (1222944361,71851578007327,0), (1246881481,48240661077727,0), (1255080420,112571020579076,1), (1268484181,10887019377352,1), (1274811901,76405719399127,1), (1283793181,31086374177977,1),
  (1309706701,59192506882627,1), (1316680801,66993218676502,1), (1325793420,36115032845951,0), (1345416361,107336931035452,1), (1348756920,19737177602201,1), (1358452620,91290207400451,1),
  (1361990700,17398177238501,1), (1369353481,83726014105852,0), (1389629401,38736652338502,0), (1395923220,3712876058951,1), (1400773500,51391325677751,1), (1412592901,5980941851002,1),
  (1418886720,113444506192076,0), (1423887660,16276510792601,0), (1426881301,117313962274627,1), (1439152801,102478571704627,1), (1441850220,97066650948326,0), (1446700500,18635615190251,0),
  (1447973820,75884624833076,0), (1469664000,2257759946501,1), (1469814660,109630285681976,0), (1470937320,59506769589326,0), (1483524601,103774935273127,0), (1487777220,64310940460826,1),
  (1492778160,93252430438226,1), (1506488101,71019224785627,0), (1507134481,13301236557727,0), (1541711761,108513710264077,1), (1550373901,61665649679752,1), (1564675261,75757999776577,0),
  (1569959701,24253082362627,1), (1576933801,32053794156502,1), (1587625801,14133474239002,1), (1599532920,119122162676576,1), (1601355420,91799740674701,0), (1605669361,72397506515452,1),
  (1605996601,13150802924377,0), (1628960101,106504577813752,1), (1629606481,48786589585852,1), (1634014620,20865429852326,0), (1647282420,59044030187201,0), (1652569981,16030879098352,1),
  (1656978120,4487574608576,0), (1666518181,31632302686102,1), (1670245920,42666174943451,0), (1679492761,38088932715952,0), (1683479700,40327174579751,0), (1689481681,124986077575477,0),
  (1694448720,43019728643951,1), (1695809401,64395292220377,1), (1706443200,23949319336001,0), (1710097801,49618827267127,0), (1723535820,5459847284951,0), (1725985260,22208933914226,1),
  (1740375720,10264018156451,1), (1745226000,57942467775251,0), (1745376660,39205508133851,0), (1748948760,5831078670476,0), (1763339220,119995648289576,0), (1766413861,95326503856702,1),
  (1768189500,41564612531501,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 109594934094046, [
  (10351800,87955367895796,0), (44405820,32280365462746,1), (45927000,68650295984671,0), (56278800,47010729786421,0), (73248181,119935413613817,1), (88557181,50602493081942,0),
  (90332820,117445212730246,1), (102205800,6066091677046,1), (103600620,125233792779496,1), (148132800,91230938944546,1), (159223320,119082998254621,0), (169759681,92199934592567,1),
  (185851260,30500811836896,0), (185919181,40033432705067,0), (194059800,50286300835171,0), (200377681,79643578905692,1), (201228181,96809997550067,0), (202224600,6575624951296,1),
  (205150320,78138360145246,0), (215686681,10310658373817,1), (231778260,115665659104396,0), (241381620,2399878451371,1), (248151600,91740472218796,0), (251077320,37193722035871,0),
  (266716681,31419894021317,1), (271115100,8213410475671,0), (282025681,88196458866317,0), (287308620,87564725718871,0), (337640268,41101560589126,1), (340005600,9851196000046,1),
  (378132300,79350494743921,0), (394737181,51148421590067,1), (401095800,121932918377671,1), (410046181,107924986435067,0), (425355181,38592065903192,0), (431815860,116684725652896,0),
  (431859600,54071405158171,1), (454779360,33157663909771,0), (455973181,26035710216317,0), (469986300,123570703902046,0), (475939681,92745863100692,0), (491248681,23412942568817,0),
  (492949800,40043642158921,1), (523669860,34795449434146,0), (552363181,121957371051317,1), (561840300,41681427683296,1), (562690681,78187769550692,1), (569596860,119960296701646,1),
  (603514681,19409466842567,0), (615523860,79015658592271,1), (618823681,76186031687567,1), (661450860,38071020482896,1), (667472400,35785399795546,1), (690435900,78367823429296,1),
  (700917181,51694350098192,1), (711868500,42445727594671,1), (713399400,120950247063046,0), (716226181,108470914943192,0), (731535181,39137994411317,0), (736362900,37423185319921,0),
  (757795500,1501089485296,0), (759938760,86185519665646,1), (780759000,44083513119046,0), (803722500,86665936752796,0), (814074300,65026370554546,0), (819420181,89504954179442,1),
  (822943681,34513488900692,0), (843234181,65726734714442,0), (851792760,4296243446896,0), (853561681,21957133213817,1), (858543181,122503299559442,1), (860001300,24081732445171,0),
  (861396120,17139948170746,1), (863767681,101844671569442,1), (872613000,88303722277171,1), (873852181,53170379027567,0), (879076681,32511751037567,0), (884179681,9400777526942,0),
  (894385681,89288315882567,0), (895681681,73410172976942,1), (904470181,40614023340692,1), (905928300,109246579712671,1), (914797681,122953907216942,0), (918540000,47359084167796,1),
  (920683260,5934028971271,1), (941608681,117630382135067,1), (943646760,48516452605021,1), (956917681,48297461603192,0), (960020100,24591265719421,1), (966610260,91098876238771,1),
  (972226681,105074026448192,0), (974818800,110884365237046,1), (976213620,103942580962621,0), (985909320,12626939170246,1), (986239681,51619248821942,0), (997782300,27357303493921,1),
  (999177120,20415519219496,1), (1008872820,55209362803996,1), (1012537260,50154238129396,1), (1016857681,39062893135067,0), (1020745800,69939727127671,0), (1022140620,62997942853246,0),
  (1031836320,97791786437746,1), (1035500760,92736661763146,0), (1035568681,38395647180692,1), (1045104120,105580366486996,1), (1049055181,58387029216317,1), (1054799820,14264724694621,0),
  (1068067620,22053304743871,1), (1091031120,64635728377621,1), (1094982181,102607238374442,1), (1097801100,27866836768171,0), (1100726820,99429571962121,0), (1110291181,33274317842567,0),
  (1113994620,107218152011371,1), (1120764600,70449260401921,1), (1125600181,90050882687567,0), (1140909181,20717962155692,1), (1143728100,113031684035671,0), (1144432681,91835982253817,0),
  (1164723181,123049228067567,0), (1180032181,53716307535692,0), (1181854800,56421497402671,0), (1189655100,72087045926296,1), (1192580820,17540295743371,1), (1195341181,110492872380692,1),
  (1200565681,89834244390692,0), (1210650181,41159951848817,1), (1215874681,20501323858817,0), (1220977681,123499835725067,1), (1225959181,97936516693817,0), (1227781800,15476859293296,1),
  (1232479681,61399745798192,0), (1235582100,31142407816921,0), (1236286681,54166915193192,0), (1246492681,7944968171942,0), (1261801681,64721533016942,0), (1278406681,105619954956317,0),
  (1281465360,52811090202271,1), (1292419681,52165177330067,0), (1293715681,36287034424442,1), (1311130681,51497931375692,1), (1319635800,59697068451421,0), (1323037681,39608821643192,1),
  (1325589181,91108077576317,1), (1326439681,108274496220692,1), (1327392360,11866452092896,1), (1338346681,96385386488192,1), (1340898181,21775157044442,0), (1356207181,78551721889442,1),
  (1372366681,26385220001942,0), (1385853181,46376602037567,0), (1401162181,103153166882567,0), (1411489800,103917277609546,0), (1425267900,53801040563671,1), (1431780181,90596811195692,0),
  (1442209860,98669084884771,1), (1448231400,96383464197421,1), (1457416800,62972639500171,1), (1462398181,78040455508817,1), (1465173360,15142023141646,1), (1465921681,23048990230067,0),
  (1471194900,12856402454296,0), (1481230681,79825555075067,0), (1486212181,54262236043817,1), (1488136860,57724446775396,0), (1494158400,55438826088046,1), (1496539681,10492634543192,0),
  (1501521181,111038800888817,0), (1523350681,5169109461317,0), (1538554500,62099153887171,0), (1538659681,61945674306317,0), (1540085400,14494187978671,0), (1553968681,118722239151317,0),
  (1565875681,106833129418817,0), (1567981681,65267461525067,1), (1569277681,49389318619442,1), (1581184681,37500208886942,0), (1598599681,52711105838192,1), (1601151181,104210361771317,0),
  (1617310681,52043859883817,1), (1629217681,40154750151317,0), (1630408500,106319363045296,1), (1631769181,91654006084442,1), (1647078181,22321085552567,0), (1647928681,39487504196942,1),
  (1663237681,96264069041942,0), (1676335500,65374724935921,1), (1677696181,9764729865692,0), (1678546681,26931148510067,1), (1692033181,46922530545692,0), (1693005181,66541294710692,1),
  (1693855681,83707713355067,0), (1699299000,107957148569671,0), (1709650800,86317582371421,1), (1724405760,109114517006896,1), (1745226000,67012510460296,0), (1747369260,25587455263771,0),
  (1768189500,109594934094046,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 42985199933029, [
  (5343120,199092689771329,0), (6363720,57406044295954,1), (6804000,51234786278029,0), (8998920,118829452467079,1), (9035161,220039038995483,1), (10810800,77266814300029,0),
  (12172561,10614123420608,1), (12630960,81943980568804,1), (14097481,224550995294333,1), (17352720,123664626685954,1), (19971601,149864740250933,1), (22602481,6968155444958,0),
  (23373720,78030010158454,1), (28476601,170488706113433,1), (29338560,91614329006554,1), (29502601,120041830884683,0), (29837401,30864457224308,0), (31107481,27592121307458,1),
  (31148161,35454544526108,1), (34362720,144288592548454,0), (36868201,63794056051433,0), (36981601,191112671975933,0), (38007601,140665796747183,0), (39612481,48216087169958,0),
  (45373201,84418021913933,1), (46512601,161289762609683,0), (47414520,234222178290454,1), (48351960,125254308880054,1), (52731000,106919494106779,0), (53220481,81214432549958,0),
  (55509001,177811850817308,1), (57620520,8389752096079,0), (58981201,117416367293933,1), (59094720,121340338469704,0), (60120601,194288107989683,1), (60455401,105110734329308,1),
  (61729920,182763746640829,1), (64014001,198435816679808,1), (64424520,16639338441079,0), (70083720,187598920859704,0), (71442000,129605856555529,1), (81024001,1476942692933,1),
  (82069560,155548623180304,1), (83120281,143132161172708,1), (84072960,168564637191304,1), (85580161,167447926046108,1), (87093720,208222886722204,0), (88011720,156401080435954,0),
  (88717561,196229816183108,1), (93341520,51700080407329,1), (93795120,68130506544454,0), (97450920,226074074952079,0), (99079560,176172589042804,0), (99262800,184511436785029,1),
  (101082960,189188603053804,1), (105021601,117897593164058,1), (105233281,196754472415208,1), (105727561,237477747908108,0), (105804720,230909249170954,1), (109468800,196885816302529,0),
  (113526601,138521559026558,0), (114460920,8491235102704,0), (116198161,3487397439233,1), (117790560,198858951491554,0), (119335561,32269287576233,1), (121260481,7999353738083,0),
  (122031601,159145524889058,1), (122814720,13326409321579,0), (123392401,19521275999933,1), (127840561,52893253438733,1), (127996560,211233331009054,1), (129516120,111440834855704,1),
  (134800560,219482917354054,1), (136665601,141696995040308,0), (139722120,123815214373204,1), (140742720,220335374609704,1), (141183000,214164116591779,0), (144031201,85449220207058,0),
  (145170601,162320960902808,0), (145189800,1989338901904,1), (145505401,73143587242433,1), (146072520,115634374581079,0), (146775481,69871251325583,1), (150181920,51801563413954,1),
  (152536201,106073186069558,1), (153675601,182944926765308,1), (154010401,93767553104933,1), (162672001,199467014972933,1), (168741720,69011117150329,0), (170100000,11018052846154,0),
  (171177001,220090980835433,1), (172524960,37602453964429,1), (175443120,167125542684454,1), (176904000,19267639191154,0), (179098920,86862305380204,0), (179682001,2508140986058,0),
  (180910800,45299667213154,1), (181778281,144163359465833,0), (181793520,158944702892329,0), (182730960,49976833481929,1), (183154201,180319463174558,0), (185902920,95111891725204,1),
  (190071601,85930446077183,1), (190283281,164787325328333,1), (193473720,46062863071579,0), (195880561,217884980338733,0), (197920800,65923633075654,0), (198576601,106554411939683,0),
  (198788281,185411291190833,1), (204462720,112321445461579,1), (209753161,230351021926733,0), (217514520,202255031203579,1), (222050401,20552474293058,1), (222390720,81123605037829,0),
  (222831000,74952347019904,1), (223361161,25142561594858,1), (227720520,214629410721079,0), (231866161,45766527457358,0), (234524520,222878997066079,1), (237586201,74106038982683,1),
  (238725601,150977779678433,1), (240183720,155631773772829,1), (245433481,70902449618708,0), (250651800,129857927249404,0), (252668401,94798751398058,1), (253938481,91526415481208,1),
  (254172960,136597490104429,1), (256227001,188123833748558,0), (257193720,176255739635329,1), (258111720,124433933349079,1), (258552000,118262675331154,0), (259699201,127728350225183,1),
  (260838601,204600090920933,1), (264732001,208747799611058,1), (266828281,112196212378958,1), (267550920,194106927865204,1), (268204201,148352316087683,1), (269179560,144205441955929,0),
  (270245520,27982519665454,1), (271182960,157221455966929,0), (275121720,145057899211579,1), (279568800,164918669215654,1), (280930561,185917833251858,1), (283838281,153444144103958,1),
  (286298161,177759908977358,1), (289435561,206541799114358,0), (295350001,44787271004183,0), (297234601,107585610232808,1), (297446281,186442489483958,1), (298096560,179266183922179,0),
  (299162520,63043261631704,0), (299616120,79473687768829,0), (299906161,210758254357358,0), (308370481,223519797001208,1), (308411161,231382220219858,0), (311548561,21957304644983,0),
  (313477920,11584829982079,1), (315605401,9209293068683,0), (316626120,100097653631329,0), (316916161,13799380370483,1), (320053561,42581270507483,1), (320281920,19834416327079,0),
  (321978481,18311336669333,1), (322093800,216478583871904,0), (322749601,169457507820308,0), (323775601,119010632591558,0), (323913960,221155750140679,1), (327852720,208992193385329,0),
  (332299800,228852963389404,0), (333817560,222576512233429,1), (336244201,75137237275808,0), (337383601,152008977971558,1), (338841720,37043970063454,0), (341277001,156156686661683,1),
  (345543120,135158395597579,0), (345888601,172632943834058,0), (346223401,83455570173683,0), (347004000,225507297816154,1), (350827560,4993672384054,0), (351893520,126977555805454,1),
  (353254201,116385169000808,1), (359634960,26259272740054,1), (360383281,100853031154583,0), (361759201,137009134863308,1), (362553120,155782361460079,1), (364014000,7924457966779,0),
  (368020800,33956485988779,1), (368903520,147601521667954,0), (369538560,27680034832804,0), (373991281,133851376534583,0), (374562720,80354298374704,1), (375367201,170007480243308,0),
  (380400001,12820123917308,0), (382496281,154475342397083,0), (384919920,98205486604579,0), (388093561,207572997407483,0), (388551960,61320014706304,0), (392931000,42985199933029,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1, [
  (952679,851795115884213,0), (1458119,1985488626784163,1), (1775639,1708206280418138,1), (2818919,1409667499903163,1), (27216119,886525874396663,0), (29257319,22794184075163,1),
  (32076119,1892680780402913,1), (33436919,1316859653521913,0), (57568439,1682013843772763,1), (59467079,1817821676883713,1), (63957719,346384208457788,0), (64054919,1224051807140663,1),
  (88186439,1589205997391513,0), (88452119,700910181634163,0), (90493319,1981039742719538,0), (92806679,573371576740463,0), (93312119,1707065087640413,0), (94575719,253576362076538,0),
  (94672919,1131243960759413,0), (118804439,1496398151010263,1), (119070119,608102335252913,1), (120703079,1632205984121213,1), (121111319,1888231896338288,1), (171442967,188786669134928,1),
  (221774615,626671924316393,1), (272106263,796430645966183,0), (322437911,724926289714673,0), (372769559,859899233680988,1), (423101207,36142772679878,1), (473432855,247202997929843,1),
  (523764503,434802053090633,0), (574096151,567676374216998,0), (578340119,1359845890941038,1), (579973079,240088288402463,1), (582694679,1232307286047338,1), (584463719,912512071383413,0),
  (584560919,1790179670066288,0), (610999319,403306354238288,0), (613818119,129331699159163,0), (614135639,1995910604200013,1), (615081719,819704225002163,0), (615178919,1697371823685038,1),
  (639310439,2062526013935888,0), (639576119,1174230198178538,1), (643930679,1046691593284838,1), (644436119,36523852777913,1), (644753639,1903102757818763,0), (645699719,726896378620913,0),
  (672235319,217690661475788,1), (674548679,953883746903588,1), (675054119,2087577257803538,0), (675371639,1810294911437513,1), (676414919,1511756130922538,1), (700812119,988614505416038,0),
  (702853319,124882815094538,0), (705166679,861075900522338,0), (705672119,1994769411422288,1), (731164439,1784102474792138,0), (733063079,1919910307903088,0), (735784679,768268054141088,1),
  (736290119,1901961565041038,0), (736607639,1624679218675013,1), (737650919,1326140438160038,1), (761782439,1691294628410888,0), (763681079,1827102461521838,1), (814012727,1180098212281853,1),
  (864344375,916356148821068,0), (914676023,1553866416232358,0), (965007671,1170527696139848,1), (1015339319,798769798864538,0), (1065670967,1027454315826803,1), (1116002615,536887222434518,0),
  (1166334263,1192237823356808,1), (1196920919,2077883993848163,1), (1221052439,299176932692138,1), (1222951079,434984765803088,0), (1223359319,691010678020163,0), (1226495639,139753676575013,1),
  (1251670439,206369086310888,0), (1253569079,342176919421838,1), (1253977319,598202831638913,1), (1256290679,1334395917066713,0), (1256796119,324228176559788,1), (1257113639,46945830193763,0),
  (1258059719,1014600702402788,1), (1282288439,113561239929638,1), (1284187079,249369073040588,1), (1286908679,1241588070685463,0), (1287414119,231420330178538,1), (1287731639,2097999235219388,0),
  (1288677719,921792856021538,0), (1312906439,20753393548388,0), (1363238087,373599009322403,0), (1413569735,135224423872493,0), (1463901383,18516259692158,1), (1514233031,829923882014273,1),
  (1564564679,1068222894951713,0), (1614896327,152896025521103,1), (1665227975,1831557661546568,1), (1715559623,1732689830877233,0), (1765891271,604614879170348,1), (1816222919,1698847069957538,0),
  (1866554567,714739877415428,0), (1916886215,1146884192391893,1), (1967217863,647950018546058,1), (2017549511,923645906310173,1), (2067881159,1854118983829613,1), (2118212807,383324791488503,0),
  (2168544455,768343947509093,0), (2218876103,993512390776133,0), (2269207751,111211189916873,0), (2319539399,2077317316261688,1), (2369871047,1244005084410953,0), (2420202695,1163992404788168,0),
  (2470534343,1168794375854333,1), (2520865991,252665046661073,0), (2571197639,692636293736888,0), (2621529287,1696198184469653,1), (2671860935,131461378085993,0), (2722192583,1641851451670658,0),
  (2772524231,1891286156236523,0), (2822855879,1929291484332713,0), (2873187527,64098318147728,1), (2922658319,1971758958081413,1), (2925477119,1697784303002288,0), (2926740719,244295577438413,0),
  (2951235119,598821550614788,0), (2952868079,1622925199483088,0), (2953276319,1878951111700163,0), (2955589679,471282945721088,0), (2956412639,1327694110255013,0), (2957358719,151487731057163,1),
  (2983894319,1786143265318913,0), (2987030639,1234886263873763,1), (2988073919,936347483358788,1), (3012471119,413205857852288,0), (3062802767,1637207791658303,1), (3113134415,126128272833518,1),
  (3163466063,880576426685183,1), (3213797711,419279115632423,0), (3264129359,1528734446601863,0), (3314461007,1484563895203253,0), (3364792655,1890520597853843,1), (3415124303,518947833809633,1),
  (3447343919,1688091039046913,1), (3471741119,1164949413540413,1), (3473374079,45191811001838,0), (3473782319,301217723218913,0), (3502093439,1960437382916513,1), (3502359119,1072141567159163,1),
  (3506713679,944602962265463,1), (3507219119,2078296473165413,1), (3507536639,1801014126799388,0), (3534610079,2003437369646213,0), (3535018319,115602030456413,1), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 761101570363481, [
  (24909120,373433866139681,0), (26684759,917123455928353,0), (30618000,668293723982231,1), (52624080,2045803759308656,1), (55527120,280626019758431,0), (86145120,187818173377181,0),
  (87920759,824315609547103,1), (111721799,947955302799178,1), (113082480,303991990987031,0), (143700480,211184144605781,1), (149156759,731507763165853,0), (190648080,640575113863031,1),
  (234193799,762339610036678,1), (251884080,454959421100531,0), (271628759,545892070403353,1), (295429799,669531763655428,0), (305771879,1120742888795203,1), (356103527,392740396986793,1),
  (376070159,2126512814105353,0), (426401807,1125036534960193,0), (426883079,1270679120615578,1), (437306159,2033704967724103,0), (443552879,1983855860140828,1), (489888000,1420037279670356,0),
  (498542159,1940897121342853,1), (504788879,1891048013759578,1), (520506000,1327229433289106,1), (551124000,1234421586907856,0), (559778159,1848089274961603,1), (605206199,1615670929001803,0),
  (621195599,1424693005115053,0), (634366080,282454678064906,0), (646516199,1995446528955553,0), (664984080,189646831683656,1), (666442199,1522863082620553,0), (667122599,283156494625678,1),
  (695602080,96838985302406,1), (707752199,1902638682574303,0), (711154080,1206702976788656,0), (727678199,1430055236239303,0), (733063079,806639888709328,1), (741772080,1113895130407406,1),
  (756838080,2055084543946781,1), (794299079,713832042328078,1), (803008080,928279437644906,1), (830224199,1717022989811803,0), (850150199,1244439543476803,0), (864244080,742663744882406,1),
  (886561200,170018708744231,0), (894862080,649855898501156,0), (945193728,1717398171739961,0), (952696199,1531407297049303,0), (971066999,217248192290803,0), (1013932199,1438599450668053,0),
  (1032302999,124440345909553,1), (1082634647,1956078257296018,1), (1132966295,941905290233308,1), (1170083999,987553317255178,0), (1174859759,248906961983353,1), (1198660799,372546655235428,1),
  (1215427680,1713139189946531,1), (1231319999,894745470873928,1), (1236095759,156099115602103,0), (1251404759,1204827779710228,1), (1259896799,279738808854178,0), (1277344080,477351155465531,1),
  (1307962080,384543309084281,0), (1312640759,1112019933328978,1), (1321132799,186930962472928,0), (1336441799,1235659626581053,1), (1338580080,291735462703031,1), (1354132080,1401599454189281,1),
  (1369198080,198927616321781,0), (1373876759,1019212086947728,1), (1397677799,1142851780199803,1), (1399816080,106119769940531,0), (1401773159,1643912012922853,1), (1408019879,1594062905339578,1),
  (1415368080,1215983761426781,0), (1436058720,479028571355681,0), (1437685200,643338725288606,0), (1468303200,550530878907356,0), (1469255879,1501255058958328,0), (1476604080,1030368068664281,0),
  (1526935728,1123427954899961,1), (1527912720,200605032211931,0), (1558530720,107797185830681,1), (1560157200,272107339763606,0), (1580705280,1143593641249406,1), (1585481159,1365488473779103,0),
  (1585662599,1034900050313803,1), (1589148720,14989339449431,1), (1611323280,1050785794868156,0), (1636294079,509654780289328,1), (1646717159,1272680627397853,0), (1652963879,1222831519814578,1),
  (1674697680,321021494227781,0), (1707953159,1179872781016603,1), (1712839079,1465575598016203,1), (1754826120,1561374299819681,0), (1766551680,42597955084031,0), (1769370599,756476511170053,1),
  (1774075079,1372767751634953,0), (1785444120,1468566453438431,0), (1797169680,2093651360109656,1), (1812381480,1584740271048281,0), (1827787680,2000843513728406,1), (1830606599,663668664788803,1),
  (1835311079,1279959905253703,1), (1842999480,1491932424667031,1), (1858405680,1908035667347156,1), (1873617480,1399124578285781,1), (1891162199,1810567406402428,0), (1891842599,570860818407553,0),
  (1920322080,672247632866156,1), (1932472199,46481754949303,1), (1950940080,579439786484906,1), (1952398199,1717759560021178,1), (1953078599,478052972026303,0), (2003410247,1131031234370893,1),
  (2013634199,1624951713639928,1), (2050045200,931043049070481,1), (2054944199,2004727313593678,0), (2074870199,1532143867258678,1), (2109654720,581117202375056,1), (2111281200,745427356307981,0),
  (2136106199,1439336020877428,0), (2141899200,652619509926731,1), (2172517200,559811663545481,0), (2177416199,1819111620831178,1), (2201508720,302693663231306,1), (2203135200,467003817164231,0),
  (2219805000,464116461943481,0), (2232126720,209885816850056,1), (2254301280,1245682272268781,1), (2277107759,722226978527728,0), (2284919280,1152874425887531,0), (2300908799,845866671779803,1),
  (2305950120,2034694316364056,1), (2318258999,319336823310178,1), (2336568120,1941886469982806,0), (2338343759,629419132146478,0), (2348293680,423110125247156,1), (2363505480,2058060287592656,1),
  (2378911680,330302278865906,0), (2379494999,226528976928928,1), (2423380799,660250979017303,0), (2424741480,1872444594830156,0), (2440147680,144686586103406,0), (2455359480,1779636748448906,0),
  (2484616799,567443132636053,1), (2501383680,2102932144747781,0), (2516595480,1594021055686406,1), (2547213480,1501213209305156,0), (2597545128,1399376618140211,0), (2607088799,381827439873553,0),
  (2632739879,1881767229121453,1), (2668324799,289019593492303,1), (2677306079,1075782643214953,1), (2691396720,961629372538181,0), (2722014720,868821526156931,1), (2723641200,1033131680089856,0),
  (2740311000,1030244324869106,1), (2748965159,1746000643942228,0), (2752632720,776013679775681,1), (2754259200,940323833708606,0), (2755211879,1696151536358953,1), (2774807280,1811810135194406,1),
  (2783250720,683205833394431,1), (2799778079,890166950452453,0), (2801547000,844628632106606,0), (2805425280,1719002288813156,1), (2816447879,1603343689977703,1), (2836043280,1626194442431906,0),
  (2862783000,659012939344106,1), (2877683879,1510535843596453,1), (2922250079,704551257689953,1), (2924019000,473397246581606,1), (2932673159,1467577104798478,0), (2932854599,1136988681333178,1),
  (2938919879,1417727997215203,1), (2948928120,85729542357806,1), (2960653680,710814449029031,0), (2978101199,1235158758838678,1), (2979546120,2136782947383431,1), (2993909159,1374769258417228,1),
  (2994090599,1044180834951928,1), (3010164120,2043975101002181,0), (3037101480,16287667205156,0), (3044722079,518935564927453,1), (3071400120,1858359408239681,1), (3098337480,1974533225849531,0),
  (3116562599,858565142189428,0), (3128955480,1881725379468281,1), (3141883199,1429318666029928,0), (3177118199,2005463883803053,1), (3227449847,59822447472643,1), (3238354199,1912656037421803,1),
  (3239034599,672949449426928,0), (3264355199,1243702973267428,1), (3314686847,1516169065448893,1), (3359270999,885464686235803,0), (3383289000,1225140802269731,1), (3420506999,792656839854553,0),
  (3448403280,1913898766213781,1), (3479021280,1821090919832531,0), (3481742999,699848993473303,1), (3532074647,1946797472657893,0), (3536379000,761101570363481,1)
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

private def list_0 : List ℕ := [902055, 902925, 903315, 910875, 911379, 911505, 912219, 912473, 912765, 920955, 921923, 922245, 929775, 1063995, 1071525, 1072029, 1072155, 1080893, 1080975, 1082319]
private def rows_ok_0 : PLift (checkRows orbitTable list_0 [
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,34,85),(18,6,61),(8,147,125),(16,44,34),(20,62,197),(15,76,107),(5,94,34),(6,109,57),(9,179,168),(10,54,48),(19,30,146),(21,145,56),(12,144,121),(11,31,3),(17,3,93),(22,25,112),(24,106,60),(23,0,124),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,87,12),(18,138,29),(8,81,57),(16,4,193),(20,49,183),(15,95,9),(5,126,80),(6,75,37),(9,69,60),(10,185,176),(19,133,71),(21,45,195),(12,43,18),(11,160,134),(17,25,116),(22,166,59),(24,4,184),(23,0,125),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,17,10),(18,21,80),(8,76,54),(16,22,16),(20,164,95),(15,44,70),(5,108,59),(6,0,102),(9,87,82),(10,135,125),(19,91,42),(21,25,155),(12,165,137),(11,164,139),(17,48,142),(22,69,152),(24,89,53),(23,0,126),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,24,18),(18,63,162),(8,10,12),(16,53,56),(20,171,102),(15,39,74),(5,27,33),(6,67,74),(9,190,191),(10,13,14),(19,186,110),(21,95,33),(12,65,69),(11,153,161),(17,154,52),(22,108,2),(24,12,195),(23,0,127),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,59,46),(18,39,124),(8,96,100),(16,88,91),(20,93,29),(13,17,33),(5,92,110),(6,142,4),(9,27,28),(10,42,44),(19,88,41),(21,47,198),(12,109,113),(11,84,90),(17,16,105),(22,154,64),(24,133,94),(23,0,128),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,15,28),(18,68,165),(8,163,169),(16,38,40),(20,128,55),(15,13,61),(5,29,45),(6,79,98),(9,142,144),(10,151,152),(19,34,154),(21,149,61),(12,169,175),(11,22,29),(17,83,183),(22,120,27),(24,110,65),(23,0,129),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,50,85),(18,42,136),(8,179,185),(16,67,72),(20,30,163),(13,24,39),(5,101,124),(6,112,137),(9,107,109),(10,89,92),(19,81,27),(21,105,38),(12,55,64),(11,105,114),(17,185,88),(22,183,92),(24,49,17),(23,0,130),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,23,12),(18,73,0),(8,145,156),(16,136,138),(20,26,158),(14,1,17),(4,3,10),(3,21,26),(9,145,149),(10,108,113),(19,66,7),(21,175,94),(12,125,135),(11,72,81),(17,187,90),(22,145,54),(24,100,59),(23,0,131),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,3,46),(18,82,4),(8,92,99),(16,17,21),(20,27,160),(15,92,17),(5,42,73),(6,121,144),(9,57,64),(10,32,34),(19,97,47),(21,27,163),(12,185,193),(11,150,168),(17,126,29),(22,158,72),(24,93,55),(23,0,132),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,0,63),(18,127,99),(8,182,19),(16,32,48),(20,188,123),(15,66,2),(5,127,58),(6,49,140),(9,111,126),(10,43,52),(19,39,165),(21,150,64),(12,188,30),(11,14,48),(17,164,69),(22,21,139),(24,112,69),(23,0,133),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,7,52),(18,130,106),(8,162,11),(16,130,144),(20,84,24),(14,22,43),(4,29,13),(3,8,37),(9,114,131),(10,11,27),(19,73,19),(21,178,103),(12,150,191),(11,68,104),(17,62,177),(22,46,164),(24,104,63),(23,0,134),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,56,60),(18,95,56),(8,146,193),(16,179,0),(20,139,75),(15,31,85),(5,7,102),(6,78,26),(9,45,58),(10,194,12),(19,53,184),(21,66,26),(12,152,197),(11,51,91),(17,80,188),(22,174,102),(24,61,36),(23,0,135),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,84,85),(18,12,13),(8,39,105),(16,41,69),(20,97,37),(15,23,84),(5,56,57),(6,6,7),(9,121,146),(10,196,22),(19,193,124),(21,100,43),(12,106,171),(11,135,2),(17,110,27),(22,103,34),(24,14,200),(23,0,136),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,4,6),(18,132,19),(8,184,95),(16,112,75),(20,65,51),(15,4,90),(5,10,112),(6,83,36),(9,196,163),(10,186,156),(19,117,105),(21,107,89),(12,97,1),(11,121,34),(17,104,94),(22,42,195),(24,97,91),(23,0,145),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,39,38),(18,57,149),(8,72,8),(16,164,142),(20,18,13),(15,108,89),(5,63,65),(6,8,11),(9,71,50),(10,187,163),(19,70,65),(21,136,123),(12,48,178),(11,6,140),(17,151,138),(22,165,130),(24,39,33),(23,0,146),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,68,63),(18,30,117),(8,155,97),(16,2,174),(20,138,132),(13,7,42),(5,130,136),(6,76,89),(9,115,93),(10,21,195),(19,187,178),(21,67,62),(12,93,26),(11,138,73),(17,15,9),(22,24,189),(24,163,159),(23,0,147),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,30,46),(18,60,158),(8,34,164),(16,152,129),(20,167,162),(15,91,69),(5,68,83),(6,22,38),(9,23,9),(10,118,99),(19,103,98),(21,180,171),(12,147,89),(11,71,11),(17,81,66),(22,184,151),(24,144,138),(23,0,148),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,41,74),(18,116,71),(8,70,35),(16,82,73),(20,64,58),(14,42,36),(4,20,42),(3,39,16),(9,47,31),(10,73,61),(19,190,185),(21,80,73),(12,51,13),(11,75,44),(17,121,115),(22,58,41),(24,80,77),(23,0,149),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,20,71),(18,119,75),(8,90,53),(16,159,148),(20,74,69),(15,54,41),(5,152,81),(6,130,47),(9,34,24),(10,74,62),(19,76,72),(21,137,132),(12,70,33),(11,0,170),(17,31,26),(22,67,48),(24,42,38),(23,0,150),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,44,46),(18,102,55),(8,58,26),(16,172,160),(20,134,131),(13,30,28),(5,84,4),(6,23,105),(9,165,153),(10,160,153),(19,176,172),(21,142,139),(12,59,27),(11,151,123),(17,60,55),(22,144,127),(24,81,78),(23,0,151),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_1 : List ℕ := [1082475, 1082573, 1090929, 1091055, 1091769, 1091925, 1092023, 1092345, 1099875, 1100505, 1101375, 1101795, 1109243, 1109829, 1111215, 1111245, 1118693, 1118775, 1119405, 1120119]
private def rows_ok_1 : PLift (checkRows orbitTable list_1 [
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,72,6),(18,85,45),(8,176,138),(16,110,98),(20,19,17),(15,49,38),(5,37,125),(6,111,45),(9,89,81),(10,143,131),(19,48,44),(21,68,65),(12,71,40),(11,195,171),(17,193,192),(22,26,10),(24,32,30),(23,0,152),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,19,65),(18,123,94),(8,32,4),(16,42,31),(20,133,130),(14,6,4),(4,38,19),(3,38,18),(9,4,195),(10,184,173),(19,160,156),(21,5,2),(12,131,108),(11,116,88),(17,61,59),(22,111,97),(24,139,136),(23,0,153),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,39,38),(18,152,149),(8,191,187),(16,186,185),(20,61,60),(13,1,0),(5,5,1),(6,18,16),(9,54,51),(10,6,5),(19,195,194),(21,70,69),(12,129,126),(11,124,118),(17,180,179),(22,18,15),(24,171,170),(23,0,154),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,89,18),(18,9,7),(8,67,63),(16,140,139),(20,90,89),(15,78,77),(5,99,97),(6,114,107),(9,170,169),(10,104,103),(19,116,115),(21,184,183),(12,195,192),(11,56,55),(17,37,36),(22,181,180),(24,148,147),(23,0,155),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,27,77),(18,160,161),(8,73,74),(16,166,168),(20,1,2),(13,8,9),(5,16,17),(6,147,152),(9,132,134),(10,51,53),(19,182,183),(21,146,147),(12,79,80),(11,142,145),(17,140,141),(22,44,45),(24,82,83),(23,0,1),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,58,42),(18,141,144),(8,190,192),(16,103,104),(20,76,77),(15,97,99),(5,131,133),(6,81,87),(9,62,63),(10,36,37),(19,52,54),(21,71,72),(12,91,94),(11,188,191),(17,75,77),(22,121,122),(24,34,35),(23,0,2),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,4,6),(18,14,19),(8,48,50),(16,36,37),(20,198,0),(14,26,28),(4,23,25),(3,29,31),(9,173,175),(10,70,72),(19,166,167),(21,6,7),(12,157,159),(11,109,110),(17,143,145),(22,5,6),(24,141,142),(23,0,3),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,53,12),(18,146,150),(8,33,36),(16,90,94),(20,46,47),(15,51,53),(5,135,143),(6,146,1),(9,99,101),(10,58,60),(19,129,130),(21,111,112),(12,160,166),(11,93,94),(17,160,161),(22,134,136),(24,101,102),(23,0,4),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,81,46),(18,65,108),(8,118,139),(16,149,157),(20,8,9),(15,40,50),(5,28,96),(6,68,136),(9,186,192),(10,59,65),(19,82,83),(21,140,143),(12,111,133),(11,187,9),(17,5,11),(22,61,76),(24,45,46),(23,0,5),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,75,55),(18,72,113),(8,82,109),(16,135,145),(20,150,155),(15,14,27),(5,38,109),(6,85,2),(9,141,147),(10,7,15),(19,119,123),(21,185,188),(12,21,52),(11,47,76),(17,117,122),(22,85,99),(24,150,151),(23,0,6),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,41,74),(18,32,71),(8,9,40),(16,97,111),(20,140,143),(15,32,47),(5,71,147),(6,50,128),(9,26,39),(10,123,138),(19,56,59),(21,76,82),(12,112,141),(11,181,10),(17,155,163),(22,23,40),(24,37,40),(23,0,7),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,35,52),(18,36,76),(8,49,84),(16,81,101),(20,106,109),(15,98,104),(5,77,150),(6,113,44),(9,72,80),(10,157,166),(19,136,141),(21,114,119),(12,182,19),(11,85,119),(17,35,42),(22,38,52),(24,105,108),(23,0,8),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,83,80),(18,122,31),(8,116,170),(16,66,89),(20,45,52),(14,11,19),(4,12,7),(3,10,6),(9,158,182),(10,158,175),(19,8,16),(21,86,97),(12,116,172),(11,49,106),(17,178,191),(22,146,178),(24,86,90),(23,0,9),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,5,10),(18,105,2),(8,24,87),(16,175,1),(20,186,196),(13,37,6),(5,35,24),(6,106,100),(9,1,13),(10,190,10),(19,9,20),(21,78,87),(12,181,45),(11,101,174),(17,139,150),(22,12,43),(24,175,177),(23,0,10),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,48,10),(18,142,53),(8,18,86),(16,115,124),(20,112,126),(15,28,57),(5,145,142),(6,95,91),(9,17,43),(10,174,197),(19,23,32),(21,49,53),(12,62,122),(11,177,39),(17,57,71),(22,17,51),(24,135,140),(23,0,11),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,16,80),(18,98,3),(8,65,129),(16,77,107),(20,169,178),(15,33,60),(5,12,8),(6,84,77),(9,35,61),(10,45,64),(19,145,151),(21,117,124),(12,2,75),(11,77,141),(17,114,128),(22,128,162),(24,107,114),(23,0,12),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,69,22),(18,10,125),(8,131,20),(16,61,99),(20,105,115),(14,33,0),(4,37,11),(3,3,19),(9,125,156),(10,46,75),(19,13,28),(21,88,106),(12,132,28),(11,45,130),(17,56,74),(22,49,94),(24,87,95),(23,0,13),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,54,18),(18,16,129),(8,143,42),(16,137,170),(20,129,135),(15,25,59),(5,64,119),(6,9,63),(9,118,148),(10,47,77),(19,90,101),(21,144,154),(12,153,49),(11,169,53),(17,167,182),(22,56,105),(24,48,52),(23,0,14),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,45,28),(18,24,139),(8,111,5),(16,125,156),(20,71,83),(15,5,37),(5,72,129),(6,24,80),(9,76,105),(10,191,23),(19,127,142),(21,189,0),(12,68,154),(11,32,122),(17,92,97),(22,78,119),(24,153,156),(23,0,15),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,73,85),(18,164,115),(8,120,15),(16,151,183),(20,180,195),(13,19,32),(5,139,48),(6,55,120),(9,38,74),(10,129,165),(19,197,12),(21,151,161),(12,145,47),(11,115,16),(17,196,13),(22,135,182),(24,88,96),(23,0,16),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_2 : List ℕ := [1120275, 1120665, 1120695, 1128143, 1128225, 1128729, 1128855, 1269975, 1270479, 1271319, 1271865, 1271895, 1280055, 1280925, 1281023, 1281315, 1281345, 1288793, 1288875, 1290219]
private def rows_ok_2 : PLift (checkRows orbitTable list_2 [
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,7,52),(18,153,106),(8,38,133),(16,80,118),(20,66,70),(15,19,58),(5,100,11),(6,145,58),(9,174,5),(10,106,145),(19,61,69),(21,81,96),(12,155,54),(11,163,54),(17,112,131),(22,16,68),(24,43,47),(23,0,17),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,30,46),(18,33,158),(8,34,130),(16,109,129),(20,176,191),(15,82,109),(5,88,149),(6,64,134),(9,197,20),(10,63,94),(19,31,40),(21,51,57),(12,83,177),(11,165,59),(17,137,159),(22,113,159),(24,137,146),(23,0,18),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,2,22),(18,157,109),(8,80,175),(16,74,114),(20,34,39),(15,86,1),(5,104,21),(6,53,124),(9,10,37),(10,139,171),(19,149,164),(21,118,134),(12,29,123),(11,70,175),(17,10,21),(22,31,84),(24,111,119),(23,0,19),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,56,60),(18,74,56),(8,140,68),(16,54,105),(20,168,185),(14,8,25),(4,22,14),(3,40,32),(9,92,139),(10,140,179),(19,22,36),(21,91,110),(12,158,85),(11,37,154),(17,135,162),(22,143,3),(24,92,98),(23,0,20),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,37,55),(18,79,59),(8,159,89),(16,133,177),(20,190,5),(15,75,0),(5,2,128),(6,132,101),(9,85,129),(10,141,182),(19,95,108),(21,148,159),(12,179,101),(11,156,74),(17,45,65),(22,148,13),(24,50,54),(23,0,21),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,67,77),(18,48,37),(8,55,178),(16,162,11),(20,103,120),(13,34,11),(5,69,41),(6,48,33),(9,137,183),(10,172,17),(19,24,38),(21,83,104),(12,25,146),(11,86,13),(17,99,118),(22,9,73),(24,178,190),(23,0,22),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,29,63),(18,86,66),(8,124,51),(16,122,161),(20,137,148),(15,62,96),(5,9,140),(6,148,125),(9,46,84),(10,81,114),(19,135,152),(21,192,3),(12,88,8),(11,23,143),(17,175,197),(22,171,39),(24,154,158),(23,0,23),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,78,1),(18,120,25),(8,2,186),(16,57,52),(20,104,172),(15,55,7),(5,6,134),(6,135,104),(9,29,25),(10,127,120),(19,181,55),(21,176,31),(12,117,105),(11,28,18),(17,84,181),(22,22,114),(24,72,116),(23,0,33),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,15,28),(18,96,165),(8,91,79),(16,92,87),(20,31,96),(13,25,12),(5,76,51),(6,51,40),(9,79,77),(10,161,159),(19,86,158),(21,120,196),(12,164,149),(11,158,147),(17,136,34),(22,83,170),(24,203,21),(23,0,34),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,8,71),(18,104,1),(8,165,157),(16,71,68),(20,165,32),(13,31,14),(5,86,66),(6,30,13),(9,159,155),(10,19,16),(19,78,138),(21,181,36),(12,107,102),(11,185,179),(17,100,12),(22,109,197),(24,122,157),(23,0,35),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,61,28),(18,131,43),(8,85,77),(16,20,18),(20,161,28),(15,103,64),(5,26,15),(6,41,19),(9,106,104),(10,150,147),(19,94,169),(21,74,158),(12,46,39),(11,26,21),(17,54,157),(22,87,175),(24,168,202),(23,0,36),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,31,6),(18,90,166),(8,128,121),(16,190,188),(20,16,78),(15,105,68),(5,44,32),(6,28,14),(9,122,120),(10,28,25),(19,46,96),(21,152,18),(12,187,183),(11,129,126),(17,111,19),(22,193,95),(24,143,180),(23,0,37),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,59,46),(18,11,124),(8,177,0),(16,35,43),(20,121,193),(15,79,56),(5,106,0),(6,118,15),(9,164,171),(10,162,170),(19,35,87),(21,12,63),(12,50,73),(11,79,100),(17,91,195),(22,137,50),(24,189,8),(23,0,38),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,19,65),(18,145,94),(8,103,126),(16,192,5),(20,108,179),(15,100,65),(5,137,39),(6,86,143),(9,53,66),(10,85,91),(19,144,29),(21,121,1),(12,134,167),(11,15,40),(17,107,23),(22,86,191),(24,66,113),(23,0,39),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,64,32),(18,18,134),(8,154,183),(16,134,141),(20,22,91),(14,27,13),(4,26,39),(3,30,1),(9,166,177),(10,122,136),(19,68,131),(21,32,98),(12,7,37),(11,137,167),(17,194,95),(22,160,80),(24,182,2),(23,0,40),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,43,63),(18,27,143),(8,98,123),(16,14,23),(20,23,92),(15,45,8),(5,118,25),(6,5,65),(9,78,83),(10,41,49),(19,100,177),(21,77,167),(12,67,92),(11,19,43),(17,133,38),(22,177,93),(24,172,204),(23,0,41),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,13,42),(18,148,100),(8,137,166),(16,182,191),(20,73,144),(15,52,12),(5,141,43),(6,151,56),(9,91,102),(10,107,117),(19,50,102),(21,153,23),(12,10,41),(11,125,148),(17,8,98),(22,96,4),(24,145,187),(23,0,42),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,66,74),(18,64,49),(8,13,64),(16,165,184),(20,15,86),(14,37,32),(4,30,21),(3,23,9),(9,187,2),(10,109,128),(19,93,173),(21,133,9),(12,140,190),(11,83,136),(17,132,46),(22,7,131),(24,125,164),(23,0,43),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,51,71),(18,69,52),(8,28,83),(16,45,65),(20,33,99),(15,42,11),(5,36,153),(6,70,42),(9,176,194),(10,110,130),(19,192,64),(21,179,40),(12,161,12),(11,7,60),(17,41,152),(22,14,141),(24,79,123),(23,0,44),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,70,46),(18,47,34),(8,3,56),(16,59,78),(20,85,159),(13,26,15),(5,116,90),(6,119,96),(9,95,113),(10,3,24),(19,84,161),(21,186,44),(12,148,5),(11,166,20),(17,73,184),(22,104,28),(24,126,167),(23,0,45),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_3 : List ℕ := [1290375, 1290473, 1290765, 1298955, 1299669, 1299825, 1299923, 1300245, 1307775, 1308405, 1309119, 1309275, 1317143, 1317729, 1318569, 1318725, 1318823, 1319145, 1326593, 1327179]
private def rows_ok_3 : PLift (checkRows orbitTable list_3 [
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,4,6),(18,35,19),(8,117,171),(16,189,9),(20,170,42),(15,34,10),(5,79,50),(6,54,39),(9,21,42),(10,181,2),(19,148,37),(21,122,4),(12,162,20),(11,1,61),(17,6,103),(22,176,110),(24,67,118),(23,0,46),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,49,65),(18,81,62),(8,172,30),(16,128,147),(20,80,156),(14,2,40),(4,6,0),(3,22,14),(9,135,152),(10,26,38),(19,74,143),(21,34,108),(12,34,90),(11,128,189),(17,76,186),(22,63,187),(24,185,7),(23,0,47),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,25,1),(18,88,70),(8,114,167),(16,12,27),(20,81,157),(15,93,71),(5,54,31),(6,126,103),(9,48,67),(10,133,154),(19,104,189),(21,79,173),(12,87,139),(11,5,65),(17,22,124),(22,81,1),(24,174,207),(23,0,48),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,24,18),(18,133,162),(8,10,93),(16,29,56),(20,41,116),(15,67,63),(5,138,23),(6,59,99),(9,100,130),(10,148,177),(19,45,106),(21,16,75),(12,96,176),(11,66,149),(17,50,170),(22,132,82),(24,192,13),(23,0,49),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,57,77),(18,110,128),(8,17,102),(16,50,83),(20,146,25),(13,4,41),(5,52,98),(6,92,138),(9,68,94),(10,87,115),(19,89,171),(21,187,48),(12,173,66),(11,152,42),(17,153,70),(22,194,140),(24,128,173),(23,0,50),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,79,42),(18,97,118),(8,134,21),(16,181,13),(20,35,107),(15,87,73),(5,14,60),(6,25,72),(9,0,19),(10,67,98),(19,159,43),(21,126,8),(12,184,76),(11,197,78),(17,86,2),(22,79,20),(24,71,121),(23,0,51),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,31,6),(18,137,166),(8,188,78),(16,123,154),(20,142,21),(14,23,18),(4,33,2),(3,11,27),(9,103,133),(10,105,142),(19,80,153),(21,35,113),(12,57,136),(11,117,8),(17,156,72),(22,155,107),(24,188,11),(23,0,52),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,76,12),(18,103,121),(8,173,66),(16,171,7),(20,6,72),(15,35,24),(5,19,67),(6,90,139),(9,30,65),(10,96,126),(19,57,120),(21,156,30),(12,58,142),(11,102,196),(17,171,85),(22,91,37),(24,149,193),(23,0,53),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,14,46),(18,22,83),(8,62,174),(16,33,76),(20,153,36),(15,26,22),(5,70,22),(6,12,115),(9,110,150),(10,97,137),(19,4,79),(21,182,46),(12,3,119),(11,194,97),(17,14,120),(22,11,168),(24,84,130),(23,0,54),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,9,55),(18,28,91),(8,23,135),(16,26,63),(20,100,187),(15,6,3),(5,82,30),(6,31,141),(9,73,108),(10,39,78),(19,49,112),(21,20,84),(12,114,32),(11,57,178),(17,130,51),(22,33,188),(24,194,16),(23,0,55),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,40,18),(18,167,58),(8,31,141),(16,46,93),(20,12,88),(13,21,18),(5,146,111),(6,62,20),(9,32,75),(10,188,29),(19,92,180),(21,190,50),(12,196,115),(11,144,64),(17,33,158),(22,98,55),(24,129,176),(23,0,56),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,66,74),(18,156,49),(8,142,69),(16,176,19),(20,94,173),(15,20,18),(5,107,74),(6,149,108),(9,167,7),(10,168,9),(19,163,51),(21,128,10),(12,4,124),(11,190,98),(17,169,89),(22,172,129),(24,73,124),(23,0,57),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,16,80),(18,77,3),(8,60,6),(16,150,6),(20,4,79),(14,9,10),(4,24,28),(3,43,2),(9,86,140),(10,193,40),(19,109,1),(21,138,22),(12,9,151),(11,62,4),(17,190,102),(22,106,77),(24,131,179),(23,0,58),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,33,10),(18,51,154),(8,160,112),(16,62,117),(20,136,20),(13,35,36),(5,78,103),(6,52,82),(9,128,184),(10,30,68),(19,111,5),(21,130,13),(12,78,23),(11,113,63),(17,149,79),(22,163,138),(24,0,41),(23,0,59),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,21,55),(18,54,163),(8,47,194),(16,39,100),(20,68,152),(13,40,43),(5,89,121),(6,34,66),(9,8,52),(10,76,121),(19,99,191),(21,193,52),(12,22,168),(11,133,82),(17,109,39),(22,190,167),(24,132,181),(23,0,60),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,53,12),(18,41,150),(8,158,115),(16,169,24),(20,154,38),(15,72,83),(5,40,87),(6,116,3),(9,136,189),(10,55,102),(19,170,58),(21,131,15),(12,31,180),(11,184,127),(17,47,176),(22,74,47),(24,76,127),(23,0,61),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,90,74),(18,92,26),(8,22,168),(16,121,163),(20,67,149),(14,16,21),(4,43,9),(3,41,5),(9,40,90),(10,93,149),(19,85,175),(21,39,125),(12,100,53),(11,96,52),(17,113,43),(22,153,124),(24,191,15),(23,0,62),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,47,80),(18,46,155),(8,7,152),(16,158,15),(20,125,10),(15,21,30),(5,47,91),(6,29,69),(9,178,18),(10,83,134),(19,63,139),(21,160,37),(12,103,56),(11,87,41),(17,125,53),(22,88,62),(24,152,199),(23,0,63),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,2,22),(18,135,109),(8,75,52),(16,143,10),(20,59,145),(14,31,35),(4,4,32),(3,35,15),(9,55,117),(10,84,144),(19,114,14),(21,141,28),(12,35,6),(11,50,30),(17,67,1),(22,196,186),(24,134,186),(23,0,64),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,14,46),(18,112,83),(8,181,153),(16,55,120),(20,3,82),(13,13,16),(5,13,117),(6,21,127),(9,98,160),(10,112,178),(19,118,18),(21,135,21),(12,99,77),(11,103,80),(17,30,166),(22,66,53),(24,3,44),(23,0,65),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_4 : List ℕ := [1460895, 1468343, 1468929, 1469055, 1470023, 1477793, 1478379, 1478505, 1479219, 1479375, 1479473, 1479765, 1487243, 1487829, 1488669, 1488825, 1488923, 1489215, 1496693]
private def rows_ok_4 : PLift (checkRows orbitTable list_4 [
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,86,32),(18,93,114),(8,41,59),(16,86,96),(20,44,181),(15,106,43),(5,53,95),(6,35,71),(9,119,123),(10,69,82),(19,134,75),(21,191,116),(12,44,60),(11,159,182),(17,168,173),(22,147,157),(24,183,31),(23,0,74),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,49,65),(18,5,62),(8,108,144),(16,70,85),(20,184,122),(14,15,39),(4,5,35),(3,36,17),(9,6,14),(10,71,86),(19,3,128),(21,170,93),(12,170,14),(11,120,173),(17,96,101),(22,70,90),(24,160,19),(23,0,75),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,62,85),(18,159,40),(8,16,61),(16,178,194),(20,117,57),(13,3,22),(5,18,123),(6,27,133),(9,41,56),(10,100,116),(19,6,132),(21,162,85),(12,38,81),(11,180,24),(17,68,78),(22,126,150),(24,24,99),(23,0,76),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,20,71),(18,15,75),(8,90,132),(16,132,148),(20,147,87),(15,81,16),(5,115,61),(6,122,73),(9,157,172),(10,20,33),(19,121,67),(21,41,194),(12,98,138),(11,107,155),(17,129,134),(22,101,117),(24,9,70),(23,0,77),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,26,60),(18,23,87),(8,71,119),(16,30,47),(20,50,194),(14,29,5),(4,27,15),(3,34,20),(9,162,181),(10,180,0),(19,174,107),(21,55,11),(12,63,110),(11,172,17),(17,32,40),(22,118,142),(24,1,64),(23,0,78),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,31,6),(18,67,166),(8,122,1),(16,64,95),(20,43,189),(14,38,14),(4,31,36),(3,25,28),(9,180,3),(10,169,192),(19,10,140),(21,172,102),(12,189,72),(11,111,192),(17,189,0),(22,161,0),(24,161,22),(23,0,79),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,45,28),(18,44,139),(8,29,107),(16,173,3),(20,182,127),(13,20,2),(5,114,132),(6,150,17),(9,12,33),(10,4,31),(19,11,147),(21,164,90),(12,61,127),(11,176,46),(17,148,165),(22,30,71),(24,27,103),(23,0,80),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,5,10),(18,78,2),(8,104,180),(16,127,155),(20,14,151),(15,15,80),(5,49,75),(6,93,110),(9,124,151),(10,101,132),(19,125,77),(21,42,197),(12,118,194),(11,95,183),(17,17,24),(22,192,32),(24,10,75),(23,0,81),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,36,71),(18,50,151),(8,113,189),(16,153,180),(20,113,56),(13,27,10),(5,120,148),(6,123,153),(9,88,116),(10,50,79),(19,196,126),(21,14,157),(12,0,84),(11,193,69),(17,106,123),(22,57,100),(24,162,23),(23,0,82),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,64,32),(18,38,134),(8,27,110),(16,84,116),(20,7,141),(15,36,101),(5,85,113),(6,60,88),(9,16,44),(10,35,56),(19,60,2),(21,165,92),(12,11,95),(11,33,108),(17,44,58),(22,133,173),(24,115,196),(23,0,83),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,11,88),(18,84,8),(8,88,161),(16,28,51),(20,110,53),(14,3,30),(4,8,17),(3,24,33),(9,127,154),(10,66,95),(19,179,113),(21,58,19),(12,86,163),(11,157,38),(17,108,127),(22,19,60),(24,5,68),(23,0,84),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,82,28),(18,89,17),(8,25,106),(16,113,126),(20,111,54),(15,94,46),(5,62,93),(6,129,10),(9,36,70),(10,189,18),(19,26,157),(21,127,54),(12,130,17),(11,36,112),(17,64,82),(22,36,75),(24,205,58),(23,0,85),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,13,42),(18,126,100),(8,136,44),(16,58,102),(20,101,48),(14,12,41),(4,16,40),(3,13,42),(9,143,185),(10,57,90),(19,17,150),(21,174,109),(12,16,120),(11,99,12),(17,63,87),(22,65,115),(24,165,25),(23,0,86),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,29,63),(18,107,66),(8,46,149),(16,167,8),(20,40,192),(13,38,23),(5,46,144),(6,117,61),(9,188,15),(10,88,124),(19,21,155),(21,168,99),(12,82,186),(11,162,67),(17,28,49),(22,123,179),(24,28,109),(23,0,87),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,17,10),(18,111,80),(8,127,37),(16,146,187),(20,177,124),(13,5,29),(5,55,3),(6,94,43),(9,59,96),(10,146,183),(19,0,137),(21,17,166),(12,24,128),(11,186,89),(17,4,18),(22,149,8),(24,166,26),(23,0,88),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,49,65),(18,101,62),(8,45,151),(16,79,119),(20,63,11),(15,88,48),(5,20,122),(6,32,131),(9,193,22),(10,119,164),(19,62,15),(21,169,101),(12,36,143),(11,25,131),(17,119,144),(22,35,89),(24,117,198),(23,0,89),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,86,32),(18,140,114),(8,101,14),(16,25,60),(20,174,118),(14,24,7),(4,34,18),(3,12,0),(9,97,138),(10,167,8),(19,188,122),(21,59,24),(12,104,15),(11,146,58),(17,7,20),(22,116,169),(24,6,74),(23,0,90),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,68,63),(18,147,117),(8,43,148),(16,106,131),(20,175,119),(15,29,102),(5,151,105),(6,97,46),(9,11,49),(10,80,111),(19,33,168),(21,129,60),(12,156,74),(11,27,132),(17,147,172),(22,125,185),(24,206,62),(23,0,91),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,90,74),(18,20,26),(8,150,94),(16,49,108),(20,166,114),(14,34,20),(4,41,1),(3,4,7),(9,112,161),(10,155,1),(19,25,162),(21,177,115),(12,42,174),(11,92,35),(17,146,174),(22,156,29),(24,169,29),(23,0,92),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rows_ok_0.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_1.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_2.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_3.down) (checkRows_sound orbitTable_ok rows_ok_4.down))))

end A249609CertH1

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  A249609CertH1.all_rows
