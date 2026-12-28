import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib.Tactic

/-!
# Shared-orbit binary long-division parity certificate for `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2`

Verifies all 101 column-22 residue rows in `H2` via folded `2^22`-bit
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
  (15239,9360002593,1), (16200,367681196,0), (22799,1110416248,0), (23760,4034164016,1), (30240,1415247716,0), (30359,2943657658,1),
  (31320,7700646836,0), (37800,5081730536,0), (37919,4776899068,1), (38880,1284301901,0), (45360,8748213356,0), (45479,6610140478,0),
  (46440,4950784721,1), (52920,2331868421,1), (53039,8443381888,1), (54000,8617267541,1), (60480,5998351241,1), (60599,193795543,1),
  (61560,2200922606,0), (68040,9664834061,1), (68159,2027036953,0), (69120,5867405426,0), (75719,3860278363,0), (76680,9533888246,0),
  (83160,6914971946,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 238822311268, [
  (12600,208475668018,1), (283500,274595404393,1), (1146600,351568040518,0), (1417500,58401493768,1), (2551500,201493866268,1), (2778300,14540570893,0),
  (4157039,188162264984,1), (4440539,26405669984,0), (4679939,217160936609,0), (5046300,300725315893,1), (5329800,336498409018,1), (6097439,126950527859,0),
  (8725500,62376281893,1), (9009000,98149375018,1), (9600239,100440419234,0), (10633439,53848989734,0), (11277000,25047836893,0), (13324500,123726272518,1),
  (14187600,200698908643,1), (14458500,266818645018,0), (14583539,147377482484,1), (15321600,343791281143,1), (15497039,185051561234,1), (15592500,50624734393,1),
  (15819300,222957722143,0), (16001039,57167073734,0), (16120739,332187848609,1), (16914539,94841152484,0), (16953300,6763811518,0), (17153939,285596419109,1),
  (20820539,181595223734,1), (21734039,219269302484,1), (22017539,57512707484,0), (22238039,91384814984,1), (22357739,7119306734,1), (22641239,204648994859,1),
  (23184000,90372615643,1), (23674439,158057565359,1), (25231500,189051051268,0), (26365500,332143423768,1), (27341039,54056369984,1), (28362600,192922149268,0),
  (28633500,259041885643,1), (29496600,336014521768,0), (29780100,12501331768,1), (30277800,250954055893,1), (33414239,165765197984,0), (33697739,4008602984,1),
  (34730939,316703456609,1), (34775039,323477878109,1), (35014439,154946861609,0), (37642500,118368949393,1), (38397539,212702261234,1), (39311039,250376339984,0),
  (39815039,122491852484,1), (39934739,38226344234,1), (40218239,235756032359,0), (40269600,258246928018,1), (41251439,189164602859,1), (41403600,42053017393,1),
  (41674500,108172753768,0), (42184800,316278834643,1), (43318800,100084924018,0), (44634539,246920002484,0), (44918039,85163407484,1), (45037739,897899234,1),
  (45548039,284594081234,1), (45831539,122837486234,0), (46455239,269973773609,0), (47488439,223382344109,0), (47771939,61625749109,0), (48132000,4828262518,1),
  (49266000,147920635018,1), (49549500,183693728143,0), (51155039,119381148734,0), (51274739,35115640484,1), (52352039,354584915609,0), (52731000,66178253143,0),
  (53581500,173497532518,0), (53865000,209270625643,0), (54091800,22317330268,1), (55225800,165409702768,0), (55862100,70049351143,1), (56359800,308502075268,0),
  (56888039,281483377484,1), (57392039,153598889984,1), (57493800,92308164643,1), (57511739,69333381734,0), (58589039,29516373734,1), (61173000,213245413768,1),
  (61456500,249018506893,0), (62211539,278027039984,1), (62307000,356337786268,0), (62590500,32824596268,0), (63408539,153944523734,0), (63724500,175916968768,1),
  (63912539,26060036234,1), (65488500,238822311268,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 138361845931, [
  (466200,50674563556,0), (1731539,209776217228,0), (2734200,313529030431,1), (2752139,206043372728,0), (3174239,460418228,1), (3306539,306035216603,0),
  (5002200,217097214181,0), (5870639,274478855228,1), (6267539,113344400978,1), (7288139,109611556478,0), (7710239,263314885103,1), (7862400,67541490556,0),
  (8347500,272467740931,0), (10130400,330395957431,1), (10615500,176035924681,0), (10697400,126644861806,0), (12221039,211331569103,0), (12378539,113171584103,1),
  (12883500,79604108431,0), (13324500,200575920931,1), (16058700,16456822306,1), (16650900,322619198056,0), (16757039,114899752853,1), (18911639,266702095853,0),
  (18918900,226187381806,0), (20979000,144583253431,1), (21293039,18467936603,0), (21450539,279594234728,0), (21546000,300118440931,0), (21672000,334681815931,1),
  (23373000,82714812181,0), (23940000,238249999681,0), (25829039,281322403478,1), (25986539,183162418478,1), (26082000,107254808431,0), (26548200,19567526056,0),
  (27271739,72006604478,0), (27983639,73838463353,1), (28380539,271990292228,1), (28405739,227541791978,0), (31084200,185990176681,0), (31651200,341525364181,0),
  (31676400,132866269306,0), (32161500,337792519681,1), (32519639,336692930228,1), (33944400,36434453056,0), (34303500,206797328431,0), (34429500,241360703431,0),
  (34491539,271817475353,0), (36571500,110365512181,1), (37055639,240261113978,1), (37138500,265900699681,0), (38895239,229097143853,0), (38965500,48497070931,1),
  (39027539,175385659103,1), (39872700,81781601056,0), (41988539,341981126603,0), (42013739,297532626353,0), (42140700,344636067931,0), (42146039,243821141603,0),
  (43009139,338248282103,0), (43563539,78953842853,0), (45000900,195080344306,1), (46524539,245549310353,1), (46682039,147389325353,0), (47187000,148039590931,0),
  (47268900,98648528056,1), (47754000,303574778431,0), (47967239,36233511353,0), (48679139,38065370228,0), (49896000,172579587181,0), (50022000,207142962181,0),
  (51060539,149117494103,0), (51085739,104668993853,1), (52290000,110711145931,0), (52478039,343536478478,1), (52503239,299087978228,1), (52630200,347746771681,0),
  (53215139,300919837103,1), (54898200,251314955431,0), (55754039,313811975978,0), (57171539,148944677228,1), (58148039,43353566603,0), (59168639,39620722103,0),
  (60385500,175690290931,1), (60952500,331225478431,1), (61707539,52512860978,0), (62653500,79258474681,0), (62684039,306208033478,0), (62861400,64430786806,1),
  (63220500,234793662181,0), (63686700,147106379806,1), (63704639,302475188978,1), (64101539,141340734728,0), (64126739,96892234478,1), (64259039,43180749728,0),
  (65047500,17390033431,1), (65488500,138361845931,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 45188203831, [
  (582419,90212286203,1), (674100,182197422331,1), (681419,138008496203,1), (721019,85269723578,0), (1392300,163636889956,1), (1451819,353170443203,0),
  (1701000,152507483206,0), (2098919,332427480578,1), (3660300,67205073706,0), (4536000,211610854456,1), (4853819,101203439453,0), (5118419,353066753078,1),
  (6804000,115179038206,0), (8308080,167796345256,0), (9654419,256634936828,0), (9753300,27704073706,0), (9753419,304431146828,0), (9793019,251692374203,1),
  (11163600,185308126081,1), (11170919,139563848078,1), (11210519,86825075453,1), (11472059,315000626903,1), (11881800,166747593706,1), (11941319,354725795078,0),
  (12021300,290558540581,0), (12889559,150133328153,0), (13431600,88876309831,1), (13998600,244411497331,0), (14149800,70315777456,0), (15059819,63874994453,0),
  (15746519,349679542328,0), (17425559,53701511903,0), (17860500,273824929456,1), (18298019,340347431078,0), (19252800,32987332456,0), (19595819,326729461328,0),
  (21277919,54439193078,1), (22794419,296654387453,0), (22834019,243915614828,0), (23333580,337329699631,1), (24131819,230297645078,1), (25206300,228961668706,0),
  (25345800,352772615581,0), (25601580,240897883381,0), (25813919,317293659953,1), (25952519,312351097328,0), (26082000,14081166331,0), (26168580,37146787756,1),
  (27330419,200222571203,1), (28436580,300001254631,0), (28667819,133865828828,1), (28932419,26442859328,1), (29049059,210792051278,0), (30085319,328284813203,0),
  (30349919,220861843703,1), (31299300,189460668706,1), (31866419,103790754953,1), (32167559,279227533778,0), (33468419,289297326203,1), (33567300,93028852456,0),
  (34390080,136689307756,0), (34621319,231852996953,1), (34977600,250632904831,0), (35544600,46881809206,1), (35835300,355883319331,1), (36703559,182795717528,0),
  (37812600,309736276081,1), (38670300,55700407456,1), (39421919,27998211203,1), (40080600,213304459831,1), (40231800,39208739956,1), (41107500,183614520706,0),
  (41708819,126089069453,1), (42355919,105346106828,1), (43375500,87182704456,1), (44623800,251674743706,1), (45334800,1880294956,1), (46244819,29657253203,0),
  (46891800,155242927456,0), (47193059,184351069403,0), (48065519,111710705453,1), (49982580,102471566506,0), (50570100,216415163581,1), (51288300,197854631206,1),
  (51427919,271768757453,0), (53405100,275518534831,1), (53556300,101422814956,0), (54280559,78587141903,0), (54518580,268894217131,0), (55581419,88656934328,0),
  (55824300,4990998706,0), (56700000,149396779456,0), (57097919,330872128703,1), (57137519,278133356078,0), (58816559,341441608778,1), (59358600,112206587956,0),
  (59649300,61921814956,0), (59852819,99648087578,0), (61626600,15774771706,1), (61917300,324776281831,0), (63051419,69573013703,1), (64653419,255079584953,0),
  (65008080,272004920881,0), (65488500,45188203831,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 94641014084, [
  (396000,233684534084,0), (2548980,150868712534,1), (2692681,251594630443,1), (4119300,241046532959,0), (4402800,79289937959,1), (5398200,317742662084,1),
  (6236881,201517237693,1), (6349500,70372587209,0), (6472501,328655156293,0), (6633000,267902275334,0), (7099200,65775658334,0), (7370881,344609610193,1),
  (8504881,128415699568,1), (9922381,307281165193,0), (9994381,150980645818,1), (10923300,311037367334,1), (11056500,253286905334,0), (11128381,294073018318,1),
  (11340000,91530310334,0), (12202200,28447213334,0), (12870000,302120016584,0), (15589980,255077288159,0), (17160300,345255108584,0), (17293500,287504646584,0),
  (17577000,125748051584,1), (18001681,27623960443,1), (18439200,62664954584,0), (20409480,20219155034,1), (20411881,193740478318,1), (21485581,139885802443,0),
  (21545881,336832850818,0), (21781501,104684486293,1), (21901381,216305424568,1), (22903081,318751268068,1), (23258700,187093104584,1), (23397300,20186566709,0),
  (23680800,217716254834,1), (23814000,159965792834,0), (24676200,96882695834,1), (26929980,251966584409,0), (28216800,144614716709,1), (28500300,342144404834,1),
  (31326181,271814204818,0), (33688501,170009265043,0), (34526581,348302953693,1), (34822501,313101637543,0), (34942381,65436292693,1), (35106001,348874730668,1),
  (35660581,132109043068,0), (35944081,167882136193,0), (36004381,5542901443,1), (36076381,208528665193,0), (36240001,132680820043,0), (36684000,8158512209,0),
  (36967500,205688200334,1), (37210381,351621037693,0), (39403980,320402066909,1), (41391000,191072830334,1), (41674500,29316235334,0), (42949681,301365890443,1),
  (43204500,239905941584,1), (44083681,85171979818,0), (44223480,85543933784,1), (44506980,283073621909,0), (45643381,143969218318,1), (45793800,175721754209,0),
  (46077300,13965159209,1), (46433581,54341449318,1), (46494000,153744385334,0), (46717081,90114542443,1), (46777381,287061590818,1), (47013001,54913226293,1),
  (47851081,233206914943,0), (47911500,63533976584,1), (47983381,273853443943,0), (48024000,5047808459,1), (48307500,202577496584,0), (48773700,450879584,1),
  (48985081,17013004318,0), (49117381,57659533318,0), (49281001,341097971293,0), (50460480,119761675034,0), (51668881,20331088318,0), (52447500,349718721584,1),
  (53309700,286635624584,1), (53593200,124879029584,1), (54261000,39265549709,0), (55140181,43177479193,0), (55990681,150496758568,0), (57408181,329362224193,0),
  (58542181,113168313568,1), (58624081,155439321193,1), (58920001,120238005043,1), (59758081,298531693693,0), (60781500,271012979084,1), (60952381,279284831443,0),
  (62026081,225430155568,0), (62086381,63090920818,0), (62158381,266076684568,0), (63501480,223970250659,1), (63654300,45072196709,1), (64709881,228748239568,0),
  (65071800,314148071084,0), (65488500,94641014084,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 150327582749, [
  (22799,637543521787,0), (38880,588341333924,0), (45360,837793111499,0), (61560,932074098299,0), (90839,623794211212,0), (106920,560842712774,1),
  (129600,904575477149,1), (136080,95330340449,0), (152280,189611327249,1), (181440,782795869199,0), (181559,252562825687,0), (197640,877076855999,0),
  (243000,505845470474,1), (249480,755297248049,0), (249599,238813515112,1), (333720,822079613699,0), (340319,926279043862,0), (356400,107115463799,0),
  (379080,450848228174,0), (401760,794580992549,0), (408359,912529733287,1), (424440,79616842649,0), (430920,329068620224,0), (492480,52118221499,1),
  (498960,301569999074,1), (515160,395850985874,1), (537840,739583750249,1), (560520,24619600349,0), (567119,527549037187,0), (583200,368352364724,1),
  (605880,712085129099,1), (628560,1055817893474,0), (635040,246572756774,0), (651240,340853743574,0), (657839,156317651662,1), (696600,1028319272324,1),
  (719280,313355122424,0), (725760,562806899999,1), (725879,142568341087,1), (748440,906539664374,1), (787320,285856501274,1), (816599,830033869837,0),
  (832680,973322030024,1), (855360,258357880124,0), (878040,602090644499,0), (884520,851542422074,1), (884639,816284559262,0), (900720,945823408874,1),
  (923400,230859258974,0), (946080,574592023349,1), (975240,109079651024,0), (975359,445053173737,0), (991440,203360637824,1), (1014120,547093402199,0),
  (1036800,890826166574,1), (1043399,431303863162,0), (1082160,519594781049,0), (1088640,769046558624,1), (1127520,148363395524,0), (1134119,60072477637,0),
  (1156680,741547937474,0), (1172880,835828924274,0), (1179360,26583787574,0), (1195560,120864774374,0), (1202159,46323167062,0), (1218240,464597538749,1),
  (1224720,714049316324,0), (1270080,342817930799,0), (1286280,437098917599,1), (1292879,733788695812,1), (1308960,780831681974,1), (1331640,65867532074,1),
  (1360919,720039385237,0), (1383480,1002784838399,1), (1399680,38368910924,0), (1445040,725834439674,1), (1451639,348807999712,1), (1467720,10870289774,0),
  (1490400,354603054149,0), (1513080,698335818524,1), (1519679,335058689137,1), (1542240,232823446199,1), (1558440,327104432999,0), (1581120,670837197374,0),
  (1603800,1014569961749,1), (1626480,299605811849,0), (1649160,643338576224,0), (1671840,987071340599,0), (1678439,1008774907312,0), (1694520,272107190699,0),
  (1701000,521558968274,0), (1717200,615839955074,1), (1746360,150327582749,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 910785395899, [
  (1265339,176811748187,0), (5103000,56897216524,1), (5216400,780446908774,1), (5953500,94225661524,1), (5994119,711728365037,0), (6504419,722926898537,0),
  (8505000,206210996524,0), (10076519,801316633037,1), (10206000,280867886524,0), (10961039,389583884687,0), (12757500,392853221524,0), (12870900,38544064399,0),
  (13608000,430181666524,0), (15043439,479172152687,0), (15309000,504838556524,1), (16064039,501569219687,1), (18751619,991691702537,1), (19125839,568760420687,0),
  (19261919,1002890236037,0), (20146439,591157487687,0), (21262500,766137671524,0), (21497400,109201478149,0), (23076900,486485404399,1), (23198519,627339416162,1),
  (23814000,878123006524,0), (23854619,25818188162,0), (24228839,680745755687,0), (26872679,492397087487,0), (28179900,710456074399,0), (28917000,24234827149,0),
  (29151900,445157483149,0), (32903939,871120825187,1), (33924539,893517892187,1), (34060619,249788858162,1), (36612119,305781525662,1), (37122419,316980059162,0),
  (38006939,983106160187,1), (39027539,1005503227187,1), (39123000,472176167149,1), (43488900,304509235024,0), (45821700,98936155774,1), (46162019,53414574287,0),
  (47192339,106820913812,1), (48212939,129217980812,1), (48591900,528479905024,1), (51265019,165399909287,0), (53694900,752450575024,1), (54545400,789779020024,1),
  (55867439,297195983312,1), (56003519,731325798662,0), (56133000,140886217774,1), (56888039,319593050312,1), (57490679,86450248112,1), (58797900,976421245024,1),
  (59769900,711122653774,0), (60970439,409181318312,1), (61471019,389370579287,1), (61991039,431578385312,1), (63787500,476842222774,1), (63900900,122533065649,1),
  (64678619,921700868162,0), (66209519,955296468662,0), (68785200,28945321399,1), (68890500,700812892774,1), (69003900,346503735649,0), (69645539,599556387812,0),
  (69781619,1033686203162,0), (71442000,812798227774,0), (73864019,45415621787,0), (73993500,924783562774,1), (74228519,669333916787,0), (74748539,711541722812,0),
  (75258839,722740256312,0), (76545000,1036768897774,0), (76658400,682459740649,1), (77395500,1074097342774,0), (77630400,417161149399,1), (79096500,70895383399,0),
  (79209900,794445075649,0), (79851539,823527057812,0), (80060400,831773520649,1), (80454179,590384255612,1), (83049419,246989224787,1), (84070019,269386291787,1),
  (84094200,700857331399,0), (85050000,332194498399,1), (85284900,753117154399,0), (86751000,406851388399,1), (87506039,991505060312,0), (87642119,347776026287,1),
  (88152419,358974559787,1), (90387900,977087824399,1), (90660179,814354925612,0), (92089019,1061282589287,0), (92609039,25631545937,0), (92745119,459761361287,1),
  (94300200,70939822024,0), (94405500,742807393399,1), (96691439,115219813937,1), (97712039,137616880937,1), (98358419,582945229787,0), (99508500,966778063399,0),
  (100359000,1004106508399,0), (100593900,347170315024,0), (101954700,406895827024,1), (102060000,904549024,0), (102815039,249602215937,1), (103023900,761782686274,1),
  (103417679,16459413737,1), (107918039,361587550937,0), (108013500,262203664024,1), (108248400,683126320024,0), (108520679,128444748737,0), (109609200,742851832024,1),
  (109714500,336860554024,1), (109827900,1060410246274,1), (109949519,375372412412,1), (110678400,19879841899,1), (110979839,428778751937,1), (111115919,862908567287,1),
  (112136519,885305634287,1), (114817500,560831224024,0), (114930900,206522066899,0), (115052519,487357747412,1), (115572539,529565553437,1), (115668000,598159669024,1),
  (115902900,1019082325024,0), (117263700,948987649,0), (118332900,355835846899,1), (119791019,1053283636787,1), (120675539,641550888437,1), (121278179,408408086237,1),
  (123322500,934115674024,1), (124757939,731139156437,1), (125136900,654463406899,1), (125778539,753536223437,1), (126381179,520393421237,1), (130126500,154884384649,0),
  (130881539,865521558437,0), (133433039,921514225937,1), (133528500,304198164649,1), (133943339,932712759437,1), (134079419,288983725412,0), (135229500,378855054649,1),
  (138016019,991291754912,0), (138672119,389770526912,0), (139182419,400969060412,1), (141296400,285845012524,0), (142618439,45228979562,0), (142884000,714811059649,0),
  (147857519,591344129912,0), (148100400,584472572524,1), (148742039,179611381562,1), (148837500,976110174649,1), (150651900,696457907524,1), (151429619,669733864412,1),
  (151502400,733786352524,1), (151803839,246802582562,1), (153940500,122221995274,0), (155641500,196878885274,0), (155876519,305381578037,0), (156906839,358787917562,1),
  (160615019,871307467412,0), (161595000,458178000274,1), (163409400,178525733149,0), (165718019,983292802412,0), (165960900,290511068149,1), (166082519,529352248037,0),
  (166602539,571560054062,1), (166811400,327839513149,1), (167112839,582758587562,1), (170684939,661148322062,0), (170845200,196923323899,1), (170950500,868790895274,0),
  (171705539,683545389062,1), (171914400,551810183149,0), (172035900,249183146899,0), (177411179,562387921862,0), (179360039,851523391562,0), (179455500,164216495899,0),
  (181051200,644864663899,0), (181156500,238873385899,0), (181269900,962423078149,0), (184599119,319779692537,0), (186259500,462844055899,1), (186372900,108534898774,1),
  (187110000,500172500899,1), (187344900,921095156899,1), (188545439,1053096994562,1), (188681519,409367960537,0), (188924400,220520233774,0), (189566039,1075494061562,0),
  (192213000,724143170899,0), (193914000,798800060899,0), (194669039,109620547187,1), (196465500,910785395899,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 2093055294488, [
  (3515400,2980228003988,0), (3701581,1586370967651,1), (7427700,733988826113,1), (17422981,3122747549776,0), (25814700,2140693500488,1), (27133801,622840850101,0),
  (28682640,2648896578563,1), (30917700,194948304863,0), (31499701,670745687851,0), (33785640,703151382938,0), (38888640,1990982735438,0), (39343320,1674585650588,1),
  (39795840,2219930531438,0), (40840081,3085730175151,1), (43803601,2569519256851,1), (43991640,45237539813,1), (44446320,2962417003088,1), (44994301,3170507221351,1),
  (45534841,1575048006001,0), (53143981,1750927196026,0), (58700581,2399819998276,1), (61664101,1883609079976,0), (62854801,2484597044476,0), (66112200,2609743187363,1),
  (74293200,1440785156738,1), (79396200,2728616509238,1), (84499200,782871313613,0), (92040181,3059600263651,0), (92470140,2578905744188,1), (93377340,2807853540188,0),
  (102676140,1920991901063,0), (106513801,2963645421976,0), (112266000,1323156116363,0), (114590700,1909834843613,0), (116436301,426866513851,1), (117369000,2610987468863,1),
  (119693700,3197666196113,1), (120802201,474771351601,0), (128725081,18576277651,0), (134296801,2974532885101,0), (134837341,1379073669751,0), (138080700,1370794322363,0),
  (138662701,3022437722851,0), (140438340,1750214265188,0), (142446481,1554952859776,0), (143183700,2658625674863,1), (145541340,3038045617688,0), (146585581,2566242648901,0),
  (146958840,162200000813,1), (148003081,2203845662026,1), (150966601,1687634743726,1), (151154640,1221083557313,1), (152061840,1450031353313,1), (156257640,2508914909813,0),
  (157164840,2737862705813,0), (161587440,620406663188,1), (163482181,315959556151,1), (168172200,2497757852363,0), (168827101,1001724566851,0), (170017801,1602712531351,0),
  (170950500,3198910477613,1), (181342681,2863625927401,1), (182306581,1194422295151,1), (186687601,315814389976,0), (188418841,2554919687251,1), (192244201,964707192226,0),
  (192326400,2126339824613,0), (196027981,2730798877276,0), (199122840,392392078313,0), (200167081,508512118276,0), (204225840,1680223430813,0), (205643340,2037954362063,0),
  (209328840,2968054783313,0), (210104701,278797015351,0), (213676801,2081760908851,0), (215849340,1380040518938,1), (217063681,1491805573651,0), (223599301,2778558548851,0),
  (226856700,1139935665488,0), (227965201,2826463386601,0), (231959700,2427767017988,1), (237062700,482021822363,0), (241459801,2092648371976,0), (245825701,2140553209726,0),
  (249397801,709940555101,0), (251010900,768517637738,0), (255166081,1321961148901,1), (257807340,2268146439563,0), (259320301,1406738195101,1), (262910340,322401243938,1),
  (267258301,24030378226,1), (268013340,1610232596438,1), (269430840,1967963527688,0), (273026581,636050972026,0), (277180801,720828018226,0), (277721341,2358945351001,1),
  (278956440,1138338837563,1), (281546701,768732855976,0), (285541200,3015690026738,0), (288505681,1981741414276,1), (289469581,312537782026,0), (290644200,1069944831113,1),
  (295581841,1673035174126,1), (299489400,68609293988,0), (304592400,1356440646488,1), (306366181,1295831237401,1), (307330081,2860204153276,0), (309695400,2644271998988,0),
  (311388840,2856069448313,0), (316491840,910324252688,1), (317267701,2630489050351,1), (320839801,1199876395726,0), (322331940,2384175689438,1), (325190581,2174293976401,1),
  (326697840,252410409563,0), (327434940,438430493813,0), (330762301,1896674035726,0), (338700301,513966218851,0), (340420320,50798293088,0), (345523320,1338629645588,1),
  (349328700,2945699192363,0), (353070900,656532302738,0), (354658500,1057190945738,0), (356560801,3061632590101,0), (358173900,1944363655238,1), (365292601,3157442265601,0),
  (366483301,524853681976,1), (368379900,1286449812113,0), (374632981,2338850204776,0), (378772081,116563445776,0), (380189581,2987743007026,0), (381696840,1198064349563,0),
  (385382340,2128164770813,0), (385576200,2392660504238,1), (386119440,2314184855063,0), (386799840,2485895702063,0), (388709701,3120424890976,1), (391222440,368439659438,1),
  (392493481,1652940027901,0), (394001820,638721301838,1), (395668681,1099856901151,1), (396632581,2664229817026,0), (398650140,2242949739188,1), (402744841,791150661001,1),
  (404207820,3214384006838,0), (406570201,2434514714101,1), (410142301,1003902059476,0), (413529181,413946724276,0), (414493081,1978319640151,1), (420605341,105240484126,0),
  (424430701,1748604537226,0), (428002801,317991882601,1), (428214481,281119674151,1), (431389681,2961613095526,0), (433771081,930012476401,1), (437925301,1014789522601,0),
  (438963840,2716087779563,1), (440381340,3073818710813,1), (445484340,1128073515188,1), (445863301,2865658253851,1), (447583320,1226644310588,0), (449906940,2244194020688,1),
  (451631581,244102299526,0), (455009940,298448825063,0), (461821500,2233036963238,0), (469492081,2791768670776,0), (472027500,1575123120113,1), (477130500,2862954472613,1),
  (480645900,516550633988,1), (481795981,1456965691651,0), (484971181,903882564901,0), (490316101,1589647575601,1), (492047341,595176324751,0), (492545340,70434240188,0),
  (499065840,1715996523938,0), (499444801,807927723226,1), (502945200,2910592678613,0), (503488440,2832117029438,1), (506267820,3102398671838,1), (508176601,903737398726,0),
  (508591440,886371833813,1), (510916140,1473050561063,0), (520506000,875214776363,1), (520692181,2765638759276,0), (527768341,2456932519126,0), (535165801,2669683917601,0),
  (538552681,2079728582401,0), (539330400,2392304995238,0), (540934081,48127963276,1), (544433400,446559799613,0), (546320700,922852982363,1), (551423700,2210684334863,1),
  (553026301,1983773740726,1), (558794581,2595794334526,0), (561758101,2079583416226,1), (564497640,2060973569813,1), (569600640,115228374188,1), (575158320,1086662641838,0),
  (579618601,1393673239351,1), (588747301,611953386976,1), (588958981,575081178526,1), (589396500,2093055294488,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 204103107062, [
  (5198461,1843229501899,0), (10248541,2584987180099,0), (18583441,1872947091724,1), (18680760,638004804137,0), (20638800,2094166705562,1), (22718761,1996276126399,1),
  (27783000,2250946174562,1), (34682461,1546157293774,1), (35721000,988000452062,1), (36473101,863159328124,0), (38468941,1330573673599,0), (38499300,2486115378062,1),
  (41304060,2212331972012,1), (54073861,1935306332899,1), (56359800,2878064050562,0), (65300461,118344272524,1), (65685060,1104921437012,1), (66094261,1590329287024,0),
  (69060600,2797496823437,0), (71197261,1352360450149,1), (71865360,2523713417387,0), (79082341,884054369599,1), (83545560,1496870109512,0), (87473941,277156067974,1),
  (89302500,2163846469562,1), (90122760,2205799494137,1), (92346361,1767328330399,0), (92576941,39187231099,1), (97449361,1529359493524,1), (99225000,585164316437,0),
  (103572961,3183942818149,0), (108675961,2945973981274,1), (109700341,2689817896474,0), (110466601,2262976015624,0), (117085500,977112988937,0), (119266560,2280767454512,0),
  (125843760,2989696839137,1), (127617541,345280480099,1), (130849441,3104785776724,1), (132720541,107311643224,0), (135324961,625388983774,1), (135952441,2866816939849,1),
  (137127060,2672716127012,1), (145662300,1604230864937,0), (146948461,2777995978774,0), (148467060,1330447458887,0), (161564760,540017636012,0), (163522800,1996179537437,1),
  (165942961,2431152510649,0), (166327560,1722396131387,0), (166339861,3167145017899,1), (173165580,1595292776162,0), (176223600,1915612310312,1), (178605000,890013283937,0),
  (192114601,1689051173749,0), (194084100,2307560982812,1), (195426961,2134080302524,1), (196465500,1281961956437,1), (197285760,1323914981012,1), (199213441,1918496682349,0),
  (199739941,1508994752974,0), (204215461,2263174508149,0), (206388000,2936856351437,0), (208886580,2379190121162,0), (209715361,2761198178524,0), (214326000,1673910628937,0),
  (214368541,2766963349474,0), (214749360,2425726249262,0), (215146260,1715863653512,1), (217104300,3172025554937,1), (220941961,944236118149,0), (224248500,95228475812,1),
  (239883541,1577119165099,1), (244290060,1790831613887,0), (247665600,249830452187,1), (250470360,3209623594262,0), (252693961,1619258831899,1), (252825300,722346351812,1),
  (253090861,2355251339149,0), (259969500,879125820812,1), (261005101,93260149999,0), (262150560,2182780286387,1), (262468080,321459590537,0), (264317461,538289278774,0),
  (268330860,367995718637,1), (269420461,300320441899,0), (270214261,1772305456399,1), (270685800,1114295024312,0), (273206941,84736821724,0), (277830000,1271074493312,0),
  (278605861,1165407154774,1), (283259041,1171172325724,1), (285768000,8128770812,1), (286191360,759944391137,0), (286588260,50081795387,0), (288362041,933203488849,0),
  (291593941,459132237349,0), (296069461,1213311992524,1), (298189080,1105356935537,1), (304051860,1151893063637,0), (311479441,3150335367349,0), (315732060,125049755762,1),
  (316582441,2912366530474,0), (319107600,1817625142187,0), (321489000,792026115812,1), (321584461,23467808149,1), (327072060,2016357635762,1), (327084361,521491478524,1),
  (333592560,516998428262,0), (342127800,2682089714312,1), (344932560,2408306308262,0), (351453060,908947100762,1), (352092841,2703816063349,1), (354828600,2601522487187,0),
  (354854941,2744388527974,0), (357633360,2327739081137,0), (362793060,2800254980762,0), (364959961,2851097516899,1), (365356861,353513476024,1), (367132500,3230817855812,0),
  (369631080,2673151625537,0), (370010041,359278646974,1), (370459861,115544639149,1), (372689100,2993471159687,0), (375113041,121309810099,0), (377607841,1513971878974,1),
  (378374101,1087129998124,1), (380369941,1554544343599,0), (381686461,1532159126899,0), (387583261,2766175304524,0), (392931000,2359820805812,1), (402853500,781138652687,0),
  (405352080,223472422412,1), (408335461,2445150677524,0), (408962941,1453002085474,0), (410791500,2751769478312,0), (419958961,1364181124399,1), (420983341,1108025039599,0),
  (422895060,2476741790762,1), (423745441,1148597504224,1), (425061961,1126212287524,0), (425855761,2598197302024,0), (426086341,870056202724,0), (426852601,443214321874,1),
  (428848441,910628667349,0), (429472260,3185671175387,0), (430958761,2360228465149,0), (431430300,1408256528687,1), (433850461,1255306493149,1), (434235060,1134473122637,0),
  (449290800,1800205201187,1), (452095560,1526421795137,1), (463334461,958234285024,1), (464358841,702078200224,0), (464373000,694038947687,0), (464796360,1445854568012,0),
  (465125101,275236319374,0), (467120941,742650664849,1), (469956060,1918370467637,0), (472223941,504681827974,0), (474295500,2348933342687,1), (476794080,1791267112412,0),
  (477225961,849359653774,1), (482328961,611390816899,1), (482725861,1347383324149,0), (483053760,1127940644762,0), (487379041,1353148495099,1), (487828861,1109414487274,0),
  (497712600,2503535319062,0), (500914260,1519889317262,1), (502872300,2976051218687,0), (504952261,526468604524,0), (507734341,296131360849,1), (510016500,3132830687687,1),
  (512515080,2575164457412,0), (516125941,2922809607349,0), (517954500,1869884965187,1), (518377860,2621700585512,1), (521228941,2684840770474,0), (523537560,3094216485137,1),
  (527877000,291202812062,0), (530058060,1594857277637,0), (534015601,1913021843749,0), (536635260,2303786662262,1), (537327961,2358050972524,0), (539118601,1675053006874,1),
  (541398060,252588609512,1), (543224761,358490602024,1), (548236080,125485254287,0), (556269541,2990934019474,0), (561372541,2752965182599,1), (563598000,1075100157062,0),
  (564604441,2278893931099,1), (569079961,3033073686274,1), (569154600,837753460937,0), (571536000,3045730982687,0), (572356260,3087684007262,1), (576624841,1933916885224,0),
  (581458500,1467048829562,0), (586600261,3186120310774,0), (587015100,1229702133437,1), (589396500,204103107062,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 12677482735403, [
  (472500,11396909691653,1), (499619,9695225736439,1), (3596339,516745725739,1), (3631619,780319110814,1), (4276739,13606898176114,0), (5335139,7501934686489,1),
  (8505000,3639332989778,0), (8699339,7613816331364,0), (8977500,2358759946028,1), (9355500,1334301511028,0), (9793019,1772426226814,0), (9828000,53728467278,1),
  (10705500,11687686427903,1), (12590219,2652651697939,0), (14690639,8836426595239,0), (17509619,657075990814,1), (18054839,8948308240114,0), (18711000,4003285328528,1),
  (21079800,6924789163778,1), (21945719,3987143606689,0), (22612619,7754146596439,1), (22968839,11630771773864,0), (26365500,11282332103528,0), (26838000,10001759059778,1),
  (27715500,7623551978528,0), (30812339,5672737191364,0), (31700639,13810441891489,1), (34703219,711572557939,1), (35064839,13922323536364,0), (35343000,963609314153,1),
  (35370119,4478575547689,0), (36193500,12670742877278,0), (37071000,10292535796028,0), (37427339,6050169246364,0), (43848000,5937624610403,0), (45081839,9689692633864,0),
  (45549000,1327561652903,0), (47445300,5529638531903,1), (47857619,10910325872689,1), (49561139,3619776406489,1), (49828619,12910138062064,0), (50085000,3046225474778,0),
  (50184839,2774598197614,0), (52755239,3962161199239,0), (52916879,12461802699589,0), (52960619,3995231436439,0), (53203500,8606608427903,1), (54019019,11902432988689,0),
  (54054000,6301576949153,0), (54081000,6228401346653,0), (55950300,10503653828153,1), (56816219,12782658459814,1), (57858239,11059231804864,1), (58916639,4954268315239,0),
  (59540339,4109090106364,1), (61068719,7020079762939,1), (62586000,11202416642903,0), (64019639,12051338920864,1), (64287000,6592353685403,0), (66838619,3871988316439,1),
  (67945500,10689224588528,0), (71941500,13871400460403,0), (71941619,10969058922064,0), (72297839,833519057614,0), (72960300,6439519378778,1), (73432800,5158946335028,1),
  (74661300,1829456421278,1), (76450500,1651074842903,0), (78929219,10841579319814,0), (79971239,9118152664864,1), (80132879,3605629123339,1), (80236800,730859546903,1),
  (80446500,4833250714778,1), (81029639,3013189175239,1), (81087300,12437993110028,0), (81297000,2528219236028,0), (81653339,2168010966364,1), (82315800,9108503196278,0),
  (84385379,11855215468339,0), (84393839,3125070820114,0), (86132639,10110259780864,0), (88951500,9807266011028,0), (89488379,4940121032089,1), (89496839,10222141425739,1),
  (89592300,3399843364403,1), (90590519,4380751321189,1), (90820800,70353450653,0), (91293300,12801945448778,0), (91671300,11777487013778,0), (92728739,5842581616114,0),
  (93387719,5260976792314,1), (94054619,9027979782064,1), (94311000,9294073956653,0), (97186619,113073156439,1), (97380900,974007952403,0), (98097300,8373858660653,0),
  (98245019,8020274708689,0), (98307000,12476249828528,1), (99325800,5044368746903,1), (99798300,3763795703153,0), (102084239,7177073524864,1), (102245879,1664549983339,1),
  (103348019,1105180272439,0), (103666500,11963057774153,1), (103861800,6763032568778,0), (105885900,5948023248653,0), (106498379,9914136328339,1), (106506839,1183991680114,1),
  (106602300,13347873956903,0), (107187239,261979088614,0), (107452800,11042842478153,0), (108245639,8169180640864,1), (108303300,8737810999403,0), (108869339,7324002431989,1),
  (109153800,6432779520653,0), (110397719,10234992088564,0), (110470500,7534970986028,1), (112171500,2924908028528,0), (112366800,11737047865028,0), (112703519,2439672181189,1),
  (115241400,8617007066153,0), (115500719,3319897652314,0), (115957800,2004692732528,0), (116523839,10963525819489,1), (116808300,13711826295653,0), (117186300,12687367860653,1),
  (117658800,11406794816903,0), (118509300,9101763338153,0), (119826000,10203954803528,0), (120676500,7898923324778,1), (121722300,393866640653,0), (124197239,5235994384864,0),
  (124462800,6978708028778,0), (126163800,2368645071278,1), (128331000,1165805057903,1), (128619839,13255077581989,1), (128655119,13518650967064,0), (129181500,12872938621028,1),
  (129713519,7413687477439,0), (130227300,5367881936903,0), (130982339,5382923291989,1), (132117300,245589761903,1), (132510719,8293912948564,0), (133101900,2247841138028,1),
  (135461639,13325172106489,1), (136080000,8188737224153,0), (137881800,12646928711903,1), (138817379,8155033357714,0), (139582800,8036865754403,0), (142323300,609542100653,1),
  (142716719,8475889117939,1), (143173800,12316675663778,0), (143383619,12242892107689,0), (144585000,13162752520403,0), (146386800,3608778966278,0), (147237300,1303747487528,0),
  (147992339,10356938588239,0), (149261400,488738167403,0), (149977800,7888588875653,1), (150732839,11313998441989,1), (150768119,11577571827064,1), (150828300,5583557396903,0),
  (151413239,10391985850489,1), (151826519,5472608337439,0), (152529300,973494439403,0), (154696500,13782819467903,1), (154891800,8582794262528,0), (155835839,4398904005739,1),
  (155871119,4662477390814,0), (156592800,3972731305028,1), (159333300,10557572693153,0), (159467400,852690506153,0), (160930379,6213954217714,1), (160938839,11495974611364,1),
  (161034300,5947509735653,0), (162032519,5654584506814,0), (164247300,11251778080028,0), (165097800,8946746601278,0), (167121900,8131737281153,0), (167838300,1519422947528,0),
  (167972400,5826705802403,0), (168628619,1386906342064,0), (169749119,4539234270814,0), (170105339,8415859448239,0), (171801000,9462570409778,0), (172752300,2213628334403,1),
  (172881119,9636492687064,1), (173526239,8450906710489,1), (175208339,1500765011989,1), (175626900,13105752577403,1), (177940379,11187969513964,1), (177948839,2457824865739,0),
  (177984119,2721398250814,1), (178629239,1535812274239,0), (181839719,11508825274189,0), (183051839,9554895471364,1), (187609619,8360733827689,0), (188433000,6422894395403,0),
  (188811000,5398435960403,1), (190741619,13457992243939,1), (195639239,6509827570489,1), (196465500,12677482735403,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 1093114099474, [
  (256979,7228684601837,0), (1107479,13658509253087,0), (2430479,3420664761212,0), (2696040,5402168574199,1), (3280979,9850489412462,1), (4613760,12456283817374,1),
  (4635479,369755649962,1), (5958479,4144076199962,1), (6589440,9467650995199,0), (7799040,12499239179824,1), (8887979,4494548822462,1), (9117479,6007165553087,0),
  (9329940,10424710848949,1), (14432940,3509616412699,0), (16677479,5555595058712,1), (17527979,11985419709962,1), (18400979,8947348423712,1), (19818479,980836119962,1),
  (19849979,1737946849337,1), (20700479,8167771500587,1), (21104640,3810214085074,0), (21141479,4755156669962,1), (22653479,13072141596212,0), (25393979,8879949842462,0),
  (25519979,11908392759962,0), (30015360,6058810485124,1), (31442940,8483631708949,0), (31829760,3600110241124,0), (32319000,13346176170724,1), (33805440,611477418949,0),
  (33965460,10047458523499,0), (35599979,1964855406212,0), (36238979,13319911618712,1), (36450479,8394680057462,0), (37111979,10281840332462,0), (38529479,2315328028712,1),
  (39379979,8745152679962,1), (39852479,6089648578712,0), (40702979,12519473229962,1), (40828979,1535751105587,0), (41185260,4934602149874,0), (41364479,394468463087,1),
  (41459940,4251000806449,1), (44743860,6784789488874,1), (48240479,7523633631212,0), (52128360,4117731345124,0), (53555940,6542552568949,1), (53942760,1659031101124,0),
  (54432000,11405097030724,0), (55161479,9729171966212,1), (55918440,12682563320824,0), (56011979,2146831575587,1), (56277540,2854502202949,0), (56673479,4033991850587,0),
  (57231360,11214801950749,0), (58689479,10452583404962,0), (59539979,2870243014337,1), (61380540,9951572808574,0), (62698979,4733332367462,1), (69988860,7939230901999,1),
  (70470479,13368695353712,1), (70536960,2525776855999,1), (71109360,13093296693874,0), (71442000,2366947285099,1), (72928440,3644413575199,1), (73431479,464113663712,1),
  (74241360,2176652205124,0), (74722979,3481323484337,1), (75668940,4601473428949,0), (76055760,13730117002999,1), (77683979,4588906836212,1), (78191460,6165300243499,1),
  (78250979,4204734923087,1), (78975479,7606116656837,1), (79344360,9273722810749,0), (80308260,7967538306124,0), (80771940,11698544034574,1), (81180479,4555207545587,1),
  (82260479,12497648927462,1), (83294460,13262370849124,0), (83493540,8010493668574,0), (85874940,4783449598324,1), (87443640,11999141706949,0), (88969860,2902631208874,1),
  (88969979,5616253781837,1), (89181479,691022220587,0), (89820479,12046078433087,0), (89842979,2578182495587,0), (91291979,9380945963087,0), (92101860,5998151761999,1),
  (92142479,1798605572462,1), (92583479,12398155783712,1), (92649960,584697715999,0), (94095479,6702975668087,1), (94788479,9347246672462,0), (95041440,1703334435199,0),
  (95638979,1764906281837,0), (96251040,4734922619824,1), (96799140,13333633615699,0), (98168760,11789037862999,1), (98325360,4237123117624,0), (100144440,8800405040824,1),
  (101457360,7332643670749,1), (102884940,9757464894574,1), (104278979,9255777169337,1), (105606540,6069414528574,1), (106569479,12263358621212,1), (107892479,2025514129337,1),
  (107987940,2842370458324,1), (108531479,13380570341837,0), (108553979,3912674404337,1), (109404479,10342499055587,1), (109659960,5558713012249,0), (110709540,13166485134199,0),
  (110821979,2375986751837,0), (111294479,13732647692462,0), (111703979,9562922132462,1), (112144979,6150307301837,1), (112627260,6208435335499,0), (113809140,4295483870074,0),
  (115335360,9211138413874,0), (119682479,1154467703087,0), (120438360,2296043977624,1), (122139479,4160444426837,0), (124429979,7168025878712,1), (124997940,7816385754574,1),
  (127719540,4128335388574,1), (128115479,11676990964337,0), (129637260,11182450631749,1), (130100940,901291318324,1), (130414979,10897414041212,1), (131669640,8116983426949,1),
  (131706479,13914623861837,0), (131772960,3617633872249,0), (133195860,13032637970749,0), (134140979,12376331481212,0), (134740260,4267356195499,1), (134991479,4793991090587,1),
  (139456440,2235783227074,1), (141025140,9451475335699,0), (141978960,3799610041624,0), (142884000,3640780470724,0), (143991479,920177396837,1), (144370440,4918246760824,1),
  (145314479,4694497946837,1), (145683360,3450485390749,0), (146128140,2536380899449,1), (146826479,13011482873087,1), (147519479,1643588835587,0), (147654360,7452035443249,0),
  (149125979,12231905949962,1), (149692979,11847734036837,1), (149976479,4649565559337,0), (150417479,1236950728712,1), (150543479,4265393646212,1), (150786360,10547555996374,1),
  (151750260,9241371491749,1), (152213940,12972377220199,0), (152622479,12198206659337,0), (152851979,13710823389962,0), (154935540,9284326854199,1), (156466440,7209798523324,0),
  (158828940,13349809275199,1), (160623479,8334021334337,1), (161262479,5676912504962,1), (161284979,10221181609337,0), (161956260,9423347661124,0), (163138140,7510396195699,1),
  (163552979,8684493956837,1), (163584479,9441604686212,1), (164434979,1859264295587,1), (164664360,12426050739499,0), (164875979,12458814506837,1), (166387979,6763634391212,0),
  (166483440,2977167620824,1), (167931479,1825565004962,0), (168241140,595301759449,0), (169254479,5599885554962,0), (169767360,5510956303249,1), (170100000,8796771936349,0),
  (171586440,10074238226449,1), (174352500,3034193239474,1), (177048540,7343247714199,1), (179455500,10131263845099,1), (180184979,2086172852462,1), (180941940,11408730135199,0),
  (182151540,428153277949,0), (183586979,13793306415587,1), (183712979,2809584291212,1), (184437479,6210966024962,1), (184563479,9239408942462,0), (186204960,13929616803499,1),
  (186642479,3160056913712,0), (190354140,12666387661324,0), (191880360,3569877163249,0), (191974979,1215126426212,0), (192213000,6855692796349,1), (193699440,8133159086449,0),
  (194431979,4221103149962,1), (195012360,6665397716374,1), (195282479,10650927801212,0), (196465500,1093114099474,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 20651330865397, [
  (2483579,16619976818561,1), (30618000,11588917630522,1), (46879679,20769033480311,1), (67359600,15847159993897,0), (68890500,6566375355772,1), (98930279,14327077084436,0),
  (101992079,5046292446311,0), (143326379,18476133746186,0), (157682700,23162602002772,0), (159213600,13881817364647,0), (166289879,11924991648686,1), (189831600,4819404129772,1),
  (195376979,12034177350311,1), (228104100,25018758930397,1), (265798379,351307276436,0), (307132679,13781148576311,1), (350576100,13991003066272,0), (353637900,20651330865397,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 5506083983632, [
  (1530900,21447196420882,0), (1911719,20202261479516,1), (4973519,10921476841391,1), (5034960,19261056039457,0), (6565860,9980271401332,1), (7048739,16681629189341,1),
  (20588699,21599838460316,0), (26161380,2162575164982,1), (27692280,18103687602232,1), (30209760,12370225092457,0), (35897699,417812345066,0), (40245660,7578185965582,0),
  (41776560,23519298402832,1), (43307460,14238513764707,0), (61372080,15701602166482,0), (63889560,9968139656707,0), (64433880,22361929965607,1), (64984799,526998046691,0),
  (66951360,16628467455832,1), (71448599,8958560561066,0), (72333119,8519391405641,0), (75394919,24460503842891,1), (77470139,4998759115466,0), (78518160,2555643690832,1),
  (86757599,12998431521191,1), (87948299,19197753024566,1), (91010099,9916968386441,0), (98358419,17909361745391,0), (110667060,9434342893207,1), (113973599,3365826288941,0),
  (122472000,19700225194882,0), (124002900,10419440556757,1), (127445519,18018547447016,0), (132344399,23346809686316,1), (134310960,11824296584332,1), (135841860,2543511946207,1),
  (138808199,6556475125316,0), (141869999,22497587562566,1), (142754519,22058418407141,1), (153226080,13736259537232,0), (160744500,14677682920132,1), (162275400,5396898282007,1),
  (167895299,6665660826941,0), (168779819,6226491671516,1), (183204299,10705531787066,1), (184394999,16904853290441,0), (186905880,11334174101482,0), (190954260,21541824028957,1),
  (194805119,15616462011266,1), (196880339,21376614359216,1), (199459260,808672464832,1), (199942139,12095829721091,1), (200990160,16749784902082,1), (202521060,7469000263957,0),
  (209229599,20095502126816,1), (219054780,18212873303857,0), (220585680,8932088665732,1), (222116580,24873201102982,0), (223103160,3198626155957,0), (223647480,15592416464857,0),
  (224634060,19139738593207,0), (225967439,21485800060841,0), (226164960,9858953955082,0), (228791099,21053909952191,0), (233139060,23628484104457,1), (234669960,14347699466332,0),
  (235254899,4263575391191,0), (236139419,3824406235766,0), (237731760,21008027265457,1), (239201219,19765518673016,0), (241276439,303773945591,0), (250563899,8303446351316,1),
  (251067600,21993124929007,1), (251754599,14502767854691,0), (254816399,5221983216566,1), (255796380,22471115667232,0), (257327280,13190331029107,1), (259844760,7456868519332,0),
  (262164719,13214376575516,1), (267301739,9693744285341,0), (271411560,18605941829707,1), (276589199,17693416691066,0), (277779899,23892738194441,1), (286278300,10310254855132,1),
  (290265239,3142602187841,0), (293524560,5054783083582,1), (295055460,20995895520832,0), (305676299,17802602392691,0), (318427200,17188954057507,0), (319958100,7908169419382,1),
  (328639799,11251460295191,1), (328735260,18593810085082,0), (334661339,7291658849591,0), (337723139,23232771286841,0), (345139499,21490652758691,0), (347010599,6010546617191,1),
  (348201299,12209868120566,1), (353637900,5506083983632,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 14997799221637, [
  (2245320,3067441557412,1), (2818919,19862896143206,1), (5880719,10582111505081,0), (24455639,1359559241156,1), (31906019,19972081844831,1), (34297020,22145476533412,0),
  (35827920,12864691895287,1), (37456020,16606468558912,1), (38986920,7325683920787,0), (47215019,24011952804956,1), (56643300,24715326666262,1), (69507720,10462606459537,1),
  (71038620,1181821821412,1), (72569520,17122934258662,1), (78581459,677755193231,1), (78863339,3586600933031,0), (79568039,10858715282531,0), (81925139,19527713370281,1),
  (88792200,6372128793262,1), (90323100,22313241230512,1), (91854000,13032456592387,0), (96203819,1628883971831,1), (96952259,20658738590606,0), (99265619,17569996409081,1),
  (100086840,11324306949187,0), (104888639,12976571272781,1), (107950439,3695786634656,1), (117840539,8347444145156,0), (120902339,24288556582406,1), (130840920,5360341291537,1),
  (133975739,13085756974406,1), (143865839,17737414484906,0), (146927639,8456629846781,0), (149284739,17125627934531,1), (152064659,4935997556606,0), (160744500,24169398158137,1),
  (162275400,14888613520012,1), (162892620,24438376267537,0), (162989820,12239040493912,1), (164520720,2958255855787,1), (169687019,5887126335206,1), (172039140,3899679238687,0),
  (172248239,10574485837031,0), (175310039,1293701198906,1), (188261939,21886471146656,0), (192650519,24557881313081,1), (193398959,18365838856481,0), (195712319,15277096674956,1),
  (196669620,9836955058162,1), (198103320,12755506193662,1), (198200520,556170420037,1), (198273539,19964456176781,1), (199731420,16497282857287,0), (214287239,6054544411031,1),
  (219424259,2533912120856,0), (227151540,22897991321437,1), (231783120,10353420757912,0), (233314020,1072636119787,1), (233411220,14095197421537,0), (237046619,3485040899456,1),
  (240312539,15444514750781,1), (242387759,21204667098731,0), (242669639,24113512838531,0), (243374339,6163730112656,0), (245449559,11923882460606,0), (251067600,6262943091637,0),
  (259300440,4554793448437,1), (262362240,11215121247562,0), (263893140,1934336609437,1), (265462920,7951335322162,0), (266993820,23892447759412,1), (271474859,21313852800356,1),
  (281685600,22422426932137,0), (283216500,13141642294012,0), (286278300,19801970093137,0), (286783859,131826685106,1), (297572940,24754148249062,0), (304406219,1082955463706,0),
  (307468019,17024067900956,0), (307672139,13042429315031,1), (319958100,17399884657387,1), (325265220,12129854792287,1), (331252740,22352062813312,1), (332783640,13071278175187,1),
  (339116339,21820613104406,1), (353637900,14997799221637,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 15157779151204, [
  (1773781,32324368005308,1), (1822500,40296487120579,1), (7824600,1461039469579,1), (9477000,11362276189954,1), (12172561,28938802471958,0), (15309000,41362347541204,1),
  (17860500,17705445522454,0), (23133600,27665607859579,0), (24737281,26865082924058,1), (25515000,30807729717454,1), (27481561,39311444126333,0), (30399300,35965454289454,0),
  (30618000,25530420805579,1), (33169500,1873518786829,0), (38272500,38632705000579,1), (40095000,21734917844329,0), (42790561,7647590655083,1), (56133000,41180371371829,1),
  (63009781,31778439497183,1), (64053061,33730841598833,0), (68890500,6968851529329,1), (70713000,32107559498704,0), (79362061,2066988127583,1), (81063061,12560947228208,1),
  (86751000,9516517900579,0), (88717561,38765515618208,1), (91635300,14674242472579,0), (99508500,17341493183704,0), (99629881,16889322629558,1), (99678600,32578964432704,0),
  (109980061,22812271436333,0), (114598800,11944599931954,0), (114817500,1509566448079,0), (122472000,14611850643079,1), (129907800,38149168321954,1), (130247881,37634605938308,0),
  (133113661,5791433727458,0), (140598061,1521059619458,1), (145605600,27119679351454,0), (148422661,16164075381833,0), (150293761,15096481854833,1), (153260100,40221963546454,0),
  (155907061,11893701273833,1), (157948261,41301050244833,0), (160306981,18300071218808,0), (160744500,38086776492454,0), (160865881,16343394121433,0), (160914600,11287752615829,0),
  (163466100,29667345722704,1), (163731661,26536717036208,1), (165602761,25469123509208,1), (168520381,511467385808,0), (168569100,24390036810829,1), (176223600,37492321005829,0),
  (178775100,13835418987079,0), (180911761,35841765163583,1), (183878100,8558110075204,0), (186695161,21077431954958,0), (187129321,5179762717508,1), (190924981,39045354527558,0),
  (191532600,21660394270204,0), (194084100,40039987377079,0), (194349661,5245505219333,0), (199138381,21256750694558,1), (199187100,34762678465204,1), (202438321,15552404371883,0),
  (204362881,8449094583308,1), (213888481,33586069446308,0), (214447381,31629392348933,1), (221542981,17754142710683,0), (225401821,10093119290633,0), (229197481,1922215975058,1),
  (232356600,21478418100829,1), (234980881,29194377892058,1), (240011100,34580702295829,1), (242635381,13362451156433,0), (245114100,29303393383954,1), (252160981,38499426019433,1),
  (254421000,10270419173704,1), (255320100,18748775560204,1), (257944381,23735092810808,0), (260423100,13471466648329,0), (262075500,23372703368704,1), (262804500,16613588506204,1),
  (262974600,31851059755204,1), (269681281,24681368891558,0), (270629100,2916848824579,1), (273253381,34107734465183,0), (275732100,39676035038329,1), (277384500,7540776633079,0),
  (278113500,781661770579,1), (278283600,16019133019579,1), (283386600,10741824107704,0), (285039000,20643060828079,0), (286637821,9547190782508,0), (290871000,8606637053704,0),
  (291041100,23844108302704,0), (292693500,33745345023079,0), (298695600,36946392497704,1), (306180000,34811205443704,1), (307953781,29594725464683,0), (308901600,26391774673954,1),
  (310698061,4591541333,0), (315608281,13762798729058,1), (316556100,39494058868954,0), (318352561,26209159931333,0), (321489000,18979278708079,1), (326007061,10377233195708,1),
  (330917281,24135440383433,1), (331960561,26087842485083,0), (333661561,36581801585708,1), (336579300,13582385456329,1), (341316061,20749874850083,1), (344233800,26684669651329,1),
  (347174100,7830205397704,1), (348970561,4917948114458,1), (351888300,39786953846329,0), (352107000,29351920362454,1), (356625061,31122516504458,1), (359542800,10852742915704,1),
  (359931600,15655180680829,0), (362313000,18797302538704,1), (362578561,4796630668208,1), (364279561,15290589768833,0), (367416000,13519993626829,0), (372274261,18372052903583,0),
  (377887561,15169272322583,1), (385542061,41373840712583,0), (385712161,29812288084958,1), (390379500,10790351086204,0), (400851061,9709987241333,0), (402892261,39117336212333,0),
  (405688500,36994919476204,1), (410206561,4372019606333,1), (413124300,18495742029454,0), (421167600,36400463989579,1), (428652000,34265276935579,0), (428822100,7466253058954,1),
  (441164761,1994197659833,1), (443961000,18433350199954,1), (446778061,40827912204458,0), (446948161,29266359576833,1), (448819261,28198766049833,1), (451615500,31535634394954,1),
  (454602661,13434432841208,0), (456473761,12366839314208,1), (456961381,32469948940808,0), (462087061,9164058733208,0), (462257161,39639001231208,1), (466924500,15703707659329,0),
  (467045881,13613751580808,1), (467094600,30941178908329,0), (469911661,23807074495583,1), (472270381,806095469558,0), (474141481,41774997068183,1), (474700381,39818319970808,1),
  (477396061,19536700387583,0), (482233500,41908276049329,0), (482354881,23986393235183,0), (482403600,15109252172704,1), (484955100,33488845279579,1), (485220661,34179716149958,0),
  (487091761,33112122622958,1), (493309321,2450120176883,1), (497542500,26076349313704,1), (497663881,34359034889558,0), (497712600,41313820562704,0), (500264100,17656918543954,0),
  (500529661,2515862678708,1), (505318381,18527108153933,1), (510542881,5719452042683,0), (522279781,6665728123433,0), (530882100,28029560198329,1), (537588781,17038369777808,0),
  (538536600,41131844393329,0), (541160881,26464735351433,0), (545292000,3719277076204,0), (546890821,17736118404383,1), (551294100,6920324550829,0), (552897781,27411011432183,0),
  (553845600,25299917657704,1), (554545321,1904191668758,1), (556469881,36837377005808,1), (558340981,35769783478808,0), (558948600,20022608745829,0), (560601000,29923845466204,1),
  (561500100,38402201852704,1), (562199821,28108760058758,0), (568206781,37783653086558,0), (569154600,9467990922079,0), (569854321,12276833323133,1), (571778881,5173523534558,0),
  (573649981,4105930007558,1), (575861281,21951726350933,0), (576809100,22570275117079,1), (581912100,17292966205204,0), (584293500,20435088063079,1), (589396500,15157779151204,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 320119253483, [
  (3696721,4323915107416,1), (13203000,25435274751608,1), (13902721,43826742028666,0), (17528281,42363120363391,1), (26547361,47302648324066,1), (35240400,41005487611733,0),
  (37017000,53198305720358,0), (49328881,885529824391,1), (73661281,39745463157766,0), (79671481,16588451231641,0), (80412361,42014451949066,1), (83867281,24277488760891,1),
  (86751000,30780130373483,1), (90618361,26546477552191,1), (92886361,29217016721566,1), (94462200,4169926214483,1), (95255881,13735847015641,1), (96476400,49572365739233,0),
  (105461881,53238673936891,1), (108701881,17788871808766,0), (116888400,34104391342358,0), (125960400,2798268802358,1), (129362400,46029274167983,1), (129794281,37127805952141,0),
  (136545361,39396794743441,0), (141269400,4939988334233,1), (146751361,23928820346566,1), (149019361,26599359515941,0), (151388881,11118189810016,1), (164834881,15171214603141,1),
  (169695000,35112674117858,1), (176110200,52239631263233,0), (183227400,25061575541108,1), (190107000,19644699720983,1), (198536400,27203295072983,0), (202143481,50855963741641,0),
  (220967881,12553557397516,1), (229419961,3082750236316,0), (239841000,52197325692233,0), (245976361,17080606040941,1), (249566400,16018759739858,0), (256522561,54235473771691,1),
  (273947400,41825158049858,1), (275346961,15933067427566,1), (282452400,12475668168608,1), (284229000,24668486277233,0), (285552961,465093030691,1), (289332000,7058792348483,1),
  (301077000,5793402501608,1), (302109361,14462948835316,0), (314684881,38484606050641,0), (315905400,6975943938608,0), (317924881,3034803922516,1), (328130881,42537630843766,0),
  (329200200,18686025263858,1), (336317400,46478770859858,1), (341685961,52818237143191,0), (343688400,21042546296108,0), (349223281,6905763669016,0), (355595400,34924061780483,0),
  (355974361,9174752460316,1), (358242361,11845291629691,0), (360698400,17314367851733,0), (374057881,417146716891,1), (380619000,21865742198483,1), (387828000,36253413621608,0),
  (390436200,27252903391358,0), (405356281,4288106463391,1), (411366481,36101895855391,0), (412862400,2216567201108,0), (417965400,39577674590483,1), (430439400,51502557416108,1),
  (432348721,14318606256166,0), (438642961,43299483668191,1), (442554721,53821433177416,1), (449064000,44820291749108,0), (455199361,2326538154691,0), (456775200,18210087590108,0),
  (462267000,14964645929108,1), (475951561,24013431488566,0), (479201400,48144552717983,1), (494775961,40681826462566,1), (509064361,52009143097816,0), (511332361,54679682267191,0),
  (512519281,34272179909641,0), (519270361,36541168700941,1), (521538361,39211707870316,0), (521878561,36863748679816,0), (528606000,5921830127858,1), (537353881,27783562957516,0),
  (544614721,9083291844916,0), (550643400,21492042987983,1), (552420000,33684861096608,0), (563117400,33416925813608,0), (564456481,23965485174766,0), (564894000,45609743922233,0),
  (565952400,23633762519858,0), (574662481,8497510777891,1), (575024400,47298441297983,1), (575403361,33923511495316,0), (577671361,36594050664691,0), (580040881,21112880958766,0),
  (588217561,18778117077316,0), (611879400,30058921115483,1), (614579281,44504839895266,0), (615357000,36381841247858,1), (618759000,24642045295358,0), (620589481,21347827969141,1),
  (621330361,46773828686566,0), (627188400,32200640647358,1), (632291400,14590946718608,0), (644765400,26515829544233,0), (656672400,40397345028608,0), (676722481,18730170763516,0),
  (685174561,9259363602316,1), (695380561,48762190523566,0), (697704721,51917682482416,0), (698630400,5548130917358,0), (703998961,25927758576316,1), (705510000,131255097233,0),
  (711104400,17473013742983,1), (714204961,10459784179441,0), (717984000,12056137922858,1), (723011400,31354529227358,0), (741307561,6641706396691,1), (750141000,50293574997233,0),
  (760131961,23310101370691,0), (764043721,33832050879916,0), (764969400,51476116434233,1), (766746000,8698133224733,1), (767669281,32368429214641,1), (777875281,16900454817766,1),
  (780278400,53617835966108,1), (784626361,19169443609066,1), (797440561,4024049191066,0), (797855400,47933024862983,0), (802709881,10411837865641,1), (824580000,29004807304733,1),
  (829683000,11395113375983,1), (829812481,6593760082891,1), (830553361,32019760800316,1), (833085000,54626118741608,1), (840759361,16551786403441,1), (844603200,54143381958233,1),
  (853497000,39158144344733,1), (865971000,51083027170358,1), (867029400,29107045767983,0), (870998400,15410617156733,1), (876101400,52771724546108,0), (882819000,32207943394733,0),
  (911331000,4494017106608,1), (911735881,40626325582516,0), (912956400,35532204363608,1), (914975881,5176523454391,1), (916434000,41855124495983,1), (919836000,30115328543483,0),
  (923427961,50676517611316,1), (933368400,20064229966733,0), (937337400,6367801355483,0), (939984361,9703572097816,0), (947619000,44181930900983,0), (950530561,46858439828566,1),
  (952722000,26572236972233,0), (960736561,31390465431691,0), (964467000,25306847125358,0), (972178200,53667444284483,0), (979560961,48058860405691,0), (994604400,28631108094233,0),
  (1006323361,46588741813441,1), (1008692881,31107572107516,1), (1013958000,35139115099733,0), (1018898881,15639597710641,1), (1022138881,35160596900641,0), (1029399721,16460325788041,1),
  (1030806000,16264031324108,0), (1033025281,14996704122766,1), (1044009000,41379186822233,0), (1052250361,4468257686566,0), (1053826200,46766348015108,1), (1058929200,29156654086358,1),
  (1059447481,15874544721016,1), (1060188361,41300545438441,1), (1060943400,19588292292983,0), (1064825881,28489914901891,0), (1067823000,14171416472858,0), (1078271881,32542939695016,0),
  (1081355400,4120317896108,1), (1090427400,27784996674233,0), (1098932400,53406308111108,1), (1099364281,51881873838391,0), (1106115361,54150862629691,0), (1117557000,46724042444108,1),
  (1120958881,25872257696266,1), (1125657000,34478090552858,1), (1130760000,16868396624108,0), (1136562721,46444399234291,1), (1142591400,12687196023608,0), (1142856961,20454475328191,1),
  (1160168400,7002384920483,0), (1161945000,19195203029108,0), (1172075400,20883900404858,1), (1178793000,320119253483,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 34266299456702, [
  (1263481,78433082706604,1), (1943881,53065604695729,0), (2546521,41940448253329,1), (3159000,17914440808577,0), (3402000,10548738714827,1), (3644881,29348043953854,1),
  (4665481,30997961222854,0), (4860000,45756794722952,1), (5103000,38391092629202,0), (6026281,59665273771729,0), (6366481,7280400480979,0), (6804000,66233446543577,0),
  (8262000,22039233981077,1), (9963000,49881587895452,0), (10206000,42515885801702,0), (11664000,77723941809827,1), (11907000,70358239716077,1), (13608000,18798325059827,0),
  (15309000,46640678974202,0), (17010000,74483032888577,1), (20168881,59842050621979,0), (20412000,50765472146702,1), (21869881,36124489880104,0), (22113000,78607826061077,1),
  (22378561,71984656046929,0), (23399161,73634573315929,0), (23571000,34413613498577,1), (23814000,27047911404827,1), (24079561,48267095305054,1), (25100161,49917012574054,1),
  (25271881,68091636966979,1), (25515000,54890265319202,0), (26460961,78584325122929,1), (26972881,44374076225104,0), (28161961,54866764381054,0), (28502161,2481891090304,0),
  (28917000,31172704577327,0), (29182561,56516681650054,0), (30203161,58166598919054,0), (30618000,59015058491702,0), (30883561,32799120908179,0), (32076000,14820845929202,0),
  (32319000,7455143835452,1), (33264961,63116350726054,1), (34965961,39398789984179,0), (35283481,1093210722229,1), (35721000,63139851664202,0), (36644281,29760523271104,1),
  (36666961,15681229242304,0), (37178881,60873248915104,0), (38367961,71365937071054,0), (38880000,46787993016077,1), (39123000,39422290922327,1), (39365881,7692879798229,0),
  (39388561,73015854340054,0), (40068961,47648376329179,0), (40409161,74665771609054,0), (40824000,67264644836702,0), (41066881,63377587626979,1), (41747281,38010109616104,1),
  (41769961,23930815587304,1), (42282000,23070432274202,1), (42525000,15704730180452,0), (42767881,39660026885104,1), (43448281,14292548874229,1), (43470961,213254845429,0),
  (43788481,41309944154104,1), (44226000,43547084094827,1), (45071521,4817309700829,0), (45149281,69977256702979,1), (45927000,71389438009202,1), (47385000,27195225446702,0),
  (47628000,19829523352952,0), (49329000,47671877267327,1), (50174521,13066896045829,0), (51030000,75514231181702,0), (51272881,474491746354,0), (52731000,23954316525452,0),
  (53576521,45034043132704,1), (57834000,28079109697952,1), (59292000,63287165706077,1), (61236000,4361548956077,0), (62937000,32203902870452,0), (64394881,78403619898229,1),
  (64638000,60046256784827,1), (65583961,9494039483554,0), (66095881,54686059156354,0), (66096000,15852044222327,1), (66339000,8486342128577,0), (67796881,30968498414479,0),
  (68305561,66828664581304,0), (69741000,64171049957327,0), (70686961,17743625828554,0), (71027161,44761021108429,1), (71442000,12611135301077,0), (71707561,19393543097554,0),
  (72728161,21043460366554,0), (74066281,63790066944229,0), (75789961,25993212173554,0), (76301881,71185231846354,0), (76810561,27643129442554,1), (77490961,2275651431679,1),
  (79191961,57960359260429,0), (79532161,5575485969679,1), (79947000,72420636302327,0), (80189881,73689570558229,1), (80892961,34242798518554,0), (81210481,75339487827229,1),
  (82593961,10525237776679,1), (82911481,51621927085354,1), (83106000,56068777654202,1), (83349000,48703075560452,1), (84294961,66209945605429,1), (85292881,2536888332604,1),
  (85995961,42492384863554,1), (86313481,4186805601604,1), (86751000,24985514818577,0), (87596521,47096439718954,0), (88452000,52827868732952,1), (90153000,1267954076702,1),
  (91076281,64821265237354,1), (91854000,29110307991077,1), (93312000,64318363999202,1), (93555000,56952661905452,0), (95013000,12758449342952,1), (95256000,5392747249202,0),
  (96519481,20685978291604,0), (96714000,40600803257327,1), (97199881,74720768851354,0), (97802521,63595612408954,1), (99503521,39878051667079,1), (100116000,16883242515452,1),
  (100359000,9517540421702,1), (102060000,37359894336077,0), (105462000,13642333594202,0), (111510961,4338048017929,1), (112266000,45609480681077,1), (112531561,5987965286929,1),
  (113211961,60022755846679,0), (113723881,25812506948854,1), (113724000,1415268118577,1), (114232561,61672673115679,0), (115253161,63322590384679,0), (115424881,2094946206979,1),
  (115668000,21891919939202,1), (115933561,37955112373804,0), (116954161,39605029642804,0), (117126000,57099975947327,1), (117369000,49734273853577,0), (117634561,14237551631929,0),
  (118314961,68272342191679,0), (119070000,77576627767952,1), (120015961,44554781449804,0), (120771000,26016713111702,0), (121694281,34916514736729,1), (122229000,61224769119827,1),
  (123395281,11198953994854,0), (123417961,76521928536679,0), (124173000,2299152369827,1), (124415881,12848871263854,0), (125096281,66883661823604,1), (125118961,52804367794804,1),
  (125874000,30141506284202,0), (126116881,68533579092604,1), (126797281,43166101081729,0), (126819961,29086807052929,0), (127575000,57983860198577,1), (128420521,33690861908329,0),
  (129276000,6423945542327,0), (130121521,9973301166454,1), (130199281,75133248168604,0), (130977000,34266299456702,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 106860384599207, [
  (2148001,58943604155914,0), (7654500,113957455204832,0), (17082781,67020919727239,0), (17549341,108721538837389,1), (24090901,57596980502539,1), (40512841,25194477094264,0),
  (56484540,104116992748007,0), (63476341,67776900728014,1), (64139040,111214063353632,0), (70017901,16652342393164,0), (83796001,42201796573414,0), (84199500,58818675884207,1),
  (86439841,110359324361764,0), (106759501,84784220207164,1), (108936781,111241128885364,1), (129723001,1257158464039,0), (133029540,48978213427382,1), (152686501,43839582097789,0),
  (160744500,3679896563582,0), (175650001,86422005731539,1), (198613501,2894943988414,0), (202090140,912241223132,1), (221577001,45477367622164,0), (224883540,8033575318007,0),
  (244540501,88059791255914,1), (247184341,30107833667389,0), (265462801,42784120315414,0), (280907881,9771216841864,0), (293774040,71907210768632,0), (326834881,94936064109364,1),
  (345059881,68679502528114,1), (346493700,91829153008832,1), (354415500,49130611247957,0), (357316801,87004329473539,1), (362834640,23841238564382,1), (370319040,16768431448007,0),
  (372761881,53991425999989,1), (380280301,3477267730414,1), (390986881,27734864418739,1), (395725381,96573849633739,1), (403243801,46059691364164,0), (431725140,87714874015007,1),
  (438615000,1088902532957,1), (439379640,94811944620632,0), (440121481,52790383282114,0), (446864040,87739137504257,1), (454518540,94836208109882,0), (482840881,71955073576864,1),
  (487579381,14684573414989,1), (505804381,114537497210614,1), (507505500,64962537983582,1), (515160000,72059608589207,1), (515924640,39673165300007,0), (518061301,6752838779164,0),
  (530308501,29463464717164,0), (531063540,39697428789257,0), (554938981,13483530697114,1), (576128700,52522300423832,1), (576235501,114628311984664,0), (583783200,59619371029457,0),
  (584815140,103546800750632,0), (591705000,16920829268582,0), (597658381,32648220991864,1), (600124140,117740941961882,1), (607608540,110668134845507,0), (609915301,50973047937289,0),
  (622162501,73683673875289,1), (623829481,15121316221489,0), (637097281,81760989446614,1), (645030540,75304099263632,0), (652673700,123493006480082,1), (660328200,4480591708832,1),
  (660595500,80794464719207,0), (669756481,100286163488989,1), (671906340,44174042555882,1), (675904500,94988605930457,1), (683024281,40816351337239,0), (684153540,55529355524882,0),
  (689512381,76868430149989,1), (691808040,62626426130507,0), (692719981,16759101745864,1), (713921040,13068249337382,0), (721575540,20165319943007,0), (729218700,68354227159457,0),
  (735959401,116557259380039,0), (738646981,101923949013364,1), (744527700,82548368370707,0), (748451340,115144748612132,1), (752449500,39849826609832,1), (753214140,7463383320632,1),
  (754903800,64144511774582,1), (759943501,76959244924039,0), (781886401,75612621270664,1), (784573981,60979310903989,1), (790466040,84038955393632,1), (805763700,13215447838832,1),
  (805775040,98233096604882,1), (805870501,36014606814664,1), (823794300,1908661848332,0), (827813401,34667983161289,0), (828834001,78597030448414,0), (829759140,78434089376882,0),
  (830500981,20034672794614,1), (832650840,67103039897132,1), (850776901,77250406795039,1), (867198841,44847903386764,0), (873740401,119832830428789,0), (874665540,35997246678632,1),
  (874761001,37652392339039,1), (882320040,43094317284257,0), (889963200,91283224500707,1), (896703901,36305768685664,0), (905539500,55681753345457,1), (907993800,79976438510207,0),
  (910482001,61855222865914,1), (915648300,87073509115832,0), (933445501,104437646499664,1), (935622781,4785069800989,1), (943556040,99870882129257,0), (958865040,114065023340507,1),
  (963067320,55773954604607,1), (966615001,81872601497164,1), (985740840,82934966632757,1), (989739000,7640044630457,0), (992193300,31934729795207,0), (1027755540,51829173414257,0),
  (1031957820,119647590055232,1), (1039612320,635175283982,1), (1048263001,65130793914664,0), (1050707700,114212221841957,0), (1050906841,7178836326139,0), (1054631340,20699116706507,1),
  (1061083800,95808365245832,1), (1062285840,27796187312132,1), (1067048640,46224307397507,0), (1069940340,34893257917757,1), (1080411901,124746187001914,1), (1094190001,24186155805289,1),
  (1104300540,122799879470507,0), (1108502820,64508810734607,0), (1119797341,8816621850514,1), (1127252700,59073442521332,1), (1138830840,98766893368382,0), (1140117001,109351003072789,1),
  (1142829000,23471971366082,0), (1146485340,105863963974007,0), (1153520881,114589490401864,1), (1165724341,93981469118014,1), (1184002801,106657755766039,0), (1188500040,74758170755507,1),
  (1199447881,73644852292489,1), (1200356820,23564172625232,1), (1214173800,111640291981457,0), (1223030340,50725184653382,1), (1229929801,65713117656664,0), (1240636381,89970714344989,1),
  (1245374881,32700214183114,1), (1252893301,108295541290414,1), (1263599881,6443652601864,0), (1265045040,19619391434882,0), (1275856801,24768479547289,0), (1287997200,82002439862582,0),
  (1299575340,121695890709632,1), (1309526881,91608499869364,0), (1332490381,8081438126239,1), (1337228881,76920423341239,0), (1345792320,32299028755232,0), (1355453881,50663861759989,0),
  (1370155500,116141169237332,1), (1377810000,123238239842957,1), (1404588481,75719380623364,1), (1446700500,61002389916707,0), (1450515481,34774742513989,0), (1452046381,37613570756239,1),
  (1459117800,86527580607707,1), (1460319840,18515402674007,0), (1462009500,75196531127957,1), (1473478981,77357166147739,0), (1494775501,52392462058414,1), (1497973381,122778418023739,1),
  (1506536820,55228026096482,1), (1530900000,12960681201707,0), (1535662800,31388801287082,1), (1538554500,20057751807332,1), (1540702501,11447823949039,1), (1588296481,38050313562739,0),
  (1590736320,7186317381482,0), (1601564281,104689986787864,1), (1615099500,91028457863582,0), (1632556501,55668033107164,0), (1654499401,54321409453789,0), (1667281320,78157023437732,0),
  (1670454781,106327772312239,0), (1671584040,88285066012382,1), (1677462901,96903833087539,1), (1693418281,22800710569114,1), (1714204501,38926225524664,0), (1716381781,65383134202864,0),
  (1724410501,99888242265289,0), (1746353401,98541618611914,0), (1748129040,33146286691757,1), (1768189500,106860384599207,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 41054386014701, [
  (5000940,69995875992101,1), (26038141,30797754196327,0), (27813780,72354980389751,1), (50777280,55977125146001,1), (70168680,72973699365626,0), (70264141,117175775926327,0),
  (73891440,20862310260851,1), (76836600,69525857543201,0), (85573141,11265645350077,1), (99800100,53148002299451,1), (99861541,122598665773702,1), (107175841,100021489026577,0),
  (119774581,25939394865502,1), (135083581,46138749666127,0), (135997380,34431146692001,1), (146237400,123718360783076,0), (151388881,31421210329627,0), (170974681,120118128389377,0),
  (174352381,124774985219002,0), (174780180,68424295131251,0), (181924380,1675436204501,0), (186283681,14207997813127,1), (186782641,53726751537577,1), (192164400,90962650295576,0),
  (197743680,52046439887501,1), (208045141,46750998378202,0), (215127900,74584795051826,1), (220707180,35668584643751,0), (221251500,53402768936576,0), (222333541,31974533424952,1),
  (238091400,58206939808076,1), (267920341,122950486367827,1), (268893961,5985794548852,0), (280178881,79246280747752,1), (280519081,48868392206752,0), (286291141,121967815053202,1),
  (290142000,4269203205326,1), (291857461,99339569438227,1), (303526440,109302728577101,1), (308755681,49693350841252,1), (309254641,89212104565702,0), (312133381,54350207670877,0),
  (321489000,63983383355951,1), (326339280,111661832974751,1), (326489940,92924873333351,1), (331719181,16937640353752,0), (344452500,47605528112201,1), (345826141,102435706206952,0),
  (349302780,95283977731001,1), (360114541,87659241253702,0), (383078041,54903530766202,1), (391365961,41471147576977,1), (391657680,95902696706876,1), (395336581,11199325146127,0),
  (424072141,51543037505077,1), (444252600,59699144396951,0), (446536681,105378058670002,0), (447035641,18787327017577,1), (473850000,125465332009076,1), (480449880,40982288789501,1),
  (491261641,105165348747577,0), (496269180,91353292472501,0), (503413380,24604433545751,1), (505209841,120766772335327,0), (525122881,24107501427127,1), (528160500,42692171539076,0),
  (528173341,88011061847827,0), (542196180,58597581985001,0), (557077381,125320913727127,0), (563395381,11551145740252,1), (569507641,54272680045702,1), (572386381,19410783150877,1),
  (584816641,74472034846327,1), (588667500,43576055790326,1), (591972181,108107701210627,1), (595349881,112764558040252,1), (597051000,119668091184701,0), (598329180,74611484890001,1),
  (601901280,41237055426626,1), (629042641,34740571199452,1), (642978000,86912380697201,0), (643331041,19964106246202,0), (647828280,8481344939126,1), (647978940,115853870674601,1),
  (666294541,113317881135577,1), (670942440,99476015430851,0), (674582461,99885497946352,0), (685867381,47036498768377,1), (696851100,5652222092576,0), (729753181,37682923662502,0),
  (766251900,59844725332451,0), (771831180,20928514924376,0), (778975380,80289141374501,0), (788426341,53071637327827,0), (789215400,43466870088701,1), (794794680,4550659680626,1),
  (801025081,105099028543627,1), (817758180,114282289813751,1), (823648381,102721206597127,1), (835326961,122814495287602,0), (841266000,115638618862826,0), (850927680,20564562585626,1),
  (852225181,73168276690627,0), (855602881,77825133520252,0), (863685180,81526579326251,0), (864229500,99260763619076,0), (873986641,105711277255702,1), (877613940,78184803613976,1),
  (889295641,125910632056327,0), (895576500,32865458392826,0), (896854680,113918337475001,0), (900426780,80543908011626,0), (919818180,97540482231251,1), (923390280,64166052767876,0),
  (926547541,78378456615577,1), (934835461,64946073426352,1), (946120381,12097074248377,1), (949449600,77714785165076,1), (965745180,64784771743751,1), (967541641,75017963354452,0),
  (990505141,42262252866952,0), (1011767641,35286499707577,0), (1034731141,2530789220077,1), (1048679341,18132212807827,0), (1061278081,70159604023627,0), (1064328541,7953679067452,0),
  (1070356680,60235367509376,0), (1071642841,111485987697202,0), (1077500880,119595993959501,0), (1106864881,35026071589627,1), (1110704400,66395867429951,1), (1115855881,42885709000252,1),
  (1116828000,45213841314701,1), (1133667900,50018012186201,1), (1148175000,104928021465326,0), (1150750681,25672496483752,0), (1162755000,12458130827201,1), (1172416680,43493559926876,0),
  (1175988780,10119130463501,1), (1209423841,41061210149077,0), (1217065500,55794455734076,1), (1218343680,10737849439376,1), (1225011600,7290007616951,0), (1233360961,17450293219477,1),
  (1238327881,78371062028377,1), (1245029940,68358090467726,0), (1250758141,7322828346952,0), (1264270680,104091624328751,0), (1284172380,98304782142626,1), (1293902100,84265927262576,0),
  (1294984141,93700850076952,1), (1296186181,28402139024377,0), (1309272541,78924385123702,1), (1310293141,113900204877577,1), (1316865600,67888072018826,0), (1324581541,99123739924327,0),
  (1331895841,76546563177202,0), (1340339400,28726800369326,1), (1353062880,49171216411376,1), (1359803581,22663823816752,1), (1367117881,86647069627,0), (1368882180,99542220094376,0),
  (1388539141,63007536175702,1), (1391845680,83164364850626,1), (1395694681,96643202540002,1), (1398989880,16415505923876,1), (1428587280,82181693536001,0), (1438317000,68142838655951,1),
  (1454367841,112031916205327,0), (1455156900,72947009527451,0), (1469676841,6121785629077,0), (1470942180,82800412511876,1), (1482275581,58149176844877,0), (1492627500,111479163562826,1),
  (1493613961,108620354076352,1), (1493905680,66422557268126,0), (1497477780,33048127804751,1), (1505239081,25393466357377,1), (1511011141,98492889203827,0), (1515591000,95101308319076,0),
  (1533974641,65737178716327,1), (1543404780,292417317251,1), (1555237141,58761425556952,0), (1556439181,119572199881252,0), (1566518940,91287087808976,0), (1585759680,911136293126,1),
  (1627370881,91256707926502,1), (1638354600,90817069360076,0), (1639049461,111349996616977,0), (1644444180,29117442546251,1), (1650334381,58500997439002,1), (1651588380,88478068996376,0),
  (1659325381,66360634849627,0), (1661828400,51655797710576,1), (1667952000,30473771595326,0), (1682288881,33604924362127,1), (1707755400,18900087223076,0), (1713334680,106093362191876,0),
  (1736842500,107449691240951,1), (1749842881,632575577752,1), (1752893341,64536135998452,0), (1768189500,41054386014701,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 86983284403817, [
  (13486500,106974666439442,1), (15659039,2509064152996,0), (23814119,42773284699546,0), (38622539,45091487786746,1), (46777619,85355708333296,0), (55728000,34770566346317,1),
  (74722500,81861955065692,1), (84549539,4146849677371,1), (90031500,12529034533817,0), (92704619,44411070223921,0), (101655000,78990775504442,1), (115668119,86993493857671,1),
  (116964000,9657854972567,0), (132273000,66434419817567,0), (138631619,3466432114546,1), (147582000,123210984662567,0), (153535500,117266429796317,0), (158679119,16620709500796,0),
  (168844500,47933509264442,0), (176403539,48367058835496,0), (199462500,35377153577567,0), (204606119,101785556768296,1), (250533119,60840918658921,1), (260253000,43309003753817,0),
  (273496619,103423342292671,1), (274711500,82919149954442,1), (274891439,96481558018246,1), (297854939,12954496275121,0), (300542519,61095685296046,1), (305329500,70362794267567,1),
  (317892719,110083670091796,0), (321489000,18196292380067,1), (334596539,5420682862996,0), (334975500,38187674415692,1), (350284500,94964239260692,1), (365350619,21534066073921,1),
  (366745439,14592281799496,0), (369433019,62733470820421,1), (377217000,92093059699442,1), (392396519,105315894454171,1), (393791339,98374110179746,1), (396211500,13074963041942,0),
  (412672439,99757129066996,1), (415360019,21788832711046,0), (423144000,10203783480692,1), (431932500,103517119221317,0), (432710219,70776817506796,0), (438453000,66980348325692,1),
  (439718339,57429472070371,1), (447241500,34184198689442,0), (453762000,123756913170692,1), (458599439,58812490957621,1), (462550500,90960763534442,1), (462681839,100011895704121,1),
  (472377539,8696253911746,1), (484250519,23426618235421,0), (485645339,16484833960996,0), (495341039,51278677545496,0), (501600719,72414603031171,1), (514998000,98644201796942,0),
  (518304539,93861101179246,1), (541268039,10334039436121,0), (547527719,31469964921796,0), (564231539,52916463069871,1), (565582500,26688513617567,0), (566433000,43854932261942,1),
  (570491219,74052388555546,1), (576104519,67646827393546,0), (580770000,81012732941942,1), (580891500,83465078462567,1), (581742000,100631497106942,0), (587195039,95498886703621,1),
  (593410979,53138647307146,0), (596079000,11679812410067,0), (610158539,11971824960496,0), (611509500,70908722775692,0), (616418219,33107750446171,0), (633122039,54554248594246,1),
  (641155500,38733602923817,0), (642978000,75518785733192,0), (648526500,19363250672567,0), (662345219,118272597713671,1), (687082500,82953812081942,1), (698706000,23306067675692,1),
  (702391500,13620891550067,1), (704564039,18886919396746,1), (708272219,77327959604296,1), (714015000,80082632520692,1), (717700500,70397456395067,1), (722803500,47286482884442,1),
  (729324000,10749711988817,1), (733009500,1064535863192,0), (738112500,104063047729442,1), (744633000,67526276833817,0), (750491039,104051766664246,0), (753421500,34730127197567,1),
  (777118979,15469580246521,1), (784039500,22173771510692,0), (790560000,111746485991942,0), (805869000,42413565460067,0), (821178000,99190130305067,1), (825714000,106671372823817,1),
  (836487000,29857209773192,1), (841023000,37338452291942,0), (842345039,22162490445496,0), (846009479,17107365770896,1), (871762500,27234442125692,0), (887071500,84011006970692,0),
  (891936479,102272213038396,0), (896427119,21482072882671,1), (902380500,14678086438817,1), (908779500,101798455399442,1), (933849000,19288149396317,1), (934199039,66382699603621,0),
  (939397500,89242099712567,0), (942354119,106646920150171,1), (949158000,76064714241317,0), (954706500,19909179180692,1), (980126039,25438061494246,0), (1030457687,116548880412001,1),
  (1031292119,121438983060796,0), (1034208119,24757643931421,1), (1057171619,67340067565171,0), (1059601500,35276055705692,1), (1077219119,80494344951421,1), (1090219500,22719700018817,0),
  (1096740000,112292414500067,0), (1104265019,38166687954796,1), (1123146119,39549706842046,1), (1124540939,32607922567621,0), (1127358000,99736058813192,0), (1142667000,30403138281317,1),
  (1147203000,37884380800067,0), (1149025619,111560276723296,0), (1150192019,123331535222296,0), (1157976000,87179703126317,1), (1170467939,117772769835121,0), (1177821000,25328025113192,1),
  (1208439000,12771669426317,0), (1208560500,15224014946942,0), (1214959500,102344383907567,0), (1215000119,83769916000171,0), (1216394939,76828131725746,1), (1230268500,33011463375692,0),
  (1232820000,84510719308817,0), (1239057000,215313739442,0), (1239178500,2667659260067,1), (1239358439,119410555359496,0), (1240879619,29671000504546,0), (1243440839,34500474729121,0),
  (1245577500,89788028220692,0), (1248129000,15177798776942,0), (1262321939,35883493616371,1), (1263438000,71954363621942,1), (1269796500,116220788950067,1), (1282359719,6903182056171,0),
  (1285285439,78465917250121,1), (1299063539,28349680204246,1), (1309365000,116174572780067,1), (1322027039,70932103837996,1), (1324674000,46841652248192,1), (1328286719,92068029323671,1),
  (1329817619,44463063415171,0), (1335294839,78720683887246,1), (1351250219,8540967580546,1), (1358258339,121303107520996,1), (1375744619,3518425305796,0), (1381221839,37776045777871,0),
  (1402790519,87300253686046,0), (1411708500,80042193371942,0), (1418229000,43505422476317,1), (1427017500,10709272840067,0), (1433538000,100281987321317,1), (1436844539,31625251252996,0),
  (1466067719,95343600372421,1), (1468993439,40796850189496,1), (1482771539,116790098520496,1), (1494774000,75169275947567,1), (1496039339,124578678569746,0), (1508286539,122067407432371,0),
  (1511950979,117012282757771,0), (1514619000,13317597934442,1), (1528698539,75845460411121,1), (1534914479,33485221014646,1), (1536448500,33557391883817,0), (1536732000,81316026557567,1),
  (1554213539,81122769322996,1), (1554309000,15723727285067,0), (1557877979,76067644648396,0), (1563664500,78444846996317,1), (1569618000,72500292130067,1), (1580841479,118650068282146,0),
  (1582375500,77777601041942,1), (1587893339,42689402350996,1), (1600140539,40178131213621,1), (1600236000,59943936443192,1), (1612993500,65221245355067,0), (1630854000,47387580756317,0),
  (1646163000,104164145601317,1), (1696494648,34560846072827,1), (1737921539,43453702262371,1), (1741585979,38398577587771,1), (1752880500,30206719558817,0), (1768189500,86983284403817,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 19725949543654, [
  (2003400,32741963554654,1), (6729361,125581275345233,0), (9090601,103428080606558,0), (13683600,158066929445779,0), (14193601,115802460124058,0), (15234361,146205241207733,1),
  (17352720,100405376296579,1), (18217681,39806092201583,1), (18258361,47668515420233,0), (19013400,53365929417154,0), (19593601,75962195910308,0), (20531160,47089478261179,0),
  (24494400,192348543812779,0), (26763361,68292481282733,1), (27335160,55339064606179,1), (30598801,33833653579433,0), (33909120,104598916021954,0), (34362720,121029342159079,1),
  (34700400,204722923330279,0), (35268361,88916447145233,0), (35701801,46208033096933,0), (35721000,63036277854904,0), (36603720,176681313534079,1), (37724400,76052291865904,0),
  (38234401,189979990676183,1), (41504400,212972509675279,1), (50919120,125222881884454,0), (52731000,83660243717404,1), (54734400,96676257728404,0), (57340681,134676335169083,0),
  (59800561,158992100042483,0), (68305561,179616065904983,0), (69666361,39991817015858,1), (70083720,164339670470329,0), (72803761,68773707152858,1), (76963320,56224258315579,1),
  (81308761,89397673015358,0), (82530720,232366021362829,0), (83274361,72990162395858,1), (83767320,64473844660579,1), (85635601,50836967657183,0), (87431400,30450411792154,0),
  (88452000,126970572028654,1), (90272160,131647738297429,0), (90418561,233238377147483,0), (91779361,93614128258358,0), (94140601,71460933519683,1), (98638801,198825380479433,0),
  (102135600,27104746218904,0), (103308361,15701368333358,0), (103421761,143019984257858,0), (103650120,189157176058204,0), (107465400,160610551902154,1), (107748601,104459278899683,0),
  (112246801,231823725859433,0), (112684320,99534586626829,1), (114779401,137388877726808,1), (116010720,220024378299079,0), (116253601,125083244762183,1), (118251720,37469543962204,1),
  (120318361,56949300058358,0), (120751801,14240886010058,1), (123152400,73760740103404,1), (124173000,170280900339904,0), (125380681,61461256357208,1), (126756601,97617360065933,1),
  (128387401,170387223106808,0), (128823361,77573265920858,1), (129256801,34864851872558,1), (129694320,120158552489329,1), (131789401,178636809451808,0), (133020720,2441538449704,1),
  (133926361,89947645438358,0), (134379000,182655279857404,0), (135261720,58093509824704,0), (136892401,191011188969308,1), (137761801,55488817735058,0), (142390681,102709188082208,1),
  (143186400,203920880213404,1), (144850561,127024952955608,1), (147493681,115083567599708,1), (151731720,25127900898454,1), (153902401,232259120694308,0), (153972720,80779872273454,1),
  (158873400,117071068414654,1), (166963561,180647264198108,1), (168324361,41023015308983,1), (168741720,45751866760954,1), (172103400,774816467779,1), (175092120,37571026968829,1),
  (175883400,137695034277154,0), (176829361,61646981171483,1), (182425320,184092846663079,0), (183783600,126099782358904,0), (187992720,122027803998454,0), (188471761,111052837170983,1),
  (192798601,72492131812808,1), (193839361,102894912896483,0), (197435160,23371917519304,0), (198942361,115269292413983,0), (199829401,105421730639933,0), (200793600,146723748221404,0),
  (201303601,93116097675308,0), (203301601,45026247116558,1), (204009120,72631768935079,0), (204800400,172755776243404,1), (205821000,31069130768029,0), (207447361,135893258276483,0),
  (207824400,44085144779029,1), (209808601,113740063537808,1), (210471361,37356532488983,0), (210813120,80881355280079,1), (211604400,181005362588404,0), (211806601,65650212979058,1),
  (214911601,126114443055308,0), (216909601,78024592496558,0), (218935681,50118075132833,1), (219504600,169410110670154,0), (221019120,93255734797579,0), (221942401,159044041882433,1),
  (222811801,23521670648183,1), (222831000,51693096630529,0), (225414601,98648558359058,0), (232543681,83116420512833,0), (233919601,119272524221558,1), (235156320,9820335124954,0),
  (235986361,99228430076483,0), (238952401,200291973607433,1), (239730120,115942097246329,0), (239841000,72317062493029,1), (240183720,132372523383454,0), (240521400,216066104554654,0),
  (241844400,85333076504029,0), (242424720,188024494758454,1), (243362160,79056625348054,0), (249553681,124364352237833,1), (252013561,148680117111233,0), (253524600,210658042395154,0),
  (257531400,236690070417154,0), (258552000,95003424941779,1), (260372160,99680591210554,1), (260518561,169304082973733,0), (260555400,108019438952779,0), (265016761,58461724221608,1),
  (265621561,181678462491233,0), (272235600,233344404843904,0), (273750120,157190028971329,1), (276242400,21169627154029,0), (278624761,91460069601608,1), (279083160,122366953659304,0),
  (282631561,222926394216233,0), (283992361,83302145327108,1), (286353601,61148950588433,0), (287129761,112084035464108,0), (288351601,13059100029683,1), (288351720,5502396875329,1),
  (290851801,188513397548183,0), (294575400,149267370677779,0), (295155720,13751983220329,0), (296856601,33683065892183,0), (301002361,124550077052108,1), (304026361,26013351264608,0),
  (304479000,150688132770529,0), (306598320,96440991747454,0), (306992401,127076894795558,1), (309471120,200500357282579,0), (316804320,108815371264954,0), (317634361,59011696644608,0),
  (318162600,50822306960779,1), (318969601,87305377134683,1), (321036361,67261282989608,1), (321831720,231367559523454,0), (326139361,79635662507108,0), (327474601,107929342997183,1),
  (329105401,180699206038058,1), (330296400,192577698989029,1), (335515320,131501733713704,0), (337610401,201323171900558,0), (338388120,235561099248829,1), (340200000,193998461081779,0),
  (341082720,69436691049079,1), (345192120,5603879881954,0), (345983400,105727887190279,0), (348211681,125395550530958,0), (348824160,206925213695554,1), (350066761,26494577134733,0),
  (353883600,94132635272029,1), (355851720,34408685536579,0), (359176561,170335281266858,1), (360687600,102382221617029,0), (366017400,235888027300279,1), (367681561,190959247129358,1),
  (369042361,51334998240233,0), (374562720,57095047985329,0), (376186561,211583212991858,1), (376803720,112747019360329,0), (377547361,71958964102733,0), (380684761,100740854239733,0),
  (381704400,149038215501529,0), (384545160,12028736294929,1), (389189761,121364820102233,0), (392931000,19725949543654,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1, [
  (50331648,336306354311656,1), (100663296,78660889983586,0), (150994944,1788023351950291,1), (201326592,139661722504396,1), (251658240,467225664305401,1), (301989888,1380591789529681,1),
  (352321536,1488393351646111,1), (402653184,968382292988566,0), (452984832,698321508213421,0), (503316480,1412987640614551,0), (553648128,2067600183376456,0), (603979776,651910593309886,1),
  (654311424,150863934606841,0), (704643072,423290641127446,0), (754974720,1779982036908076,0), (805306368,136456414972606,1), (855638016,649184822161786,1), (905969664,422025636192616,0),
  (956301312,1341416503180846,1), (1006632960,360458557559101,1), (1056964608,961440346519381,0), (1107296256,1363202168729311,1), (1157627904,574117102119016,1), (1207959552,251533950947371,0),
  (1258291200,1325125835908876,0), (1308622848,1190940430983031,1), (1358954496,1736658740993086,0), (1409286144,490124462913541,0), (1459617792,233615191613896,0), (1494936119,317009788507913,0),
  (1517292119,657599853322913,0), (1525554119,224201942126663,0), (1526552039,1802870283727013,1), (1550223479,1300985092369463,0), (1551046439,13535005496513,1), (1556172119,131394095745413,1),
  (1556852519,1987344783711788,0), (1578528119,471984160560413,0), (1580841479,1208177245988213,0), (1582344839,1776677847081638,1), (1582707719,1766049630007163,1), (1587470519,1894536937330538,0),
  (1637802167,120845433022178,1), (1688133815,1458966798101768,1), (1738465463,1164686287845308,1), (1788797111,824039177088173,1), (1839128759,1274558798750738,0), (1889460407,376556060644628,0),
  (1939792055,1487852395792718,1), (1990123703,1211412219047258,1), (2040455351,1075143785667998,1), (2043656039,1664689712448263,1), (2046740519,502419241611788,1), (2047058039,225136895245763,1),
  (2072595719,281124087907163,0), (2074274039,1571881866067013,1), (2076678119,697521958671038,1), (2077358519,409611395230538,0), (2099034119,1038112023486038,0), (2101347479,1774305108913838,1),
  (2102170439,486855022040888,1), (2102850839,198944458600388,1), (2104892039,1479074019685763,1), (2107296119,604714112289788,1), (2129652119,945304177104788,1), (2132788439,394047175659638,1),
  (2137914119,511906265908538,1), (2138912039,2090574607508888,0), (2163406439,301239329278388,0), (2164086839,13328765837888,1), (2169530039,1997766761127638,0), (2190888119,759688484342288,0),
  (2194024439,208431482897138,1), (2194704839,2064382170863513,0), (2195067719,2053753953789038,1), (2196746039,1200650480542013,1), (2199150119,326290573146038,1), (2200148039,1904958914746388,0),
  (2223819479,1403073723388838,1), (2225685719,1960946107407788,0), (2227364039,1107842634160763,0), (2230766039,1812151068365138,1), (2281097687,865686834801653,0), (2331429335,302484787017368,0),
  (2381760983,640535070105158,1), (2432092631,2101597617096023,1), (2482424279,1430379735497213,0), (2532755927,1359604268135978,0), (2583087575,569577190420193,1), (2633419223,925467807018983,1),
  (2683750871,447047779980848,0), (2686634039,1859586189848888,1), (2689718519,697315719012413,0), (2690036039,420033372646388,1), (2711394119,1325816347267913,0), (2713707479,2062009432695713,1),
  (2714530439,774559345822763,1), (2715210839,486648782382263,0), (2715573719,476020565307788,1), (2717252039,1766778343467638,0), (2742012119,1233008500886663,0), (2744325479,1969201586314463,1),
  (2745828839,393840936001013,0), (2746191719,383212718926538,0), (2750274119,799610589690413,1), (2750954519,511700026249913,1), (2772630119,1140200654505413,1), (2775766439,588943653060263,0),
  (2776446839,301033089619763,0), (2778488039,1581162650705138,1), (2781890039,141609833502638,1), (2806384439,496135806679013,0), (2811510119,613994896927913,1), (2812190519,326084333487413,1),
  (2812508039,48801987121388,1), (2837002439,403327960297763,1), (2838045719,104789179782788,1), (2839724039,1395546957942638,1), (2843126039,2099855392147013,1), (2866797479,1597970200789463,1),
  (2870342039,1302739111561388,1), (2873426519,140468640724913,1), (2923758167,1290224297425928,0), (2974089815,679380888499268,1), (3024421463,969789810444683,1), (3074753111,239349744886298,1),
  (3125084759,1664351753551988,0), (3175416407,1545934925048378,1), (3225748055,708266486190218,1), (3276079703,1016515741646633,0), (3326411351,490454353466123,0), (3327933719,763724889089663,1),
  (3333014039,614929850047013,1), (3357508439,969455823223388,0), (3358188839,681545259782888,0), (3363632039,522122003665763,1), (3384990119,1427904978287288,1), (3388126439,876647976842138,1),
  (3394250039,429314157284513,1), (3419787719,485301349945913,0), (3421466039,1776059128105763,1), (3424550519,613788657269288,0), (3424868039,336506310903263,0), (3446226119,1242289285524788,0),
  (3448539479,1978482370952588,1), (3450042839,403121720639138,0), (3450405719,392493503564663,0), (3452084039,1683251281724513,0), (3454488119,808891374328538,1), (3479157479,1885674524571338,0),
  (3481023719,299685657183413,1), (3485106119,716083527947288,0), (3507462119,1056673592762288,0), (3510598439,505416591317138,1), (3511278839,217506027876638,0), (3511641719,206877810802163,1),
  (3513320039,1497635588962013,1), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 208029659922431, [
  (36135839,758525158445728,1), (37156439,2114757153563728,0), (61236000,22413967159931,0), (98392439,2021949307182478,0), (104441400,1940030313055181,0), (154773048,1889547396887861,1),
  (196295400,1661606773911431,0), (204194639,1123156874894728,0), (219014280,1428493105673981,0), (220864439,1836333614419978,1), (224350560,665029244814281,0), (226913400,1568798927530181,1),
  (243923400,1040825401450181,1), (249632280,1335685259292731,1), (254968560,572221398433031,0), (257531400,1475991081148931,1), (265430639,1030349028513478,0), (274541400,948017555068931,1),
  (285586560,479413552051781,1), (289231679,1153988721765553,1), (305159400,855209708687681,1), (326666639,937541182132228,0), (343336439,1650717921657478,1), (350467679,1061180875384303,0),
  (387902639,844733335750978,0), (397013400,576786169543931,1), (404572439,1557910075276228,1), (427631400,483978323162681,0), (467509439,1581627636018103,1), (472939679,875565182621803,1),
  (523271327,173548887800143,0), (544054439,393687202338103,0), (547880760,827752335469406,1), (559826759,138835874081578,1), (605290439,300879355956853,1), (621062759,46028027700328,1),
  (666526439,208071509575603,1), (693583679,1289812268374303,1), (727762439,115263663194353,0), (747419400,2134926790455806,0), (755658839,739963589169478,1), (770138280,1901813122218356,1),
  (778037400,2042118944074556,0), (806092560,1045541414977406,1), (808655400,1949311097693306,0), (816055679,1104196575611803,1), (836370360,1477819739455406,1), (836710560,952733568596156,0),
  (839273400,1856503251312056,0), (859941479,1537918577700178,0), (866006759,1818657893582203,1), (866988360,1385011893074156,0), (867328560,859925722214906,1), (878130839,554347896406978,0),
  (886901400,1235721878850806,1), (892610280,1530581736693356,0), (917519400,1142914032469556,0), (921177479,1445110731318928,0), (928564560,674310029452406,0), (939366839,461540050025728,1),
  (978755400,957298339707056,1), (1029087048,257160498870986,1), (1037768760,1486688044776281,1), (1039991400,771682646944556,0), (1070609400,678874800563306,1), (1087279200,675987445342556,0),
  (1104885479,1166687192175178,1), (1122575879,1092234675411553,1), (1144834560,699353416571156,0), (1160240760,1115456659251281,0), (1190858760,1022648812870031,0), (1206070560,513737723808656,1),
  (1245047879,906618982649053,1), (1295379527,520149365523643,1), (1326258360,2136755448762281,1), (1356876360,2043947602381031,1), (1367519879,721003289886553,1), (1382498280,45656194593356,1),
  (1413116280,2096709599618981,1), (1428914639,1410861198676603,0), (1479246287,1643729276402068,1), (1479688560,1147630045996781,1), (1489991879,535387597124053,0), (1506820439,2031230091820603,1),
  (1508521439,3894247536853,0), (1513951679,1441693045547428,0), (1535588280,1725478214093981,1), (1540924560,962014353234281,1), (1551386639,1225245505914103,0), (1568056439,1938422245439353,0),
  (1575187679,1348885199166178,1), (1612622639,1132437659532853,0), (1621733400,1152194817107681,0), (1636423679,1256077352784928,1), (1638403200,1149307461886931,1), (1652351400,1059386970726431,1),
  (1668681000,1581585786364931,1), (1669021200,1056499615505681,1), (1673858639,1039629813151603,1), (1680746760,1681584522176906,1), (1690528439,1752806552676853,0), (1692229439,1869331959799978,0),
  (1699639200,963691769124431,0), (1711364760,1588776675795656,0), (1713587400,873771277963931,1), (1719286679,807211467191803,1), (1726576560,1079865586734281,0), (1730257200,870883922743181,1),
  (1753465439,1776524113418728,0), (1757194560,987057740353031,1), (1769237759,1521672785162203,0), (1780522679,714403620810553,0), (1803218760,1310353136651906,1), (1814701439,1683716267037478,1),
  (1818430560,801442047590531,0), (1830473759,1428864938780953,0), (1841758679,621595774429303,0), (1875937439,1590908420656228,1), (1926269087,264604679176693,1), (1969236360,187790674756031,0),
  (1980378839,1027667912951353,0), (2029490759,55308812338453,1), (2030472360,2174981993531,1), (2041614839,934860066570103,1), (2084661479,1825622901482053,0), (2090726759,2106362217364078,1),
  (2091708360,1960420540637906,1), (2102011679,1299093053012428,1), (2102850839,842052220188853,1), (2117330280,2105990384257106,1), (2130588479,684086390992678,1), (2147948280,2013182537875856,0),
  (2152944360,1774804847875406,1), (2163247679,1206285206631178,0), (2183902560,1156910830634906,1), (2189187000,3852397883681,0), (2214520560,1064102984253656,0), (2250423000,1962097956528056,0),
  (2250763200,1437011785668806,1), (2268369479,1547199362338303,1), (2281041000,1869290110146806,0), (2287579439,1919860676163103,1), (2293106760,1969288845958781,0), (2311999200,1251396092906306,0),
  (2329605479,1454391515957053,1), (2338936560,1367569910516156,0), (2342617200,1158588246525056,1), (2348815439,1827052829781853,1), (2369554560,1274762064134906,1), (2373235200,1065780400143806,0),
  (2384960760,1690865306815031,1), (2390841479,1361583669575803,1), (2393222879,238402488704053,1), (2400172560,1181954217753656,1), (2410051439,1734244983400603,0), (2415578760,1598057460433781,1),
  (2446196760,1505249614052531,1), (2452077479,1268775823194553,0), (2454458879,145594642322803,0), (2476814760,1412441767671281,0), (2477336400,1179005972728931,0), (2527668048,933626579160986,1),
  (2577999696,1120097987648441,0), (2592239879,1008707613668428,0), (2593759439,1455821444256853,0), (2638325639,649836858350353,0), (2654995439,1363013597875603,1), (2662126679,773476551602428,0),
  (2704068360,104263613012906,0), (2714870639,1605757676077228,1), (2765202287,84557457197068,1), (2776106639,1512949829695978,1), (2784598679,587860858839928,0), (2794477439,198790724937478,0),
  (2801547000,291556721665556,0), (2832165000,198748875284306,1), (2861143679,1543781676566803,0), (2862783000,105941028903056,0), (2871485759,1994992801706578,0), (2882770679,1187723637354928,0),
  (2893741200,1631908263069431,0), (2924359200,1539100416688181,1), (2944006679,1094915790973678,1), (2978185439,2064228437200603,0), (2983615679,1358165983804303,1), (2997842400,1745133835654556,0),
  (3005242679,1002107944592428,0), (3012532560,1469658541535531,0), (3021050639,1141718444170978,0), (3039421439,1971420590819353,0), (3046831200,1167869031163181,1), (3073768560,1284042848773031,0),
  (3089696400,1466710296510806,1), (3100657439,1878612744438103,0), (3106087679,1172550291041803,0), (3110364479,1343022100299553,0), (3116429759,1623761416181578,1), (3120314400,1373902450129556,0),
  (3127714679,816492251829928,0), (3135004560,1098427156010531,0), (3150932400,1281094603748306,0), (3181550400,1188286757367056,1), (3231882048,553114408997861,0), (3251025839,173835726243853,0),
  (3266334839,1222564390351978,1), (3316666487,26191633806193,0), (3355308479,971790714774553,1), (3372998879,897338198010928,0), (3416544479,878982868393303,1), (3434234879,804530351629678,0),
  (3444525000,486453199066181,1), (3450042839,944140851208228,0), (3500374487,722250481665568,1), (3536379000,208029659922431,1)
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

private def list_0 : List ℕ := [1552875, 1559775, 1562325, 1562633, 1569939, 1570193, 1571775, 1571985, 1578675, 1579389, 1579853, 1579965, 1581435, 1722233, 1723185, 1723283, 1731165, 1731683, 1732425, 1732635, 1739325, 1740039, 1740293, 1740503, 1741133, 1741875, 1748775, 1749743, 1751325, 1751633]
private def rows_ok_0 : PLift (checkRows orbitTable list_0 [
  [(0,0,0),(0,1,0),(1,3,5),(2,25,12),(7,53,56),(18,160,73),(8,155,69),(16,88,0),(20,70,37),(15,8,28),(5,23,1),(6,75,54),(9,194,99),(10,42,152),(19,28,2),(21,46,18),(12,26,152),(11,9,137),(17,90,145),(22,47,7),(24,11,106),(23,0,30),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,11,27),(7,0,77),(18,84,14),(8,77,24),(16,170,79),(20,76,47),(15,12,43),(5,56,74),(6,7,24),(9,114,25),(10,103,17),(19,156,124),(21,26,3),(12,63,15),(11,25,183),(17,8,66),(22,160,134),(24,69,168),(23,0,31),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,13,7),(7,36,89),(18,54,159),(8,167,130),(16,81,6),(20,130,106),(15,49,80),(5,84,12),(6,47,87),(9,166,79),(10,135,50),(19,30,12),(21,50,22),(12,46,8),(11,1,161),(17,173,34),(22,153,131),(24,15,112),(23,0,32),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,13,7),(7,76,89),(18,99,40),(8,150,100),(16,24,138),(20,23,198),(14,65,95),(4,44,76),(3,39,67),(9,193,109),(10,86,7),(19,117,80),(21,190,160),(12,162,116),(11,72,29),(17,86,147),(22,33,13),(24,161,29),(23,0,33),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,11,27),(7,14,77),(18,118,88),(8,105,82),(16,188,114),(20,38,7),(13,2,11),(5,61,26),(6,9,82),(9,41,179),(10,144,64),(19,6,187),(21,203,184),(12,182,160),(11,106,79),(17,196,55),(22,117,99),(24,9,111),(23,0,34),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,21),(7,83,5),(18,138,122),(8,74,49),(16,58,185),(20,32,4),(14,56,2),(4,92,61),(3,81,47),(9,84,7),(10,168,88),(19,195,176),(21,60,28),(12,53,32),(11,66,44),(17,198,56),(22,80,64),(24,66,166),(23,0,35),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,20,29),(18,114,92),(8,183,166),(16,76,13),(20,191,168),(15,1,32),(5,42,15),(6,33,8),(9,131,58),(10,28,159),(19,37,19),(21,53,23),(12,67,56),(11,198,187),(17,54,120),(22,41,34),(24,19,117),(23,0,36),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,22,27),(7,18,65),(18,116,95),(8,108,91),(16,72,7),(20,178,150),(15,25,62),(5,47,21),(6,3,85),(9,45,183),(10,143,68),(19,193,175),(21,69,38),(12,113,95),(11,154,139),(17,98,163),(22,48,40),(24,47,153),(23,0,37),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,20,15),(7,61,52),(18,31,42),(8,112,124),(16,156,94),(20,196,174),(15,6,52),(5,76,85),(6,65,84),(9,48,191),(10,89,23),(19,165,145),(21,30,12),(12,121,124),(11,13,16),(17,172,39),(22,155,159),(24,72,173),(23,0,38),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,21),(7,91,17),(18,3,16),(8,128,137),(16,178,120),(20,100,84),(13,12,1),(5,14,32),(6,93,2),(9,19,161),(10,34,175),(19,13,192),(21,0,192),(12,0,12),(11,95,107),(17,75,144),(22,8,15),(24,14,116),(23,0,39),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,19,9),(7,66,73),(18,36,53),(8,13,27),(16,44,187),(20,85,60),(14,31,85),(4,22,37),(3,1,16),(9,180,113),(10,172,104),(19,158,135),(21,81,54),(12,120,125),(11,19,27),(17,116,189),(22,186,190),(24,97,204),(23,0,40),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,28,29),(7,19,47),(18,161,9),(8,75,90),(16,101,34),(20,152,131),(15,73,22),(5,96,11),(6,92,4),(9,187,122),(10,40,184),(19,178,162),(21,186,165),(12,76,89),(11,42,56),(17,85,155),(22,101,112),(24,33,131),(23,0,41),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,21),(7,4,5),(18,1,20),(8,129,143),(16,68,14),(20,35,10),(15,67,15),(5,0,31),(6,88,6),(9,20,165),(10,33,178),(19,198,183),(21,74,44),(12,134,149),(11,146,164),(17,181,48),(22,157,164),(24,52,159),(23,0,42),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,9,29),(18,86,18),(8,7,89),(16,157,49),(20,154,186),(14,92,72),(4,26,49),(3,13,34),(9,78,175),(10,98,196),(19,55,97),(21,145,180),(12,163,42),(11,167,34),(17,77,26),(22,68,109),(24,13,142),(23,0,52),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,28,29),(7,45,47),(18,46,149),(8,157,36),(16,193,84),(20,160,188),(15,42,23),(5,7,34),(6,89,11),(9,170,61),(10,22,116),(19,69,116),(21,102,128),(12,62,159),(11,7,86),(17,10,161),(22,16,56),(24,75,208),(23,0,53),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,88,15),(18,93,24),(8,9,95),(16,134,30),(20,73,105),(14,29,11),(4,66,94),(3,0,28),(9,75,174),(10,57,161),(19,197,24),(21,6,33),(12,139,24),(11,142,17),(17,83,35),(22,98,148),(24,186,85),(23,0,54),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,48,29),(18,98,76),(8,135,35),(16,19,125),(20,136,170),(15,0,78),(5,63,24),(6,68,36),(9,100,1),(10,125,26),(19,45,87),(21,1,31),(12,41,151),(11,117,20),(17,4,151),(22,71,129),(24,63,196),(23,0,55),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,22,27),(7,85,65),(18,136,120),(8,25,140),(16,148,55),(20,9,53),(14,35,25),(4,85,55),(3,90,55),(9,40,158),(10,194,93),(19,59,110),(21,152,187),(12,186,94),(11,155,55),(17,160,113),(22,171,24),(24,18,148),(23,0,56),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,28,29),(7,32,47),(18,106,82),(8,45,163),(16,192,96),(20,34,74),(15,59,45),(5,71,37),(6,99,61),(9,14,121),(10,3,107),(19,147,177),(21,90,121),(12,55,178),(11,35,169),(17,53,7),(22,110,172),(24,44,180),(23,0,57),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,16,24),(7,30,81),(18,108,83),(8,170,83),(16,184,91),(20,14,56),(15,83,76),(5,72,39),(6,60,39),(9,139,33),(10,113,21),(19,77,125),(21,104,135),(12,93,11),(11,0,120),(17,95,46),(22,121,177),(24,76,210),(23,0,58),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,14,12),(7,74,70),(18,21,27),(8,177,117),(16,69,177),(20,42,81),(15,70,63),(5,97,101),(6,29,38),(9,142,42),(10,60,182),(19,31,76),(21,65,110),(12,101,33),(11,57,2),(17,170,126),(22,11,84),(24,107,20),(23,0,59),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,26,18),(7,10,35),(18,168,4),(8,181,132),(16,95,12),(20,144,185),(13,4,3),(5,40,53),(6,44,57),(9,103,12),(10,10,121),(19,106,152),(21,24,73),(12,184,122),(11,158,83),(17,73,32),(22,78,150),(24,42,179),(23,0,60),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,25,12),(7,79,56),(18,25,37),(8,160,99),(16,169,77),(20,140,182),(14,76,68),(4,78,84),(3,25,35),(9,146,52),(10,29,148),(19,85,136),(21,99,130),(12,58,3),(11,125,53),(17,74,33),(22,32,107),(24,95,8),(23,0,61),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,13,7),(7,76,89),(18,26,40),(8,76,18),(16,163,73),(20,126,166),(14,0,93),(4,43,53),(3,58,70),(9,59,178),(10,147,53),(19,27,64),(21,112,150),(12,99,36),(11,65,15),(17,115,72),(22,37,118),(24,136,41),(23,0,62),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,21),(7,71,5),(18,33,47),(8,39,179),(16,141,62),(20,80,119),(14,86,82),(4,47,62),(3,72,86),(9,18,132),(10,77,0),(19,67,120),(21,154,195),(12,9,148),(11,147,77),(17,40,201),(22,61,143),(24,21,155),(23,0,63),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,16,24),(7,16,81),(18,164,12),(8,60,8),(16,183,100),(20,99,137),(15,9,4),(5,29,45),(6,80,95),(9,189,102),(10,97,13),(19,151,184),(21,93,125),(12,75,25),(11,30,193),(17,137,93),(22,3,82),(24,48,183),(23,0,64),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,58,11),(18,87,132),(8,188,161),(16,64,186),(20,104,141),(15,13,16),(5,60,8),(6,12,58),(9,107,26),(10,160,74),(19,39,89),(21,70,116),(12,123,85),(11,50,21),(17,51,13),(22,114,196),(24,110,24),(23,0,65),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,13,7),(7,64,89),(18,91,135),(8,174,149),(16,162,82),(20,201,49),(14,15,21),(4,36,93),(3,6,56),(9,111,29),(10,123,44),(19,93,146),(21,100,137),(12,81,50),(11,113,70),(17,157,118),(22,142,22),(24,98,17),(23,0,66),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,18),(7,2,21),(18,59,112),(8,79,50),(16,176,107),(20,161,199),(15,51,54),(5,87,55),(6,52,21),(9,163,81),(10,193,111),(19,157,189),(21,96,129),(12,103,73),(11,24,4),(17,20,185),(22,103,194),(24,53,187),(23,0,67),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,18),(7,41,21),(18,102,154),(8,51,33),(16,124,39),(20,58,98),(14,66,74),(4,48,17),(3,40,7),(9,186,110),(10,141,63),(19,11,47),(21,11,55),(12,13,188),(11,109,80),(17,134,97),(22,197,85),(24,193,102),(23,0,68),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_1 : List ℕ := [1759193, 1759403, 1761083, 1767675, 1768643, 1768853, 1768965, 1769483, 1770225, 1770533, 1777839, 1778415, 1778933, 1779983, 1920683, 1921635, 1921733, 1928325, 1929039, 1929293, 1929503, 1929615, 1930133, 1937775, 1938489, 1938953, 1939065, 1940325, 1940535, 1947225]
private def rows_ok_1 : PLift (checkRows orbitTable list_1 [
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,48,29),(18,142,76),(8,185,189),(16,153,89),(20,67,114),(14,57,79),(4,1,4),(3,82,88),(9,80,10),(10,14,151),(19,100,154),(21,101,143),(12,106,108),(11,100,101),(17,38,6),(22,31,140),(24,103,22),(23,0,69),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,22,27),(7,44,65),(18,143,78),(8,111,119),(16,146,85),(20,51,93),(14,89,6),(4,63,69),(3,19,30),(9,199,135),(10,130,56),(19,34,90),(21,115,164),(12,140,143),(11,51,54),(17,80,45),(22,35,146),(24,138,54),(23,0,70),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,25,12),(7,24,56),(18,158,89),(8,68,80),(16,116,48),(20,121,164),(14,12,26),(4,13,23),(3,18,32),(9,160,88),(10,32,174),(19,16,56),(21,13,61),(12,27,38),(11,96,108),(17,14,187),(22,92,199),(24,198,109),(23,0,71),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,11,27),(7,25,77),(18,34,156),(8,22,46),(16,52,2),(20,19,77),(15,7,26),(5,79,20),(6,71,17),(9,39,192),(10,145,82),(19,48,113),(21,76,122),(12,172,199),(11,33,60),(17,19,192),(22,104,23),(24,115,30),(23,0,72),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,22,27),(7,31,65),(18,38,167),(8,2,37),(16,145,97),(20,128,177),(14,8,28),(4,56,10),(3,62,15),(9,43,196),(10,108,48),(19,107,163),(21,103,153),(12,127,164),(11,88,132),(17,122,92),(22,137,43),(24,108,25),(23,0,73),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,21),(7,28,5),(18,39,169),(8,133,162),(16,139,92),(20,115,159),(14,32,50),(4,25,77),(3,3,49),(9,172,116),(10,20,169),(19,41,102),(21,118,168),(12,168,1),(11,38,74),(17,164,136),(22,144,49),(24,141,60),(23,0,74),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,19,9),(7,78,73),(18,165,126),(8,186,26),(16,1,137),(20,184,27),(15,74,2),(5,99,54),(6,94,41),(9,184,125),(10,96,37),(19,68,130),(21,7,59),(12,129,170),(11,68,116),(17,132,106),(22,57,182),(24,70,207),(23,0,75),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,22,15),(18,44,5),(8,86,131),(16,131,75),(20,61,113),(14,16,37),(4,29,82),(3,14,64),(9,127,72),(10,164,105),(19,92,150),(21,159,201),(12,65,111),(11,119,157),(17,87,63),(22,162,79),(24,26,165),(23,0,76),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,13,7),(7,64,89),(18,2,135),(8,116,151),(16,171,118),(20,88,133),(15,39,61),(5,5,69),(6,15,76),(9,94,34),(10,179,117),(19,166,0),(21,98,142),(12,146,189),(11,12,39),(17,186,156),(22,97,18),(24,59,199),(23,0,77),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,13,7),(7,12,89),(18,51,17),(8,88,136),(16,111,54),(20,181,25),(14,51,83),(4,68,27),(3,2,54),(9,124,69),(10,129,72),(19,20,65),(21,14,64),(12,47,92),(11,85,136),(17,100,71),(22,193,113),(24,201,114),(23,0,78),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,11,27),(7,40,77),(18,75,72),(8,41,113),(16,71,27),(20,189,45),(13,17,6),(5,82,80),(6,72,63),(9,185,140),(10,186,133),(19,131,181),(21,32,97),(12,64,136),(11,121,191),(17,3,180),(22,65,200),(24,56,197),(23,0,79),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,62,15),(18,60,58),(8,3,67),(16,194,140),(20,46,95),(15,19,46),(5,64,62),(6,70,66),(9,154,104),(10,191,146),(19,74,142),(21,9,63),(12,157,19),(11,61,143),(17,12,195),(22,165,90),(24,71,209),(23,0,80),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,28,29),(7,7,47),(18,103,105),(8,103,169),(16,128,80),(20,123,176),(14,59,91),(4,86,87),(3,91,92),(9,95,49),(10,49,9),(19,98,160),(21,161,2),(12,96,166),(11,105,184),(17,169,149),(22,50,191),(24,28,167),(23,0,81),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,87,29),(18,113,119),(8,106,175),(16,106,61),(20,41,92),(14,4,30),(4,30,33),(3,78,85),(9,91,44),(10,16,181),(19,23,78),(21,16,75),(12,69,145),(11,75,160),(17,182,158),(22,87,26),(24,202,118),(23,0,82),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,13,7),(7,50,89),(18,139,74),(8,141,66),(16,43,161),(20,48,148),(14,36,96),(4,88,96),(3,93,97),(9,35,159),(10,41,155),(19,179,70),(21,188,86),(12,30,174),(11,186,114),(17,5,60),(22,127,89),(24,55,2),(23,0,92),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,88,15),(18,110,24),(8,81,19),(16,78,197),(20,54,155),(15,84,47),(5,75,81),(6,62,78),(9,129,36),(10,173,76),(19,188,91),(21,133,29),(12,141,78),(11,23,176),(17,140,200),(22,77,36),(24,120,68),(23,0,93),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,19,9),(7,37,73),(18,151,80),(8,144,72),(16,26,136),(20,163,68),(14,81,34),(4,31,39),(3,79,89),(9,32,157),(10,8,120),(19,115,9),(21,39,158),(12,14,154),(11,159,84),(17,11,70),(22,161,132),(24,5,174),(23,0,94),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,24),(7,38,1),(18,23,141),(8,87,42),(16,166,83),(20,72,180),(15,71,34),(5,100,38),(6,31,74),(9,130,46),(10,115,36),(19,159,43),(21,107,5),(12,150,110),(11,82,41),(17,17,76),(22,174,156),(24,146,86),(23,0,95),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,17,29),(7,68,60),(18,170,123),(8,97,53),(16,191,112),(20,175,86),(13,5,16),(5,44,88),(6,46,100),(9,96,17),(10,55,189),(19,4,121),(21,66,181),(12,29,196),(11,190,148),(17,117,179),(22,30,12),(24,78,34),(23,0,96),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,16,24),(7,43,81),(18,29,152),(8,64,32),(16,63,179),(20,171,83),(14,77,39),(4,80,24),(3,29,69),(9,137,54),(10,79,5),(19,191,104),(21,127,27),(12,114,68),(11,152,110),(17,119,183),(22,195,180),(24,139,80),(23,0,97),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,18),(7,41,21),(18,30,154),(8,187,158),(16,56,175),(20,156,63),(14,1,71),(4,46,95),(3,60,12),(9,51,181),(10,200,114),(19,149,35),(21,141,41),(12,147,115),(11,99,58),(17,162,23),(22,201,187),(24,175,121),(23,0,98),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,13,7),(7,90,89),(18,155,117),(8,47,17),(16,109,28),(20,22,134),(15,36,10),(5,19,73),(6,45,103),(9,62,188),(10,67,197),(19,171,60),(21,34,156),(12,119,71),(11,135,91),(17,131,194),(22,128,105),(24,100,50),(23,0,99),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,34,29),(18,35,163),(8,154,125),(16,38,168),(20,109,5),(14,87,45),(4,50,6),(3,73,26),(9,6,136),(10,134,54),(19,185,83),(21,191,95),(12,51,23),(11,177,141),(17,84,148),(22,20,1),(24,57,4),(23,0,100),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,26,18),(7,23,35),(18,90,81),(8,104,94),(16,159,90),(20,132,43),(15,14,85),(5,65,49),(6,13,0),(9,101,27),(10,11,139),(19,164,52),(21,108,10),(12,179,165),(11,73,63),(17,102,165),(22,66,60),(24,149,91),(23,0,101),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,24),(7,51,1),(18,69,52),(8,114,109),(16,182,117),(20,33,146),(13,14,8),(5,103,95),(6,32,22),(9,65,198),(10,157,83),(19,8,128),(21,71,189),(12,49,45),(11,179,173),(17,1,67),(22,136,135),(24,79,36),(23,0,102),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,25,12),(7,24,56),(18,94,89),(8,4,1),(16,51,181),(20,11,129),(14,41,23),(4,12,5),(3,42,38),(9,22,162),(10,87,19),(19,155,44),(21,144,49),(12,177,169),(11,87,81),(17,42,112),(22,96,94),(24,176,124),(23,0,103),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,75,29),(18,48,43),(8,65,61),(16,104,33),(20,90,197),(15,81,60),(5,83,78),(6,30,23),(9,28,169),(10,167,95),(19,173,72),(21,35,162),(12,137,131),(11,129,122),(17,9,79),(22,25,17),(24,104,58),(23,0,104),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,28,29),(7,59,47),(18,64,63),(8,191,190),(16,74,15),(20,187,101),(15,53,29),(5,91,90),(6,56,55),(9,155,82),(10,39,180),(19,40,170),(21,124,25),(12,156,155),(11,47,46),(17,64,130),(22,59,58),(24,82,38),(23,0,105),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,16,24),(7,57,81),(18,67,68),(8,118,120),(16,70,10),(20,173,89),(15,77,55),(5,92,94),(6,26,27),(9,68,0),(10,154,85),(19,196,114),(21,138,40),(12,192,193),(11,10,11),(17,108,171),(22,69,70),(24,123,73),(23,0,106),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,14,12),(7,8,70),(18,140,8),(8,127,145),(16,151,98),(20,193,110),(15,57,44),(5,16,57),(6,96,25),(9,70,5),(10,101,43),(19,168,62),(21,111,15),(12,195,16),(11,62,92),(17,184,49),(22,170,181),(24,154,94),(23,0,107),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_2 : List ℕ := [1948193, 1948403, 1949033, 1950083, 1957643, 1959225, 1959435, 1959533, 1967093, 1967415, 1967933, 1968983, 1976289, 1977383, 1978335, 2118615, 2120183, 2127743, 2127953, 2129633, 2136225, 2137193, 2139083, 2146965, 2147483, 2148435, 2148533, 2155125, 2155839, 2156303]
private def rows_ok_2 : PLift (checkRows orbitTable list_2 [
  [(0,0,0),(0,1,0),(1,3,5),(2,25,12),(7,13,56),(18,146,15),(8,102,134),(16,50,196),(20,94,3),(14,58,44),(4,3,38),(3,84,27),(9,74,11),(10,65,12),(19,200,123),(21,131,37),(12,161,185),(11,134,163),(17,82,153),(22,192,0),(24,144,89),(23,0,108),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,13,7),(7,12,89),(18,147,17),(8,21,43),(16,41,190),(20,82,192),(14,90,80),(4,67,11),(3,22,59),(9,195,138),(10,188,124),(19,161,53),(21,151,57),(12,194,18),(11,78,112),(17,125,199),(22,198,4),(24,178,129),(23,0,109),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,21),(7,4,5),(18,153,20),(8,180,10),(16,31,173),(20,26,142),(14,78,55),(4,71,18),(3,37,75),(9,156,93),(10,118,58),(19,190,108),(21,196,105),(12,102,128),(11,156,189),(17,50,124),(22,14,29),(24,61,10),(23,0,110),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,16,24),(7,84,81),(18,162,32),(8,182,16),(16,17,152),(20,147,62),(14,13,97),(4,15,57),(3,20,68),(9,152,90),(10,84,30),(19,129,29),(21,45,174),(12,77,118),(11,133,168),(17,61,133),(22,46,63),(24,7,184),(23,0,111),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,13,7),(7,90,89),(18,41,117),(8,122,172),(16,40,3),(20,157,79),(14,9,3),(4,59,45),(3,63,48),(9,38,197),(10,165,110),(19,5,134),(21,132,43),(12,183,34),(11,127,188),(17,167,41),(22,86,122),(24,147,92),(23,0,112),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,18),(7,27,21),(18,6,85),(8,23,84),(16,67,21),(20,117,29),(15,40,33),(5,9,102),(6,18,10),(9,87,37),(10,24,187),(19,49,182),(21,126,36),(12,200,57),(11,32,94),(17,30,107),(22,54,88),(24,88,46),(23,0,113),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,25,12),(7,24,56),(18,7,89),(8,148,6),(16,60,18),(20,97,8),(15,68,65),(5,10,4),(6,90,86),(9,4,167),(10,138,94),(19,3,133),(21,139,56),(12,31,97),(11,199,48),(17,69,146),(22,62,93),(24,127,77),(23,0,114),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,18),(7,69,21),(18,56,134),(8,0,58),(16,11,160),(20,2,127),(14,53,46),(4,72,64),(3,4,95),(9,118,71),(10,185,132),(19,138,36),(21,48,177),(12,104,173),(11,123,192),(17,143,21),(22,152,183),(24,12,190),(23,0,115),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,75,29),(18,101,43),(8,138,20),(16,37,8),(20,12,139),(14,47,49),(4,21,51),(3,46,76),(9,9,182),(10,51,15),(19,10,143),(21,136,52),(12,4,86),(11,115,201),(17,47,129),(22,189,28),(24,150,99),(23,0,116),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,30,15),(7,26,39),(18,65,0),(8,123,5),(16,86,46),(20,75,194),(15,20,24),(5,67,98),(6,73,5),(9,148,105),(10,38,4),(19,186,111),(21,42,175),(12,6,91),(11,93,195),(17,59,139),(22,120,166),(24,113,67),(23,0,117),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,19,9),(7,66,73),(18,107,53),(8,13,107),(16,23,187),(20,151,78),(14,61,67),(4,91,28),(3,94,31),(9,89,53),(10,106,66),(19,199,126),(21,198,114),(12,144,35),(11,140,22),(17,15,99),(22,9,53),(24,64,23),(23,0,118),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,25,12),(7,53,56),(18,115,73),(8,15,110),(16,5,167),(20,71,190),(14,5,7),(4,32,73),(3,80,23),(9,85,47),(10,71,35),(19,144,46),(21,51,183),(12,126,22),(11,111,3),(17,27,111),(22,39,91),(24,16,194),(23,0,119),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,23,1),(7,82,42),(18,130,111),(8,173,93),(16,164,135),(20,87,1),(13,9,13),(5,48,22),(6,48,28),(9,150,119),(10,127,99),(19,26,167),(21,80,202),(12,142,59),(11,144,45),(17,128,16),(22,124,185),(24,87,51),(23,0,120),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,49,15),(18,166,145),(8,30,153),(16,20,195),(20,6,138),(14,10,20),(4,52,34),(3,74,53),(9,60,30),(10,1,177),(19,1,139),(21,199,119),(12,175,88),(11,131,36),(17,101,188),(22,111,176),(24,65,27),(23,0,121),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,87,29),(18,127,119),(8,176,101),(16,45,25),(20,13,143),(15,56,72),(5,33,18),(6,43,35),(9,153,123),(10,126,100),(19,15,153),(21,146,68),(12,72,7),(11,185,97),(17,36,123),(22,55,126),(24,133,83),(23,0,122),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,18),(7,55,21),(18,157,71),(8,165,156),(16,9,133),(20,57,31),(15,37,79),(5,27,6),(6,49,37),(9,57,190),(10,122,47),(19,57,32),(21,79,47),(12,167,153),(11,166,151),(17,176,138),(22,83,179),(24,143,125),(23,0,132),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,30,15),(7,80,39),(18,45,124),(8,59,52),(16,119,42),(20,55,28),(14,24,64),(4,97,83),(3,61,50),(9,200,133),(10,153,80),(19,14,194),(21,84,58),(12,82,74),(11,180,174),(17,141,110),(22,6,106),(24,40,32),(23,0,133),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,28,29),(7,86,47),(18,96,28),(8,194,14),(16,149,93),(20,64,44),(14,17,70),(4,41,70),(3,10,36),(9,98,31),(10,27,171),(19,105,75),(21,171,148),(12,187,5),(11,175,194),(17,44,18),(22,45,163),(24,181,170),(23,0,134),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,16,24),(7,84,81),(18,97,32),(8,126,142),(16,143,87),(20,50,21),(14,42,94),(4,14,40),(3,44,71),(9,15,164),(10,142,75),(19,38,22),(21,185,166),(12,21,37),(11,126,145),(17,88,58),(22,51,169),(24,211,205),(23,0,135),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,19,9),(7,66,73),(18,107,53),(8,78,107),(16,113,53),(20,120,96),(14,69,18),(4,54,89),(3,43,77),(9,176,115),(10,45,192),(19,18,201),(21,88,62),(12,109,133),(11,171,196),(17,25,197),(22,108,19),(24,43,35),(23,0,136),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,24),(7,67,1),(18,144,125),(8,31,71),(16,47,4),(20,17,0),(15,58,18),(5,25,93),(6,98,59),(9,63,8),(10,158,102),(19,50,33),(21,140,123),(12,44,87),(11,98,153),(17,29,0),(22,125,38),(24,188,177),(23,0,137),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,16,24),(7,72,81),(18,150,133),(8,11,56),(16,142,99),(20,124,112),(14,60,22),(4,7,79),(3,87,57),(9,66,16),(10,119,70),(19,112,88),(21,173,157),(12,10,52),(11,165,5),(17,127,104),(22,151,74),(24,182,172),(23,0,138),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,49,15),(18,166,145),(8,98,153),(16,108,57),(20,179,162),(14,14,75),(4,19,2),(3,24,8),(9,147,92),(10,137,90),(19,21,7),(21,91,72),(12,130,190),(11,162,8),(17,109,81),(22,2,139),(24,45,37),(23,0,139),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,9,29),(18,171,18),(8,12,96),(16,189,144),(20,40,24),(15,75,41),(5,2,30),(6,97,16),(9,171,128),(10,2,166),(19,81,58),(21,83,67),(12,28,117),(11,138,14),(17,24,2),(22,178,119),(24,151,140),(23,0,140),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,22,27),(7,44,65),(18,49,78),(8,111,192),(16,127,85),(20,122,111),(14,19,88),(4,35,60),(3,17,41),(9,117,76),(10,62,25),(19,101,82),(21,17,4),(12,181,54),(11,178,43),(17,178,159),(22,73,10),(24,93,84),(23,0,141),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,16,24),(7,84,81),(18,11,32),(8,48,147),(16,155,122),(20,125,118),(15,69,35),(5,13,46),(6,91,20),(9,201,168),(10,198,156),(19,118,99),(21,182,169),(12,80,176),(11,18,103),(17,114,96),(22,21,167),(24,169,164),(23,0,142),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,28,29),(7,32,47),(18,61,82),(8,115,195),(16,103,65),(20,36,20),(14,54,27),(4,75,9),(3,5,33),(9,112,73),(10,31,199),(19,25,17),(21,94,78),(12,158,39),(11,150,26),(17,191,168),(22,100,42),(24,49,39),(23,0,143),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,14,12),(7,33,70),(18,100,148),(8,55,168),(16,36,16),(20,145,135),(15,50,27),(5,43,3),(6,51,19),(9,2,177),(10,140,109),(19,63,51),(21,147,134),(12,84,201),(11,76,197),(17,193,175),(22,123,75),(24,192,185),(23,0,144),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,26,18),(7,63,35),(18,79,128),(8,63,178),(16,66,32),(20,52,39),(13,0,15),(5,89,58),(6,81,40),(9,173,145),(10,81,52),(19,141,127),(21,113,106),(12,180,79),(11,181,71),(17,91,78),(22,184,141),(24,130,122),(23,0,145),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,13,7),(7,36,89),(18,104,159),(8,164,73),(16,132,105),(20,30,15),(14,84,52),(4,90,58),(3,83,51),(9,126,97),(10,18,195),(19,54,42),(21,193,179),(12,83,2),(11,89,6),(17,135,121),(22,154,102),(24,0,212),(23,0,146),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_3 : List ℕ := [2156415, 2156933, 2157675, 2165289, 2165865, 2167125, 2174025, 2174993, 2175203, 2175315, 2175833]
private def rows_ok_3 : PLift (checkRows orbitTable list_3 [
  [(0,0,0),(0,1,0),(1,10,5),(2,22,27),(7,85,65),(18,70,120),(8,29,146),(16,180,150),(20,103,91),(15,21,3),(5,70,36),(6,79,42),(9,141,108),(10,92,59),(19,86,71),(21,85,77),(12,48,171),(11,130,28),(17,105,89),(22,76,27),(24,156,145),(23,0,147),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,21),(7,28,5),(18,109,169),(8,133,38),(16,123,92),(20,183,172),(14,63,38),(4,0,65),(3,96,65),(9,83,55),(10,163,131),(19,109,95),(21,19,8),(12,198,112),(11,170,64),(17,62,43),(22,173,133),(24,96,90),(23,0,148),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,16,24),(7,72,81),(18,77,133),(8,152,62),(16,154,130),(20,200,195),(15,82,64),(5,77,52),(6,102,77),(9,50,24),(10,176,150),(19,174,169),(21,170,163),(12,60,191),(11,49,182),(17,154,142),(22,115,72),(24,135,128),(23,0,149),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,14,12),(7,46,70),(18,131,62),(8,85,28),(16,59,35),(20,116,108),(13,10,7),(5,50,66),(6,53,64),(9,144,120),(10,183,162),(19,148,140),(21,117,109),(12,197,138),(11,172,102),(17,174,166),(22,81,44),(24,132,126),(23,0,150),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,21),(7,71,5),(18,121,47),(8,40,184),(16,174,158),(20,165,158),(15,66,48),(5,28,41),(6,50,67),(9,106,86),(10,190,170),(19,94,84),(21,89,82),(12,70,20),(11,118,52),(17,190,177),(22,175,147),(24,157,152),(23,0,151),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,18),(7,55,21),(18,129,71),(8,165,121),(16,147,133),(20,65,59),(15,30,17),(5,35,59),(6,83,1),(9,21,3),(10,61,46),(19,180,172),(21,172,167),(12,90,40),(11,37,200),(17,37,31),(22,5,188),(24,137,134),(23,0,152),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,23,1),(7,3,42),(18,50,13),(8,92,57),(16,29,22),(20,69,66),(15,38,31),(5,68,17),(6,14,69),(9,149,134),(10,128,112),(19,79,73),(21,155,149),(12,135,105),(11,59,31),(17,152,150),(22,116,95),(24,200,195),(23,0,153),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,9,29),(18,55,18),(8,70,44),(16,129,121),(20,169,167),(14,40,33),(4,42,8),(3,11,66),(9,151,143),(10,91,78),(19,137,132),(21,178,176),(12,98,61),(11,128,90),(17,57,52),(22,145,130),(24,191,189),(23,0,154),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,22,27),(7,6,65),(18,57,19),(8,193,171),(16,126,115),(20,153,149),(14,73,62),(4,16,74),(3,45,9),(9,64,56),(10,6,201),(19,66,61),(21,197,194),(12,132,107),(11,67,40),(17,103,94),(22,149,138),(24,3,1),(23,0,155),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,30,15),(7,54,39),(18,10,137),(8,54,34),(16,172,165),(20,18,16),(15,11,5),(5,86,51),(6,34,101),(9,77,67),(10,73,69),(19,103,96),(21,92,87),(12,100,66),(11,104,69),(17,68,65),(22,67,52),(24,160,158),(23,0,156),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,19,9),(7,92,73),(18,66,22),(8,159,139),(16,110,102),(20,107,102),(14,48,43),(4,20,81),(3,52,21),(9,23,13),(10,149,136),(19,122,119),(21,21,20),(12,43,17),(11,149,124),(17,28,22),(22,168,158),(24,105,101),(23,0,157),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rows_ok_0.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_1.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_2.down) (checkRows_sound orbitTable_ok rows_ok_3.down)))

end A249609CertH2

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 :=
  A249609CertH2.all_rows
