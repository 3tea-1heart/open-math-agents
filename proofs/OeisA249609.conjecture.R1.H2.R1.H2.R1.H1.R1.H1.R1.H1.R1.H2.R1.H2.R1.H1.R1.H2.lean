import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-!
# Shared-orbit binary long-division parity certificate for `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2`

Verifies all 98 column-22 residue rows in `H2` via folded `2^22`-bit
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
private def orb3 : Orbit := (359286283125, 292992981359, [
  (5103000,255664536359,0), (6476400,158679706109,0), (7012861,133369454143,0), (7875961,210342090268,1), (8177400,265998985484,0), (9280861,60267916018,1),
  (11056500,92352589484,1), (19517400,262888281734,0), (21187861,125592694768,0), (22321861,268685067268,1), (23184961,345657703393,1), (23455861,52491156643,1),
  (23739361,88264249768,0), (24097500,196561165109,1), (30334500,230778906359,0), (30573900,62247889859,1), (30618000,69022311359,1), (34228861,334009846018,0),
  (35154000,355207056359,1), (35437500,193450461359,0), (36496861,260908307893,1), (41674500,227668202609,0), (47269861,183140714143,0), (47911500,261885943859,1),
  (48195000,100129348859,0), (49266961,43919439643,0), (49821361,145812269143,0), (49851900,200674206734,1), (54387900,127572668609,1), (54671400,325102356734,1),
  (58968000,61245551984,1), (59460361,284238586018,1), (60323461,1924939018,0), (60594361,68044675393,0), (61173961,109244218393,0), (61457461,145017311518,1),
  (62591461,288109684018,0), (65488500,292992981359,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 120976468306, [
  (5769839,24412837103,0), (10280639,331715804228,1), (11414639,127964708603,0), (12272400,182015388556,1), (12757500,27655355806,1), (12857339,277935192728,0),
  (14816639,235283987978,0), (15950639,31532892353,0), (17293500,194078006431,0), (21904139,129520060478,0), (21929339,85071560228,0), (23814000,186301247056,0),
  (25596900,244229463556,1), (26440139,33088244228,0), (28350000,352723897681,1), (29558639,101523726728,0), (30976139,295942711103,0), (31001339,251494210853,1),
  (34385400,140020887931,0), (36086400,247340167306,1), (36653400,43589071681,1), (38630639,267946377353,1), (38839500,355834601431,1), (38921400,306443538556,1),
  (40048139,103079078603,1), (41490839,253049562728,0), (43942500,318506156431,0), (46026839,156617746478,0), (48578339,147285635228,0), (52164000,58762393306,0),
  (54432000,321616860181,1), (56207639,163737801728,1), (56700000,225185043931,0), (57267000,21433948306,1), (60467400,108913850431,1), (60743639,67305985478,0),
  (63220500,217408284556,1), (65488500,120976468306,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 298646370331, [
  (225900,322974048706,1), (550019,205653958703,1), (567000,94895274706,0), (718200,280085837956,0), (775019,150969761828,0), (937559,331349103278,0),
  (1208459,272695055903,1), (2625959,107827757153,1), (2986200,183654021706,1), (4056059,40498302653,0), (5443319,826460828,0), (5473559,234917287028,1),
  (5707919,252689774453,0), (5744459,176263239653,0), (6213719,215988407828,1), (6520500,290869610956,0), (7161959,11395940903,0), (8025059,225585175778,1),
  (8429400,24074919331,0), (9979319,263680927703,0), (10198800,352041847081,0), (10489500,301757074081,0), (10644480,186184060756,0), (10697400,286929386206,1),
  (10749719,119556591578,0), (11056500,98005978456,1), (11879280,141666433756,0), (12345480,293503340131,1), (12466800,255610030831,0), (13324500,1574162206,1),
  (13550400,25901840581,1), (13580280,248985713131,1), (14147280,45234617506,1), (14515319,167249111453,1), (14779919,59826141953,0), (15285719,23124775328,0),
  (15932819,2381812703,0), (16233959,177818591528,1), (16310700,245868096706,0), (16415280,308089084381,1), (17097059,32721543278,1), (18484319,352335984578,0),
  (18578700,149436280456,1), (18785459,168486480278,0), (18918900,27185623081,1), (19315919,322680608828,0), (20468819,265236279578,0), (21133980,189294764506,0),
  (21470519,115196668703,1), (21546000,101116682206,0), (21602819,61485183953,1), (21633059,295576010153,1), (22888019,309615653078,0), (23401980,92862948256,0),
  (23814000,4684865956,0), (24021900,349143461206,0), (24381000,160220053456,1), (24636780,48345321256,0), (26006519,18764852453,0), (26138819,324339650828,0),
  (26169059,199144193903,1), (26236980,151966319506,0), (26307900,291867011206,0), (26649000,63788237206,1), (26800200,248978800456,0), (26904780,311199788131,1),
  (27424019,213183836828,0), (27556319,159472352078,1), (27857459,334909130903,1), (28059300,221392289581,1), (28333019,64116938078,0), (28893719,93115609703,1),
  (30542519,281619319328,1), (30674819,227907834578,1), (31960019,116752020578,0), (32092319,63040535828,1), (32602500,259762573456,0), (34286519,162104106203,1),
  (34303500,7795569706,0), (34458480,251508839506,1), (35078519,185187503078,0), (35241059,6280561403,1), (35475419,24053048828,1), (35693280,206991212506,1),
  (35981219,346637965328,0), (36159480,358828118881,0), (36628319,325895002703,0), (36779400,255822348706,1), (37792559,356234733278,0), (38548800,224502993331,0),
  (39406500,329753407831,0), (39614519,88755686828,0), (39746819,35044202078,1), (40011419,286907515703,1), (40124700,311192875456,0), (40816800,128071177081,0),
  (41383800,283606364581,1), (41428919,122040216953,1), (41465459,45613682153,0), (43746059,94935618278,1), (44282819,297898668953,0), (44547419,190475699453,0),
  (44660700,118329242956,1), (45000900,355364868706,0), (45053219,153774332828,0), (45567900,151613773081,0), (45568019,186742854953,1), (45964919,25608400703,0),
  (46001459,308468149028,1), (46477019,37675956203,0), (47268900,258933052456,0), (47286900,298088418706,0), (47418959,143600850278,1), (47628000,70009644706,1),
  (47853900,94337323081,0), (48119519,177410743703,0), (48195000,225544832206,0), (48251819,123699258953,0), (49483980,61755910756,1), (49589219,57342516578,0),
  (49605300,23862601456,0), (49970459,134268739028,0), (50103900,318036423706,1), (50236319,36599553953,1), (50463000,129113015956,0), (50500919,288462867578,0),
  (51013019,300530423078,1), (51954959,47169034028,1), (52318980,120859282006,1), (53449200,14120667331,1), (53553780,76341655006,1), (54141300,190285252081,1),
  (55542719,155329684703,0), (55717200,276975134206,0), (55821780,339196121881,1), (56966519,39231308078,1), (57323819,290121909578,1), (57985200,180543317956,1),
  (58325400,58292660581,0), (58661219,223765167203,0), (59572919,95599235078,1), (59973480,64866614506,1), (60078719,58897868453,1), (60085019,107666790578,1),
  (60540480,220401802006,1), (60952500,132223719706,1), (61178400,156551398081,0), (61775280,175884175006,0), (61890059,68494636403,0), (62808480,123969985756,1),
  (63428400,20964215581,0), (63476280,283203454381,1), (64043280,79452358756,1), (64630800,193395955831,1), (65008559,136930118903,1), (65147400,167438861206,1),
  (65197800,348931143331,1), (65488500,298646370331,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 152363180818, [
  (198900,255021342193,1), (283500,188136273943,1), (724320,282996937918,1), (1568520,165965350168,0), (2123100,308485945693,0), (2141820,102576120418,0),
  (2183400,146146710943,0), (2406600,344259038818,0), (2419020,273284629543,1), (2466900,181919804068,0), (2702520,309057722668,1), (3090719,86553184334,1),
  (3374219,284082872459,1), (3491399,35185096409,0), (3600900,325012176568,1), (3836520,92863812043,0), (4016700,42145515568,0), (4860119,8849779709,0),
  (5150700,185237888068,1), (5320919,275165521709,0), (5923199,340310570909,1), (6206699,178553975909,0), (6284700,328330260568,0), (7624199,88343567159,0),
  (7777019,268731796334,1), (8193719,49224739334,0), (8779500,68275427068,0), (9194519,178521387584,1), (9396119,295034524709,0), (9611219,318300613709,0),
  (9679619,133277929709,1), (10140419,40307388584,1), (11047619,25687080959,1), (12160199,15242029034,0), (13239900,104152210318,1), (13475520,231290128918,1),
  (13861199,122561308409,1), (14048820,167900899168,1), (14090400,211471489693,0), (14147219,245199075584,0), (14430719,83442480584,1), (14831399,32074392659,1),
  (14899320,275220178543,1), (15876000,359224980193,0), (16581600,336482279443,0), (16641900,174143044693,1), (16660919,272054817959,0), (18191700,34368756193,0),
  (18680699,246989458409,1), (19325700,177461128693,0), (19552500,349794116443,0), (20251019,337167278834,1), (20534519,175410683834,0), (20951219,315189909959,0),
  (22104000,312465671443,0), (22485899,335368008284,1), (22897919,306272559209,1), (23181419,144515964209,0), (23521619,94122563459,1), (25955820,233225677918,1),
  (26516520,80420997043,1), (26771519,209628425084,0), (26806320,340544957293,0), (27256619,164384967209,1), (27305399,100509875159,0), (27354600,258714685693,1),
  (27367020,187740276418,1), (27414900,96375450943,1), (27650520,223513369543,1), (28624619,56794118459,0), (29622600,185613147568,0), (29682900,23273912818,0),
  (29737199,46349066534,1), (29966400,59047005943,0), (30020699,243878754659,0), (30098700,99693534943,1), (31591019,334056575084,0), (32007719,114549518084,0),
  (32366700,26591996818,1), (32408399,63181430159,1), (32593500,198924984568,0), (33425219,24339109334,0), (33825899,332257304534,1), (34237919,303161855459,0),
  (35145000,161596539568,1), (36257699,278096495909,0), (37828019,8988033209,0), (38111519,206517721334,1), (38645399,97399171409,0), (38713320,46583452918,0),
  (38996820,82356546043,0), (39690000,130588254568,0), (39945719,256086538709,1), (40130820,225448918543,1), (40346399,204718450784,0), (40395600,107845553818,0),
  (40455900,304792602193,1), (40474919,337379596709,0), (40691520,72644237668,1), (40758419,175623001709,1), (41098619,125229600959,0), (41529600,250937926318,0),
  (41589900,88598691568,0), (41674500,21713623318,1), (41825520,215736610168,1), (41873400,124371784693,1), (41958000,57486716443,1), (42778199,150557642159,0),
  (43007400,267464157193,0), (43139700,308110686193,0), (44273700,91916775568,0), (44348519,240735462584,0), (44550119,357248599709,0), (44882399,131616912659,1),
  (45634500,48055852693,0), (45918000,83828945818,1), (45918119,249657750959,0), (46201619,87901155959,1), (46768500,191148225193,0), (46995419,209840742959,1),
  (47597699,274985792159,1), (47619119,356977030334,0), (48186000,10727407693,0), (50869019,113196608834,1), (51002219,55446146834,1), (51285719,252975834959,0),
  (51402899,4078058909,1), (52037820,290773697293,1), (52438619,122118897209,1), (52488119,139499337209,1), (53171820,74579786668,1), (53496900,153923470318,1),
  (53780400,189696563443,1), (54118199,147446938409,0), (54570600,100068794443,1), (54589320,253445252293,1), (54914400,332788935943,0), (54999000,265903867693,0),
  (55150020,100640571418,1), (55704600,243161166943,0), (55821719,179874296834,0), (55988100,278934260068,0), (56105219,18117701834,1), (56180700,157241554318,1),
  (56284020,243732943918,1), (58335419,206730039209,0), (58675619,156336638459,1), (58959119,353866326584,1), (60093000,76052186443,1), (61227000,219144558943,1),
  (62058719,214092038084,0), (62342219,52335443084,0), (62410619,226599042209,1), (62459399,162723950159,1), (63759719,321411317459,0), (63778619,119008193459,0),
  (64160399,270043229534,1), (65488500,152363180818,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 150327582749, [
  (22799,637543521787,0), (38880,588341333924,0), (45360,837793111499,0), (61560,932074098299,0), (90839,623794211212,0), (129600,904575477149,1),
  (181440,782795869199,0), (181559,252562825687,0), (220320,162112706099,0), (249480,755297248049,0), (249599,238813515112,1), (265680,849578234849,0),
  (272160,40333098149,0), (294840,384065862524,0), (340200,12834476999,1), (340319,926279043862,0), (385560,700300005749,0), (408240,1044032770124,0),
  (408359,912529733287,1), (424440,79616842649,0), (453600,672801384599,0), (476280,1016534148974,0), (492480,52118221499,1), (498960,301569999074,1),
  (499079,541298347762,0), (521640,645302763449,1), (544320,989035527824,0), (560520,24619600349,0), (567119,527549037187,0), (589680,617804142299,0),
  (612360,961536906674,0), (628560,1055817893474,0), (635040,246572756774,0), (657839,156317651662,1), (680400,934038285524,1), (703080,219074135624,1),
  (719280,313355122424,0), (725879,142568341087,1), (748440,906539664374,1), (771120,191575514474,1), (787320,285856501274,1), (816480,879041043224,1),
  (816599,830033869837,0), (832680,973322030024,1), (839160,164076893324,0), (861840,507809657699,1), (884520,851542422074,1), (884639,816284559262,0),
  (907200,136578272174,0), (923400,230859258974,0), (946080,574592023349,1), (975240,109079651024,0), (975359,445053173737,0), (1014120,547093402199,0),
  (1043280,81581029874,1), (1043399,431303863162,0), (1065960,425313794249,0), (1082160,519594781049,0), (1088640,769046558624,1), (1104840,863327545424,1),
  (1111320,54082408724,0), (1134119,60072477637,0), (1150200,492096159899,0), (1156680,741547937474,0), (1202040,370316551949,1), (1202159,46323167062,0),
  (1218240,464597538749,1), (1224720,714049316324,0), (1247400,1057782080699,1), (1286280,437098917599,1), (1292879,733788695812,1), (1308960,780831681974,1),
  (1315440,1030283459549,0), (1338120,315319309649,0), (1360800,659052074024,0), (1360919,720039385237,0), (1377000,753333060824,1), (1422360,382101675299,0),
  (1428840,631553452874,0), (1445040,725834439674,1), (1451520,975286217249,1), (1451639,348807999712,1), (1474200,260322067349,0), (1513080,698335818524,1),
  (1519560,947787596099,1), (1519679,335058689137,1), (1542240,232823446199,1), (1564920,576556210574,0), (1581120,670837197374,0), (1610280,205324825049,0),
  (1610399,1022524217887,0), (1632960,549057589424,0), (1678439,1008774907312,0), (1717200,615839955074,1), (1746360,150327582749,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 112206875162, [
  (145800,577345963037,1), (1360681,291177647524,0), (2940181,668461573774,0), (5103000,224192210162,1), (6228781,94225661524,1), (7664220,311194150187,0),
  (7929781,168882551524,0), (8043181,892432243774,0), (8164800,291383411162,0), (9015181,627133652524,1), (9185400,313780478162,1), (9525481,649530719524,1),
  (9705420,355988284187,1), (10375981,686859164524,0), (16431660,257227883987,1), (17860500,504155547662,0), (18249181,262514734399,0), (18516600,980493169037,1),
  (19099681,299843179399,0), (19221181,1075074992524,0), (19391400,537751148162,1), (19731481,19613210149,1), (19911420,579958954187,0), (22462920,635951621687,0),
  (23109300,3421121162,1), (23473800,627339416162,1), (27565920,747936956687,0), (31978681,557142818149,1), (33169500,840111552662,1), (33271560,626779489487,1),
  (33339481,616868330149,0), (33558181,934426744399,1), (34530181,669128153149,1), (35721000,896104220162,1), (35866800,283384458662,1), (36377100,294582992162,0),
  (38374560,738764824487,0), (38547781,434847722149,0), (39633181,893098823149,1), (40143481,915495890149,0), (40824000,1008089555162,0), (40833720,1039098827687,0),
  (41099281,546833057149,0), (43545481,1064809670149,0), (45927000,42216040787,1), (47287681,151195978774,0), (48648481,210921490774,1), (48753781,882789062149,1),
  (49839181,263181313774,1), (50529420,174012114812,0), (51030000,154201375787,0), (51132060,1018728161987,0), (52152660,1041125228987,1), (54707281,66229327774,1),
  (54942181,487151983774,1), (55112400,243789643787,0), (56235060,52854647612,1), (56408281,140886217774,1), (57493681,599137318774,0), (58694220,353188650812,0),
  (60045181,711122653774,0), (62358660,187237049612,0), (62596681,823107988774,1), (64062781,476842222774,1), (64443600,910502334662,1), (65318400,467760313787,0),
  (66508981,994818835774,1), (68389920,565960787312,1), (68890500,546150048287,0), (68992560,332817985112,0), (69036300,1011289136162,1), (69400800,557348581787,0),
  (71587800,1067281803662,0), (71952300,613341249287,1), (72681181,495817515649,0), (72802681,193190479399,1), (73312981,215587546399,1), (73492920,677946122312,1),
  (74163481,252915991399,1), (75116160,467200387112,1), (75354181,305175814399,1), (77670781,1074097342774,0), (77905681,417161149399,1), (79485181,794445075649,0),
  (80219160,579185722112,1), (80967481,551543551399,1), (81648000,826113385787,0), (81657720,857122658312,1), (81817981,588871996399,0), (82158300,837311919287,1),
  (83178900,859708986287,0), (85325281,332194498399,1), (86751000,938098720787,1), (90663181,977087824399,1), (91854000,1050084055787,1), (92979781,668150503399,0),
  (93214681,11214310024,1), (95644681,425826681274,0), (95766181,123199645024,0), (96276481,145596712024,0), (96456420,104021280437,0), (98079660,971134394612,1),
  (99678481,294910492024,0), (100164600,616540830287,1), (101039400,173798809412,1), (102162060,1060722662612,1), (104621220,283197816437,0), (104757300,717327631787,0),
  (104886781,112889884024,1), (105121800,263387077412,0), (111075181,795111655024,0), (111585481,817508722024,1), (112368060,206834483237,0), (113626681,907096990024,0),
  (114316920,495969952937,1), (115943281,598159669024,1), (117879300,543350414912,1), (120090481,112934322649,0), (120195781,784801894024,1), (120309181,430492736899,1),
  (121281181,165194145649,1), (122472000,644137216412,0), (123128100,42615988412,1), (124522920,719940622937,0), (126149281,1046101009024,1), (126262681,691791851899,0),
  (126384181,389164815649,1), (127575000,756122551412,0), (127963681,766448741899,1), (128085300,767321084912,0), (128935681,501150150649,0), (129105900,789718151912,0),
  (130228560,598783155737,0), (133917181,1027747856899,0), (134038681,725120820649,0), (135399481,784846332649,0), (135504781,378855054649,1), (135618181,24545897524,1),
  (136590181,837106155649,1), (137280420,999903960437,0), (138903660,789158225237,0), (140332500,1036085888912,1), (140988600,434564660912,1), (142986060,878746493237,1),
  (143159281,714811059649,0), (144244681,95203311274,0), (144754981,117600378274,1), (146091600,546549995912,0), (148089060,990731828237,0), (149109660,1013128895237,1),
  (149226181,621801017524,1), (151661160,1069121562737,1), (151899181,431159316274,0), (155641500,294183044537,1), (156297600,770520665912,0), (158295060,136843648862,0),
  (158468281,308864220274,1), (158581681,1032413912524,0), (159553681,767115321274,0), (160890300,871307467412,0), (160914481,826840833274,1), (163806300,473359580537,1),
  (165166981,1013483058274,0), (166122781,644820225274,0), (169929900,607741982537,1), (173511720,717140989562,1), (173890681,626467073149,1), (174012300,697330250537,1),
  (174158100,84610489037,0), (174862681,361168481899,1), (175372981,383565548899,0), (176223481,420893993899,0), (179727660,607182055862,0), (179844181,887766188149,0),
  (180475981,607536218899,1), (183207420,929913126062,1), (183708000,910102387037,0), (184830660,719167390862,1), (185068681,809109821899,1), (186269220,997104327062,0),
  (186915600,364573826537,0), (187790400,999690655037,1), (188913060,808755658862,0), (190171681,1033080491899,1), (190681981,1055477558899,1), (191872800,11420073662,1),
  (192893400,33817140662,0), (195036660,943138060862,1), (196465500,112206875162,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 2419326641813, [
  (1316401,819458065126,0), (2235060,3198954916238,1), (5103000,473581446188,1), (6657660,1081498873613,1), (7734841,394349290651,0), (8698741,1958722206526,1),
  (10660680,1445015713838,0), (14811001,85643050501,0), (14856480,2503899270338,1), (15763680,2732847066338,0), (32671501,2633309421751,0), (35615160,1922277658613,1),
  (36496861,1043096926726,1), (38620260,2680667232863,1), (43229041,3219490436401,0), (45610560,1211215219988,0), (54897901,1995304082626,1), (55136160,381590529863,1),
  (58684500,1061504454938,0), (60919560,1841132729363,1), (61089541,2533580259526,1), (62280241,3134568224026,1), (65342160,2957253234863,0), (68890500,403590611813,0),
  (72217861,2904853121101,0), (80949661,3000662796601,1), (86298480,1132078916588,1), (97037341,198374954401,0), (98001241,1762747870276,0), (98810161,2314752619726,1),
  (107057160,550457304863,1), (107938861,1533032767351,1), (108150541,1496160558901,0), (108479401,3171150100126,1), (109398060,1141224385613,0), (116670661,1628842442851,1),
  (118923660,311599695488,0), (119604060,483310542488,1), (122472000,991513620563,0), (124026660,1599431047988,1), (125799361,847122590476,1), (127575000,2279344973063,0),
  (128312100,2465365057313,1), (132531541,3023516100151,1), (132678000,333599777438,1), (132758341,2060131148776,0), (133132680,17202692588,0), (133415100,519619861688,0),
  (133722241,390927516526,1), (138518100,1807451214188,1), (143659861,161212413601,0), (143871541,124340205151,1), (144982980,3007833277838,0), (162060901,1113419569501,1),
  (168082560,3016978746863,0), (171824641,221083091776,1), (173185560,1071233551238,0), (179592541,1986096399526,0), (181156500,2867267981813,1), (182711160,241608861113,0),
  (186996600,1107542870438,0), (189685141,2768749463026,0), (191362500,2209354138688,0), (193416001,2927270926126,1), (197241361,1337058431101,1), (197453041,1300186222651,0),
  (198564480,362179738463,0), (205164241,880863357151,0), (205973161,1432868106601,1), (207545641,2082839286151,0), (214220160,1726303322363,0), (215642401,2289265587001,1),
  (223024741,194953180276,1), (224426160,1068389479238,1), (226767060,1659156559988,0), (229137001,1555450572376,0), (231189660,2775277065488,1), (232962361,3198814625476,0),
  (239841000,1509445794938,1), (239921341,1178246635651,1), (240885241,2742619551526,1), (245398680,2480880062588,0), (246997501,869540395501,0), (250822861,2512904448601,1),
  (252145980,950102747213,0), (255887100,2325383388563,1), (257555041,1455721410151,0), (259554661,2608714124101,0), (261127141,25108755526,1), (278987641,2572775126776,1),
  (279157860,1946585586488,0), (281012760,2414702062238,1), (283110660,2944143840488,0), (284260860,840390863,0), (287084401,2779201427626,1), (289363860,1288671743363,0),
  (289874160,1417454878613,0), (290554560,1589165725613,1), (304944901,2093291250751,0), (310830480,2825857108463,1), (311363341,1668182476276,1), (312327241,3232555392151,0),
  (315933480,880111912838,0), (318439501,1359476236126,1), (322264861,3002840289226,1), (322476541,2965968080776,0), (330187741,2546645215276,0), (331589160,2244235496738,0),
  (334594260,3002625070988,0), (336300001,673566059251,1), (342945360,1876594752113,0), (344136060,2177088734363,1), (346857541,1259747073901,1), (348048241,1860735038401,1),
  (348048360,3164426104613,1), (348558660,59632691738,0), (350429641,3062710967401,1), (353661660,1347464044238,0), (354160501,3221232430501,0), (364718041,573836897026,1),
  (369514980,1468034921588,1), (370422180,1696982717588,0), (373256100,2843315562938,0), (374617980,2755866274088,1), (375525180,2984814070088,0), (376386901,2583227091376,1),
  (383769241,488914684651,0), (386150641,1690890613651,1), (389881501,1849412076751,1), (394247401,1897316914501,0), (396526860,2464517760863,0), (398381760,2932634236613,0),
  (400665841,1472208140026,1), (406732860,1806603917738,0), (415578060,805268380613,1), (418299541,1749682914526,0), (424003680,2284905726338,0), (426837600,197662023563,1),
  (428652000,655557615563,0), (429106680,339160530713,1), (429427861,2120955776101,1), (433302480,1398044087213,1), (434209680,1626991883213,1), (436160041,1063772737651,0),
  (436386841,100387786276,0), (437350741,1664760702151,0), (438159661,2216765451601,0), (446860260,2232725892863,0), (454020541,377862560776,0), (455211241,978850525276,1),
  (455211360,1106695573988,1), (457066260,1574812049738,1), (457592641,2180826454276,0), (460314360,2394526926488,1), (461323501,2339347917376,1), (465689401,2387252755126,0),
  (469159560,1393191389363,0), (474262560,2681022741863,0), (475453141,1494916277401,0), (477585180,2872828735088,0), (490932241,2840606719651,0), (497089980,1328053252838,0),
  (501410401,1015432401376,1), (505544760,874903705988,1), (507828841,590323626901,0), (508792741,2154696542776,1), (510647760,2162735058488,0), (513895860,2982449935238,1),
  (517848660,746431641113,0), (518942041,1888109231401,0), (522741060,1981114398113,1), (525689341,3137989998151,1), (526653241,1468786365901,0), (527844060,35369202488,1),
  (532765501,2829283758001,1), (536269680,1515006548213,1), (537131401,2877188595751,0), (537369660,2439321060488,0), (541372680,2802837900713,0), (543323041,181888224526,0),
  (545322661,1334880938476,0), (546021000,1173489789938,1), (550626001,2143373581126,0), (550671480,1915976261588,0), (554451361,553161086101,1), (554663041,516288877651,1),
  (562374241,96966012151,0), (564755641,1298941941151,1), (569332260,804912871613,1), (572311861,3100827457351,1), (574435260,2092744224113,0), (576322560,2569037406863,1),
  (579044041,2043644418901,0), (579270841,1080259467526,0), (586528560,1911123563738,0), (589396500,2419326641813,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 3073812055099, [
  (827939,1222941537287,0), (7529760,868758594874,0), (7926660,1604751102124,1), (14628600,1098204103474,0), (18370919,242634357512,0), (21051900,1922718351724,1),
  (21466739,3113005135787,0), (25130520,1940905599649,1), (26154900,1684749514849,0), (26906159,2407725643562,1), (29783700,1946670770599,1), (33044760,2912490958624,1),
  (35267519,1896595541387,1), (38147760,2674522121749,0), (38544660,176938080874,0), (40143600,3141936467224,0), (53128019,2288544213887,0), (54091919,1026531702512,0),
  (55298700,756826586224,0), (57663900,61406543599,0), (58004100,692257264099,0), (70988519,2680492886387,1), (71952419,1418480375012,1), (75048239,1055274605162,0),
  (81523260,2268575282374,0), (81920160,3004567789624,1), (83519100,2735989627849,0), (88622100,2498020790974,1), (90130439,3182684899787,0), (92908739,1447223277662,0),
  (94575719,2992807542887,1), (98674200,350879746849,0), (101039400,2889036252349,1), (103777200,112910909974,0), (105020820,1341161916649,1), (105292019,3227976746387,0),
  (106709519,230813683262,1), (107802900,1110824672974,0), (107990939,341057024162,1), (110769239,1839171950162,0), (114250619,2911307104637,1), (123152519,386348870762,1),
  (125295660,2598620950249,1), (128629739,2231120622662,0), (134069159,1525841130437,0), (139625759,1288494434312,0), (143394419,2986275065012,0), (144414900,2483089412974,1),
  (149517900,2245120576099,1), (150810660,1408776765874,0), (155641500,666127352599,1), (161254919,144647189387,1), (168671160,2192674110874,1), (179432939,1908851714162,0),
  (180772020,2766797445274,0), (182211239,173390092037,1), (183878219,1718974357262,0), (185692619,1245525246512,1), (185875020,2528828608399,1), (192893400,1839173736724,1),
  (193789260,266837419249,1), (194594519,1954143560762,0), (195785100,734251764724,0), (198892260,28868582374,0), (199017000,260180513224,0), (199289160,764861089624,1),
  (200888100,496282927849,1), (203553119,1637473919012,1), (204120000,22211676349,1), (205511159,3093635820437,0), (212455019,2346092233262,0), (215153939,2692749059162,0),
  (216043200,1344749594974,0), (217932239,957287437037,0), (230315519,2738040905762,1), (232696919,1712441879387,1), (235792739,1349236109537,0), (239160600,328304925349,1),
  (242664660,358914250249,1), (246788759,406609921187,1), (250686900,914850336724,1), (255320219,53192499137,0), (259868520,695068747774,0), (260662320,2167053762274,1),
  (261783900,243382712974,0), (265765320,1929084925399,1), (268417919,2496339224387,1), (273180719,445141171637,0), (274995119,3205268609012,0), (276953159,1427853962312,0),
  (282509759,1190507266187,1), (282536100,3155934634099,1), (283897019,680310375137,1), (285314519,916723860137,1), (286595939,1026967201037,0), (287639100,2917965797224,0),
  (294062400,508903497349,0), (298141020,527090745274,1), (300370259,1582455938687,0), (302794200,532855916224,1), (304037820,1761106922899,0), (304138919,46660021262,1),
  (310716119,755589405887,1), (316386000,1254050361349,0), (318230759,1974404611187,1), (319618019,1464207720137,0), (321999419,438608693762,1), (325095239,75402923912,1),
  (329415660,2780597119624,1), (330534659,2603699979812,1), (339859919,830557366262,1), (340177439,2202813218537,0), (347413320,1355160083524,0), (348534900,2665065582349,0),
  (349430760,1092729264874,1), (356529600,1322174773474,1), (359761500,848103521974,0), (361632600,1084205936599,1), (362483219,2404884534137,1), (367031520,2164876269649,0),
  (374049900,1475221397974,0), (375580919,1614454711262,1), (375898439,2986710563537,0), (379152900,1237252561099,1), (380343719,2796833206637,1), (389672759,308622753062,0),
  (393441419,2006403383762,0), (396537239,1643197613912,0), (397909260,448813588624,0), (398306160,1184806095874,1), (400018619,2715332768387,0), (408920519,190374534512,0),
  (410338019,426788019512,1), (410407020,1758929430274,1), (411301919,2398352056262,1), (415060200,1764694601224,0), (415510020,1520960593399,0), (417425400,1069274558599,0),
  (419837159,1329866794187,1), (420163200,1526725764349,0), (428198519,818736692012,0), (429291900,2286670690474,0), (433755000,2247920209474,1), (437697659,1721815466687,1),
  (443280600,510281094724,1), (444641519,974271879512,1), (447022919,3182249401262,0), (453600119,657602237762,0), (455558159,2113764139187,0), (458435700,1358747761849,1),
  (458885520,1115013754024,1), (465200939,1712877377912,1), (465903900,425358882349,0), (466799760,2086599112999,1), (467196660,2822591620249,1), (468795600,2554013458474,1),
  (469646219,1523000021012,0), (471460619,1049550910262,0), (472027500,2079942206974,0), (477130500,1841973370099,0), (484660260,2870496457999,0), (486656100,104334255349,0),
  (487506719,1914948693512,1), (491279159,2897661484187,1), (497158020,947035751524,1), (498223019,2150117897012,0), (500604419,1124518870637,0), (500921939,2496774722912,0),
  (502261020,709066914649,0), (505367219,2306897366012,0), (508157820,1943083092274,1), (515278260,1442683436749,1), (515675160,2178675943999,0), (516083519,2542066569512,0),
  (518464919,1516467543137,0), (520506000,1436026530724,1), (521560739,1153261773287,1), (527000159,447982281062,1), (536325419,1908416215637,1), (536642939,47095519787,1),
  (538775820,515270071024,0), (544860659,839930953562,1), (550417259,602584257437,0), (553550760,1274705434249,0), (554503439,439044192287,1), (555546600,1742119779724,0),
  (557281739,1937159118287,0), (558948719,249166835387,1), (560649600,1504150942849,1), (560763119,3009294272762,1), (562721159,1231879626062,0), (572175900,2090696354224,1),
  (575804700,2352617609974,1), (576254520,2108883602149,1), (578623619,167666397137,1), (589396500,3073812055099,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 11323734089153, [
  (1491300,2611279963778,1), (1727579,11090915556964,1), (1869300,1586821528778,1), (2719800,13293955091903,0), (3658500,1408439950403,0), (4509000,13115573513528,1),
  (5148479,11125962819214,1), (5626919,11411771317189,1), (6293819,1166609265064,0), (7578900,4795507509278,1), (8505000,2285584343528,1), (10070939,5078281704739,1),
  (10729919,4496676880939,1), (12870900,4465254461153,0), (15876119,2193763643314,1), (16083900,9769522805528,0), (16159500,9564631118528,1), (16267619,6333962205814,0),
  (17010000,7259599639778,1), (17905979,7850391770464,0), (18501300,12559310556278,0), (19588079,900250071964,0), (19729800,9229820642528,1), (20298719,10212846840439,1),
  (21375900,9439269757403,1), (22369500,6746407585403,0), (23840579,9149836416964,0), (25231619,3528255552064,1), (25439400,12438506623028,1), (27006300,3521160810653,1),
  (27261479,9184883679214,0), (28707300,12923262895028,0), (28943579,2234741980714,0), (29880900,401120011778,1), (30024000,13289318528,0), (30731400,12108253574903,1),
  (32364479,2269789242964,1), (32842919,2555597740939,0), (33509819,6322600730689,0), (34046579,9331812586339,0), (35511300,8495176106903,1), (36361800,6190144628153,0),
  (37989119,252684503314,1), (38380619,4392883065814,0), (38529000,4987304614778,0), (38612819,13419671336314,0), (39379500,2682273136028,1), (40086900,765072350528,1),
  (41539439,4471694473489,1), (42411719,8271767700439,1), (42449400,8374372173653,1), (43278239,11456883434239,0), (43299900,6069340694903,1), (44866800,11164159924403,1),
  (45717300,8859128445653,0), (46642439,11568765079114,1), (47034000,9961319911028,1), (47344619,1587176412064,0), (47741400,8044119125528,0), (47884500,7656288432278,0),
  (47968319,741998203189,0), (48591900,5739087646778,0), (49374479,7243804539214,0), (50954400,13348387469903,1), (51056579,293662840714,0), (51767219,9606259609189,0),
  (51804900,11043355991153,1), (54477479,328710102964,0), (55622819,4381521590689,0), (56246400,13018134421778,0), (59580479,7425780708589,0), (60058919,7711589206564,0),
  (60102119,12323770405189,1), (60725819,11478592196314,1), (63900900,6285016154903,0), (64751400,3979984676153,0), (64894500,3592153982903,1), (65839500,1031007895403,1),
  (68607000,7542673681028,1), (68755439,9627685939114,0), (69457619,13658262313939,1), (69665400,4674190063028,0), (70308000,2932610723528,1), (71232300,9769009292528,1),
  (73858439,2712591502864,1), (73880219,7665180469189,0), (74560619,6743167877689,0), (76590479,12399796004839,1), (77319900,11953236838028,0), (77735819,2440442450689,0),
  (78170400,9648205359278,0), (78272579,5449654306339,0), (79737300,730859546903,0), (79849739,3935201766739,0), (81761400,13928015268653,0), (82215119,10382691265189,0),
  (82606619,510724785814,0), (82838819,9537513056314,1), (82849500,10979038487903,0), (84974400,5220118571153,0), (85617000,3478539231653,0), (91962119,1845216694564,0),
  (92194319,10872004965064,1), (94122000,8452554527903,1), (94329900,7889102388653,1), (94972500,6147523049153,1), (95282579,10423669602589,1), (95823000,3842491570403,1),
  (95971439,771512362864,1), (95993219,5724101329189,0), (99181919,10744525362814,1), (99621900,7558849340528,0), (101560500,2304841081028,1), (102627000,13426569824153,0),
  (103477500,11121538345403,1), (104284919,3829430926564,1), (104328000,8816506866653,0), (105178500,6511475387903,1), (106029000,4206443909153,0), (109204319,1833855219439,0),
  (112833000,13790522162903,0), (113161979,4878114337339,0), (114307319,8930925825064,1), (114534000,9180459205403,1), (117369000,1497020942903,0), (118570500,12252871673528,0),
  (118972739,6968137922989,1), (119410319,2015831388814,1), (120487500,7057403896028,0), (120816479,8517637724839,1), (121338000,4752372417278,0), (123039000,142309459778,1),
  (123209219,10880092794814,0), (124281119,86113723939,0), (125374500,7824784885403,1), (125874000,6471036239153,1), (126397919,1888351786564,1), (127064819,5655354776314,0),
  (127075500,3214721927903,1), (129444300,6136225763153,1), (129843000,9726387713528,1), (131317319,13904941121314,1), (131544000,5116324756028,1), (135229500,9140020056653,0),
  (135796619,7835024893939,0), (136188119,11975223456439,0), (136420319,6989846685064,1), (136957079,9999058540714,1), (137949300,11110241059403,1), (138348000,688237967903,1),
  (139198500,12395371531028,0), (140049000,10090340052278,0), (140219219,1841943049189,0), (141085739,5027058782989,0), (144611579,13638581928214,0), (149177819,3714275636314,0),
  (149552939,12236011033489,1), (151291739,5209034952364,1), (153090000,2770854128528,1), (155809800,4741075131278,1), (160744500,10049900903528,1), (161095500,9098618071028,0),
  (161595000,7744869424778,0), (162310439,8960439984739,1), (163012619,12991016359564,1), (163636319,12145838150689,0), (166562939,3197861287864,0), (166724579,11697502788214,0),
  (167435219,6997934514814,0), (169249500,1011751157903,0), (170100000,12718884721028,0), (170623919,12018358548439,0), (170950500,10413853242278,0), (171591300,4006430595653,1),
  (171665939,10294931893489,1), (177754500,5985766454153,0), (177862619,11550612394564,1), (179455500,1375703496653,1), (179979419,13352850457189,1), (180096300,8980445891903,0),
  (182175300,3345924499403,1), (184603979,6151947522964,0), (185082419,6437756020939,0), (188675939,1256782147864,0), (189548219,5056855374814,1), (190228619,4134842783314,1),
  (190414739,8241971108614,1), (191619000,10446589696028,0), (192258479,9791470910464,1), (193778939,8353852753489,1), (193940579,2841329211964,1), (194651219,12153925980439,1),
  (194764500,1921632004778,0), (195517739,1326876672364,1), (195615000,13628765567903,1), (196465500,11323734089153,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 12155520891212, [
  (139921,5738224319224,0), (639000,9498412061837,1), (1489500,1916071671212,1), (1999681,8822922585874,0), (3055500,1522271389337,1), (3195061,219217676074,1),
  (3906000,7952096040587,1), (7726500,11702345668712,0), (7794421,9377747706724,0), (9280861,10655213996824,0), (11687821,13443230127724,0), (11979000,1814973799337,1),
  (12640500,3702134074337,1), (12942781,8006051781124,1), (13533361,4892635299949,0), (15097500,6708110798087,0), (15948000,13137935449337,0), (17149921,10712239615474,0),
  (18045781,1090957344874,1), (18636361,11989705905574,1), (19009681,13796937882124,1), (19561500,5907672409337,0), (20767500,2866391666837,0), (22522500,7015255761212,0),
  (23373000,13445080412462,1), (24112681,6881843445874,0), (26261881,6638438283874,0), (26437500,13036837577462,0), (27099000,911832810587,1), (28697821,4405080382099,1),
  (29907421,7436668566724,0), (31540500,9579290359337,1), (32697000,13355215637462,1), (33311581,1756085058124,1), (33468181,8216335354624,0), (33808500,8042602706837,1),
  (34659000,460262316212,0), (34870500,9547195796837,1), (35226000,76090403087,0), (35646361,2951556159949,1), (36076500,6505915054337,0), (37777381,2376922275124,0),
  (38168881,4515382974499,1), (38911500,4585055488712,0), (39262921,8771160475474,1), (40158781,13162043246749,0), (40749361,10048626765574,0), (42084000,767407279337,1),
  (42667081,3090576966874,1), (44365921,1856066039224,1), (45148500,359164444337,0), (46660500,8676149370587,0), (47421061,10349224437949,0), (47770081,10187647572499,1),
  (50478181,13190350650874,0), (51385500,10145438441837,1), (52731000,4451863054337,0), (53370000,1794754224962,1), (53506861,6773055716824,1), (54220500,8224578876212,1),
  (54787500,7840406963087,0), (55581181,6275256214624,1), (56542500,11989271057462,0), (56637000,248438203712,1), (60684181,13372326820249,0), (61375921,6830081335474,1),
  (62271781,11220964106749,0), (64710000,8123481004337,0), (64780081,1149497826874,1), (64993381,7532913740749,0), (66478921,13927151941099,1), (68338681,2999685165874,0),
  (68679000,5434277612462,0), (69883081,8246568432499,0), (70372321,3980469320224,1), (71581921,7012057504849,0), (71627281,12555456015499,1), (72591181,11249271510874,0),
  (72931500,9559070784962,1), (73498500,9174898871837,1), (74349000,1592558481212,0), (75253500,13323762966212,0), (76104000,5741422575587,1), (77694181,4334177074624,1),
  (78026821,7619992707724,0), (79843381,4090771912624,1), (83992561,2827542770449,0), (84975361,6166468485574,0), (86539500,338944869962,1), (87390000,6768769521212,1),
  (88591921,11986072801099,1), (88807500,12814422259337,0), (90078361,13263539091199,1), (90451681,1058606025874,0), (90531000,2194010582462,0), (91854000,5968331132462,0),
  (91996081,6305489292499,0), (92209381,12688905206374,0), (93740281,10614376875499,0), (94815000,7075914484337,0), (97879500,6667671649337,1), (98541000,8554831924337,1),
  (99391500,972491533712,0), (100139821,5678913567724,1), (102982500,3210124431212,0), (103266000,10024120995587,1), (103644000,5097284706212,0), (104116500,2441780604962,0),
  (104139000,6986049709337,1), (104910181,9490168540249,0), (104989500,13415874360587,0), (106951500,520921039337,0), (107518500,136749126212,0), (108369000,6566573777462,0),
  (108517500,127120757462,1), (110565000,7302823041212,1), (111415500,13732647692462,0), (112191361,11322459951199,1), (114322381,10747826066374,1), (114376500,828066002462,1),
  (114713881,12886286765749,0), (115853281,8673297735499,0), (117252000,9889323833087,0), (117294361,4407365514949,0), (117441000,419823167462,1), (119212081,11461480758124,1),
  (122355000,6431776614962,0), (122827500,3776272513712,1), (123115561,5860478926699,1), (123677881,12082317975124,0), (125023500,4512521777462,1), (125163421,4464391133599,1),
  (125874000,10942346428712,0), (126229500,1471241034962,0), (127080000,7901065686212,0), (127355821,10834905033349,1), (131608321,5072326336474,1), (132331500,12016230489962,1),
  (132817921,8103914521099,0), (136435381,8806746926374,1), (136813500,3641475351212,1), (136826881,10945207625749,1), (139407361,2466286374949,0), (140121000,13077276726212,0),
  (141538500,5110764422462,0), (142389000,11540589073712,1), (143069281,13829289201124,0), (144033181,12523104696499,0), (144373500,3189904856837,0), (144585000,12276838337462,1),
  (145228561,3919399786699,0), (145790881,10141238835124,1), (145791000,9235557594962,0), (149468821,8893825893349,0), (151461000,5393838463712,0), (153721321,3131247196474,1),
  (155434561,4101375956074,1), (156847500,8750287809962,0), (156870000,13294556914337,0), (158335081,482251872499,0), (158548381,6865667786374,1), (158824321,10228317802099,1),
  (160079281,4791139455499,0), (161973000,9837009696212,1), (162099000,12865452613712,1), (163296000,13611330246212,1), (163438081,7579322478124,0), (163927321,3313223365849,1),
  (163935000,10954221416837,1), (164146500,6028989855587,1), (167903881,8200159695124,1), (169983000,2185665996212,0), (170833500,8615490647462,1), (171249181,3666931120249,0),
  (173006881,1285065258874,1), (174424500,10853123544962,1), (176352181,10764001725874,1), (179811000,197407849337,1), (180661381,4924588646374,1), (180937321,8287238662099,1),
  (181052881,7063049345749,0), (181566000,4346271943712,1), (185551081,5638243338124,1), (185707681,12098493634624,1), (185818500,8471065116212,0), (185913000,10742397304337,0),
  (187295281,9947130921124,0), (188883000,8062822281212,1), (189544500,9949982556212,1), (190408381,8397541254499,1), (192988861,13930785045574,1), (193362181,1725851980249,0),
  (194557561,7134312112324,0), (195120000,3836931236837,0), (195993000,798859950587,0), (196465500,12155520891212,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 6534832819747, [
  (9593759,17995716659036,0), (12655559,8714932020911,1), (33679800,4132747383997,0), (35210700,20073859821247,0), (36197280,23621181949597,0), (37728180,14340397311472,1),
  (39259080,5059612673347,1), (39565379,17665733205236,0), (68652479,17774918906861,1), (69877080,21219096513847,1), (70421400,8390989747372,0), (71407980,11938311875722,0),
  (80015159,6312846585161,0), (105632100,21930016748872,1), (106040459,15702816924911,0), (109102259,6422032286786,1), (109986779,5982863131361,1), (124411259,10461903246911,1),
  (150436559,19851873586661,1), (151321079,19412704431236,1), (160744500,15706431756247,1), (173400059,13300731489161,1), (191770859,8059817811161,0), (192893400,22585130958622,0),
  (196941780,7570883810722,0), (198472680,23511996247972,0), (202487159,13409917190786,0), (203371679,12970748035361,1), (228104100,10902260884747,0), (229090680,14449583013097,1),
  (229396979,22360718375111,0), (229635000,1621476246622,1), (243821459,1617861415286,1), (247767779,17119804697111,1), (258484079,22469904076736,0), (265832280,18707825376472,0),
  (266376600,5879718609997,0), (267363180,9427040738347,1), (272908559,1727047116911,1), (273793079,1287877961486,1), (298525500,12758417812372,1), (299818379,10677848301236,0),
  (302573880,22966067739847,1), (319958100,8936918255497,0), (325843679,20067818640986,1), (336253680,20563982304097,1), (344214479,14826904962986,0), (353637900,6534832819747,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 21403522140232, [
  (1530900,12122737502107,1), (19057799,21578001319991,0), (34604939,16768977750641,1), (36741600,439867428232,0), (63453899,505160906366,0), (66515699,16446273343616,1),
  (71952300,13978894429732,1), (73925460,21073538686432,0), (75456360,11792754048307,1), (89479199,9895131246116,0), (110667060,109883974432,0), (112197960,16050996411682,0),
  (113728860,6770211773557,0), (115504499,19285101585866,1), (118566299,10004316947741,1), (127989839,23756862654641,0), (144591599,19394287287491,0), (145877760,13648910975932,1),
  (146360639,18515948976641,1), (185925899,7602231511991,1), (192893400,12231923203732,1), (202521060,23366438420557,1), (208889399,1051089414491,1), (237731760,11683568346682,0),
  (242807339,16223049242516,1), (253285499,5200146076241,1), (256347299,21141258513491,1), (264845700,4807295493232,0), (268349760,2621155111807,0), (268832639,391122506891,0),
  (271411560,9281482910932,1), (291796139,19061877484766,1), (294857939,9781092846641,0), (305091360,6879397475182,0), (308153160,13539725274307,1), (349732199,2907246342116,1),
  (352107000,5462409702982,1), (353637900,21403522140232,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 15196680539156, [
  (602640,11848665643931,1), (3664440,2567881005806,1), (4524541,21839756568862,0), (6769861,9909398904637,0), (8300761,628614266512,1), (15615180,653145082706,1),
  (19415700,18999115925906,1), (20747221,11088951103462,1), (22278121,1808166465337,1), (22963500,8645538441656,1), (26025300,24586650878906,1), (27896281,18032815105537,0),
  (32250960,16645210847381,1), (35312760,7364426209256,0), (41334300,3404624763656,1), (50621760,11404297169381,0), (57488821,15347193466837,1), (58106041,24896956214362,0),
  (59636941,15616171576237,0), (61338060,16754396549006,0), (71024040,165795570056,1), (76647060,20794267509131,1), (90254941,6553758341362,1), (93316741,13214086140487,0),
  (93384900,22184565443156,1), (94847641,3933301502362,0), (102672360,4962340773506,1), (105146100,11356116812156,1), (105734160,20903453210756,0), (109000080,7641029986706,1),
  (119750281,16067472476287,1), (123074640,18945736249556,0), (126996541,10812000704737,0), (130058341,17472328503862,1), (130772761,14822755477762,1), (132303661,5541970839637,0),
  (133834561,21483083276887,1), (134719200,10392509667656,1), (146281021,6721523038462,0), (146553181,12918418192912,1), (147068460,9111397435256,0), (150334380,21070871286581,1),
  (153430081,13665387040537,1), (154960981,4384602402412,1), (157784760,14461496814881,0), (160744500,19782480007406,1), (162207241,24351027706237,0), (163806300,10501695369281,0),
  (165983461,3139885403887,1), (169045261,9800213203012,0), (173093760,18501367775006,1), (176359680,5238944550956,1), (179421480,21180056988206,1), (179960821,4319437602712,0),
  (183022621,10979765401837,1), (186283800,5023346117906,1), (187109881,11263301604787,1), (189831600,19891665709031,0), (190434240,16543650813806,0), (193496040,7262866175681,1),
  (197417941,12668157632362,1), (201194161,16678912405387,1), (202384980,14628914890706,1), (212309100,14413316457656,1), (215856900,4059738973406,0), (216702421,8577679966087,1),
  (216974581,14774575120537,0), (218233321,24518792403337,1), (218850541,8846658075487,1), (219521340,16652836515431,1), (222082560,21340196017256,0), (222320581,24802328606287,1),
  (223851481,15521543968162,0), (225144360,12059411379131,0), (234830340,20692707475556,0), (246781080,18777971552456,0), (249123481,21653274322912,1), (250999441,15725357277862,1),
  (252530341,6444572639737,0), (260855640,4860780739931,0), (266478660,267355603631,1), (269540460,16208468040881,1), (270556081,17831774766037,0), (272806380,2946044816831,1),
  (278963881,9297958975537,1), (284679241,13323271842112,1), (289271941,10702815003112,0), (295565760,376541305256,0), (298039500,6770317343906,0), (302704981,24710473968412,1),
  (305766781,6148904692162,0), (307025521,15893121974962,1), (311112781,16176658177912,1), (314174581,22836985977037,1), (318529260,19047296283131,0), (321420841,17581514205487,1),
  (321591060,9766511645006,1), (322951741,8300729567362,0), (324550800,15087494837531,0), (326727961,12311484340387,1), (328258861,3030699702262,0), (331277040,18399807741431,1),
  (337915681,13027603894537,0), (340165980,543959381081,0), (342236221,4210251901087,1), (343227780,16485071818331,1), (347028300,9609145586156,0), (349385281,11154115903162,1),
  (350090100,328360948031,0), (353637900,15196680539156,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 36534083390183, [
  (5295780,1666640554958,1), (5661900,24022788469058,1), (6561119,28260063346204,0), (9112619,4603161327454,1), (19099919,4483576987579,0), (20868840,7703165599508,0),
  (20970900,34395430123433,1), (21870119,12428136610579,0), (22963500,31074798308933,0), (28625400,18563503387808,1), (36279900,2731576652183,0), (39001619,21734917844329,0),
  (39730619,14975802981829,0), (47385119,28078087176829,0), (52488119,22800778264954,0), (54310619,5902991108704,0), (55671300,29882421122933,1), (59243400,39308786696558,1),
  (62694119,12246160441204,0), (69619619,32107559498704,0), (70980300,40255062777308,1), (74552400,7644933225308,1), (76545000,4324301410808,0), (89861400,18017574879683,0),
  (92583119,29377916958079,0), (93312119,22618802095579,1), (95985000,22166631541433,1), (100237619,443706027454,0), (101598300,18963850960433,1), (107892119,13545990222454,1),
  (109252800,3131924224808,0), (111294000,32539273195808,1), (115546619,26648274417454,1), (116907300,29336492614808,0), (119773080,39529815529583,0), (123201119,39750558612454,1),
  (126603000,875419724558,0), (127427580,23697888793958,0), (129203219,915110961454,1), (130855619,10816347681829,0), (132216300,39709134269183,1), (135082080,7865962058333,0),
  (136857719,14017395156454,0), (138510119,23918631876829,0), (141912000,11248061378933,1), (142736580,34070530448333,0), (143170740,18172861210883,1), (144123419,22317241586329,0),
  (144512219,27119679351454,0), (149566500,37452629768933,1), (152166719,40221963546454,0), (153819119,8086705141204,0), (155179800,34249849187933,0), (157221000,21620703033308,0),
  (158479740,28545502865258,0), (169128119,34291273531204,1), (170488800,2585995716683,0), (176782619,5357062600579,0), (181443240,23086217784008,1), (181613340,11524665156383,0),
  (184437119,18459346795579,1), (185797800,12958637371058,1), (195153419,11580647593204,0), (195493500,26534059606433,0), (196922340,21897306810758,1), (205359419,1026029769454,0),
  (207400619,15729704254954,1), (208299719,24208060641454,1), (210802500,36906701260808,0), (211967280,36606065074958,1), (212061240,1795005967133,0), (215055119,28831988449954,1),
  (216415800,33703920679808,1), (220668419,27230598159454,0), (222709619,41934272644954,0), (225722700,37674467384933,1), (226111500,5242847789558,1), (227370240,12167647621508,0),
  (230364119,13000061714329,0), (231263219,21478418100829,1), (234930780,31146779993708,1), (238018619,26102345909329,0), (238917719,34580702295829,1), (242585280,15314853258083,0),
  (243850619,14065922134954,1), (246572219,5646491365204,0), (248734919,19223646706954,0), (250239780,41519421648083,1), (250503840,37183305038258,0), (251286419,37603239813829,1),
  (253327619,10270419173704,1), (256389419,32325930901954,0), (259159619,40270490524954,1), (265812840,5519451567008,0), (268636619,36474987563704,1), (269535719,2916848824579,1),
  (271649700,26755897222433,1), (271698419,16494004166329,1), (273203280,36060136566833,0), (274249919,34873597273204,0), (274468619,24438563789329,1), (281121840,15892093221383,1),
  (286958700,37128538876808,0), (287007419,662077430704,0), (288606240,11621719113383,1), (288776340,60166485758,0), (289558919,19041670537579,1), (302267700,5464685405558,1),
  (311841900,21293145928433,1), (320395619,18979278708079,1), (327150900,31665787582808,1), (340588919,8305076544454,1), (341753580,768891452708,1), (342357840,15346164713258,1),
  (355897919,34509644934454,0), (357768900,10374575765933,1), (360490619,25556417401204,1), (372371580,21514174761458,0), (377160300,37525420236683,0), (389456219,26027822335204,1),
  (391108619,35929059055579,0), (392469300,5861566765433,1), (404765219,10195895599579,0), (406417619,20097132319954,1), (407778300,16234208419808,0), (410644080,26427531334583,0),
  (418298580,10595604598958,0), (420074219,36400463989579,1), (421726619,4265205584329,0), (427728719,7466253058954,1), (429381119,17367489779329,0), (430741800,10774923338558,1),
  (433607580,20968246253333,0), (441262080,5136319517708,1), (443037719,33670821448954,1), (444690119,1535563043704,1), (446050800,21147564992933,0), (448092000,8518418838308,0),
  (449350740,15443218670258,1), (450692219,4736610518329,0), (453705300,5315638257308,0), (456571080,15508961172083,1), (464659740,25815860324633,0), (467653619,40842415628704,1),
  (471880080,25881602826458,1), (476207219,20386561084579,0), (480921419,10306814407579,0), (482962619,25010488893079,1), (484323300,26060921566058,0), (488964719,28211536367704,1),
  (493630200,30031468271183,1), (498271619,9178562157454,1), (502932240,30729216897758,0), (503884919,7577171866954,1), (505197000,502801853933,0), (505926119,22280846352454,1),
  (509328000,7972490330183,0), (510586740,14897290162133,1), (511539419,20679456061954,0), (516642419,15402147150079,1), (518147280,33876422534333,0), (518241240,41101858552133,1),
  (518411340,29540305924508,1), (519193919,33781740256954,1), (519582719,38584178022079,1), (521964119,41726299879954,1), (524248200,8740256454308,0), (535815000,21248085162683,1),
  (539557200,19112898108683,1), (541204740,35642573470883,0), (547260419,25774788804454,1), (549029340,8249094107633,1), (551124000,31620726817058,0), (552752219,25299917657704,1),
  (557466419,15220170980704,0), (557685119,4785137496829,1), (558778500,15788800081433,0), (562520700,13653613027433,1), (562569419,9942862068829,1), (564338340,18621735762008,1),
  (565339619,17887421691829,0), (570175200,39858181417433,1), (572775419,41424739370704,1), (572994119,30989705886829,1), (575545619,7332803868079,0), (577829700,24026254681808,1),
  (577878419,36147430458829,0), (579647340,28994377416383,0), (589396500,36534083390183,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 43916641367041, [
  (28849079,26909170626983,0), (33056640,16456598868691,0), (51982560,14973284967391,0), (54023879,49976283214733,1), (58721879,49470127275983,1), (72734760,36660178301266,1),
  (82895400,39828865569166,0), (86520960,38365243903891,0), (88448760,43383742263766,0), (95188079,17866354825733,1), (110497079,20008074357608,0), (111857879,15312155976608,0),
  (120362879,40933467413483,0), (125060879,40427311474733,0), (128867760,34042521095641,0), (134375760,1263258136891,1), (139981079,28204778738858,1), (142653960,35747586698266,0),
  (146039879,23002704419108,1), (153033840,31295277896941,0), (164248560,9737970556141,1), (164675279,50312713231733,0), (174454560,49240797477391,1), (176836079,10965258556358,1),
  (185000760,31424863890016,1), (186701879,31890651612233,1), (198608879,45772167096608,1), (199289160,42752180525266,1), (202010879,34032371144108,0), (206320079,19161962937608,1),
  (208334279,9593601144233,0), (209223000,29162573480791,0), (209495160,27284206128391,0), (211811879,15916521276608,1), (219429000,13694599083916,0), (230587560,46623140271766,0),
  (231332760,46715305980016,1), (235985400,27692454888541,0), (242279640,1702530982441,0), (253040879,22847835810983,0), (255422160,40134523319641,0), (264947879,36729351295358,0),
  (268349879,24989555342858,0), (281957760,21906110415016,0), (288206640,14552848173691,1), (295085279,40053612264233,1), (297671760,28629674377516,0), (305949960,8143201620766,1),
  (324823079,49992147803858,0), (327544560,37104386796766,0), (329926079,32382453875108,0), (337750560,21636412399891,1), (346595879,29828255025983,0), (348251400,22457140477291,0),
  (348296760,3820478812516,1), (351698879,12218561097233,1), (351876960,20993518812016,0), (352050840,32009184407566,1), (394223760,16670796003766,1), (401027879,6903923740358,1),
  (409937760,23394359966266,0), (416336879,9045643272233,0), (418215960,2907887209516,0), (418389840,13923552805066,1), (418446000,14408505594541,0), (418718160,12530138242141,0),
  (427763279,21967980661733,0), (428652000,53911332515791,0), (441058079,33678061986983,1), (448175279,6500006264858,1), (451502640,41919264414316,1), (455414400,52441213923541,1),
  (461708640,26451290017441,1), (474851160,9912481036516,0), (479273879,11742623423483,1), (482675879,2827470983,0), (494582879,13884342955358,1), (501341400,10320729796666,1),
  (502294079,42244940114483,1), (503087879,39505654392233,0), (507635640,39301607208691,1), (509411279,15066884392358,0), (511547400,49823556717916,0), (539149079,25005419931983,0),
  (540918000,48676018104541,0), (547313760,4534385323141,1), (549014879,45930812987858,0), (552821760,26725923682516,0), (560921879,4841527154108,1), (566024879,42202634543483,0),
  (568633079,33202124313233,0), (569426879,30462838590983,0), (571305960,45742277847016,1), (574124879,29956682652233,1), (575750279,6024068591108,1), (592900560,19732661704891,1),
  (610591079,53323711520108,1), (619160760,8640292080016,0), (627260879,50769512670983,0), (627438960,43124620641391,0), (627941160,52746871674016,1), (635765879,21420022789733,0),
  (649033560,17115004499266,0), (650281079,26301028043858,0), (654431400,53155120434166,0), (659239560,1647030102391,1), (662501279,36484079711108,1), (669785760,38801897833141,0),
  (676751879,5630979327233,1), (683745840,51522629031316,1), (692239079,46422615250733,0), (694008000,36539607423916,1), (708908879,43868416401608,1), (710564400,50537463228541,0),
  (720770400,35069488831666,1), (722111879,14012770581608,0), (740207160,47511557262766,1), (741314279,39366146735483,1), (748193879,33949270915358,1), (766742760,29283144358141,0),
  (772991640,21929882116816,1), (775247879,34825600600358,1), (776903400,32451831626041,0), (780350879,17215906671608,0), (780528960,30988209960766,0), (783752879,5476110719108,0),
  (788450879,4969954780358,0), (790734960,15520235563891,0), (802123560,4978593818641,0), (803371079,47718223362608,1), (809429879,42516149042858,0), (810488279,20540167640483,0),
  (812329560,44481420739891,0), (822962279,32465050466108,1), (828065279,14855356537358,1), (839330640,3844250514316,1), (845329079,12869009251358,0), (846867960,12902578358266,1),
  (847041840,23918243953816,0), (847098000,24403196743291,0), (861998879,10314810402233,0), (868462560,41863763534266,0), (869710079,38675407561358,0), (870503879,35936121839108,1),
  (871724279,29107045767983,1), (875201879,35429965900358,1), (879008760,24047829946891,0), (889301279,23422234664858,1), (892968840,36768561145066,1), (896180879,18005358844733,1),
  (913437000,6317565140791,1), (916430879,42361280434733,1), (924595560,39246106328641,0), (928337879,1271994600983,0), (931739879,44502999966608,0), (936287640,49296298357441,1),
  (936437879,43996844027858,0), (940199400,4847446548541,1), (941540879,26387150099108,0), (946493640,33828323960566,0), (949430160,32757489376516,1), (956461079,14164617363233,0),
  (958475279,4596255569858,1), (963578279,41957362959233,0), (969570000,3699907935166,0), (992420640,46678641151816,0), (993316079,51895898498858,0), (994676879,47199980117858,0),
  (1003181879,17850490236608,1), (1015088879,31732005720983,1), (1018490879,19992209768483,1), (1021552560,29727352853641,1), (1024814279,50524241086733,1), (1025703000,1082250729541,0),
  (1031758560,14259378456766,1), (1037288279,7478322594233,0), (1042259400,15080106534166,1), (1042391279,44839429983608,0), (1048553640,44060983946191,1), (1059655079,42853082697608,1),
  (1064417879,26417368364108,1), (1084036079,13688679689483,1), (1087891560,11641721251141,0), (1088231760,9293762060641,1), (1099345079,15830399221358,0), (1102191840,22014493258816,1),
  (1105403879,10628324901608,1), (1112726160,5153104299016,1), (1133818560,24492038442391,0), (1155866879,1400422227233,0), (1166477879,4048297697858,0), (1168587000,4413814445791,1),
  (1168859160,2535447093391,1), (1170787079,44148690809483,1), (1176845879,38946616489733,0), (1178793000,43916641367041,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 41632001550452, [
  (3402000,17914440808577,1), (3645000,10548738714827,0), (6463681,63760604135854,0), (7312561,47235897011929,1), (8504881,67060438673854,1), (8505000,22039233981077,0),
  (10206000,49881587895452,1), (11566681,72010190480854,0), (13776361,4750527335179,0), (14968681,24575068997104,0), (15308881,51592464276979,0), (15309000,54006381067952,1),
  (15477361,60435235163929,0), (17010000,2446466411702,0), (17178361,36717674422054,1), (17253000,74483032888577,0), (17690281,2507425524229,0), (18370681,56542216083979,0),
  (18710881,4157342793229,1), (18711000,30288820326077,1), (19391281,58192133352979,1), (20071681,32824655342104,0), (20412000,58131174240452,0), (20655000,50765472146702,0),
  (20897881,30379242246979,1), (21238081,57396637526854,0), (22113000,6571259584202,1), (23982361,21249700025179,0), (24299881,62346389333854,1), (24494281,66441719697979,0),
  (25515000,62255967412952,0), (25758000,54890265319202,1), (26195281,42724158956104,1), (26341081,65646223871854,0), (27283921,2136194138704,1), (27896281,19006598214229,0),
  (28917000,38538406671077,0), (29665321,32453423956579,1), (29743081,18211102388104,1), (30618000,66380760585452,1), (30685921,34103341225579,1), (30861000,59015058491702,1),
  (32319000,14820845929202,1), (32386921,10385780483704,0), (33067321,64420571043454,1), (34020000,42663199843577,1), (34768321,40703010301579,0), (35721000,70505553757952,0),
  (35964000,63139851664202,1), (36547081,2743127991229,0), (39123000,46787993016077,0), (39366000,39422290922327,0), (40891921,50602513915579,0), (42525000,23070432274202,0),
  (43273321,1517475162829,0), (44226000,50912786188577,0), (44469000,43547084094827,0), (44974321,57202182991579,0), (46435561,57547879943179,0), (47627881,77372421605104,0),
  (47628000,27195225446702,1), (49328881,53654860863229,1), (49329000,55037579361077,1), (49572000,47671877267327,0), (49837561,10112758459429,1), (50689681,2919904841479,0),
  (52731000,31320018619202,0), (52899361,15062510266429,1), (55792681,11169491186479,1), (56133000,7602457877327,1), (56618881,8724078091354,1), (57833881,14469325724479,0),
  (57834000,35444811791702,0), (58002361,23312096611429,1), (58077000,28079109697952,0), (60895681,19419077531479,0), (61236000,11727251049827,1), (61404361,55279243698304,0),
  (61479000,4361548956077,1), (62937000,39569604964202,1), (63004921,59883298553704,0), (63617281,76753702629229,0), (64637881,78403619898229,0), (64638000,67411958878577,1),
  (65998681,27668663876479,1), (66339000,15852044222327,0), (66582000,8486342128577,1), (67019281,29318581145479,0), (67087321,66482967629704,0), (67165081,52240646061229,0),
  (67699681,3951103134604,0), (68866081,28523085319354,0), (71509921,20697763414954,0), (73628881,9755276384479,1), (75087000,68295843129827,0), (75670081,13055110922479,1),
  (76612921,28947349759954,1), (76788000,16735928473577,1), (78994321,59264579577829,0), (79947000,384069825452,1), (80190000,72420636302327,1), (80432881,73689570558229,0),
  (83349000,56068777654202,0), (83592000,48703075560452,0), (86751000,32351216912327,1), (86818921,45446522449954,1), (89812681,13231887772729,1), (90153000,8633656170452,0),
  (91854000,36476010084827,0), (93554881,72216430139479,0), (93798000,56952661905452,1), (95256000,12758449342952,0), (95764561,4956766993804,0), (96616681,77166181946479,0),
  (97200000,33235101163577,1), (97465561,60641474822554,0), (98317681,53448621204604,0), (98826361,9906518800804,1), (98901000,61077455077952,1), (99166561,36923914080679,1),
  (100359000,16883242515452,0), (101719681,6013499720854,1), (102059881,33030895000729,0), (102060000,44725596429827,1), (102228361,41873665887679,1), (102303000,37359894336077,1),
  (102740281,7663416989854,1), (103760881,9313334258854,0), (103929361,18156105145804,0), (105121681,37980646807729,1), (105630361,73840812974554,0), (106822681,14263086065854,0),
  (107163000,48850389602327,1), (107406000,41484687508577,1), (108864000,76692743516702,0), (109107000,69327041422952,1), (110564881,73247628432604,1), (110565000,25132828860452,0),
  (110632921,31009746346204,1), (111245281,47880150421729,1), (111391081,70802215337479,1), (112266000,52975182774827,0), (112509000,45609480681077,0), (112946281,24162589679854,0),
  (113092081,47084654595604,1), (113626681,78197380239604,1), (115668000,29257622032952,0), (115735921,39259332691204,1), (115836361,10937717093929,0), (115911000,21891919939202,0),
  (116153881,52034406402604,0), (117369000,57099975947327,0), (117436921,15541771949329,0), (119070000,5540061291077,0), (119313000,77576627767952,0), (119555881,4599284918854,0),
  (119818321,45859001767204,1), (119896081,31616680198729,0), (120771000,33382415205452,1), (121014000,26016713111702,1), (121519321,22141441025329,0), (122472000,61224769119827,0),
  (124173000,9664854463577,0), (124240921,73797552454,0), (125874000,37507208377952,1), (126622321,30391027370329,0), (128323321,6673466628454,1), (129519000,6423945542327,1),
  (129784561,7019163580054,0), (130024321,62358174457204,0), (130977000,41632001550452,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 30726552643264, [
  (14356559,68420085201707,1), (17758440,88878857328739,0), (23984100,117238023564139,0), (28484460,104364856031914,1), (31536540,114428311508989,1), (51341159,68681784264332,1),
  (51608459,18886171897832,0), (59262959,25983242503457,0), (62919299,108375235111382,0), (63685440,47934219219364,0), (66917459,33080313109082,0), (75932640,70644845157364,1),
  (91854000,74946761801389,1), (109612440,6989581109989,0), (120231659,6445934338082,0), (121859640,29700207047989,1), (123390540,32539035290239,1), (135807959,96953948559707,0),
  (143462459,104051019165332,1), (151321079,2042457660482,1), (167786640,114865054315489,1), (169317540,117703882557739,0), (212352959,41815169239082,0), (236677140,116502839839864,1),
  (277535279,49004441103857,0), (280976159,29374931679332,1), (282604140,75558201730489,0), (288630659,36472002284957,0), (292554299,69068382526382,1), (300208799,76165453132007,1),
  (305567640,118140625364239,0), (308775240,58031296960114,0), (312065579,24971455001732,1), (328531140,34613563621114,1), (331738740,100613720593864,0), (354702240,17086658850739,0),
  (361734779,962732388857,0), (365175659,107442708341207,1), (369269399,28099480927757,1), (373097459,64744166580332,1), (376753799,21026673811382,0), (384408299,28123744417007,0),
  (420385140,78833772779239,0), (422970779,57739297233857,0), (423592740,18724444375114,1), (430625279,64836367839482,0), (445644299,84900309262007,1), (457296959,16702457865332,1),
  (460953299,99094450473257,1), (462910259,105979966560707,0), (465155579,40803381737357,0), (466312140,37889134669864,0), (466832160,118522602009289,1), (469519740,103889291642614,1),
  (472810079,47900452342982,1), (499515779,2600517913232,0), (506217600,2593036857889,0), (512759160,77577963899914,1), (522359399,43931407663382,1), (530013899,51028478269007,0),
  (533841959,87673163921582,1), (537498299,43955671152632,0), (539455259,50841187240082,0), (541700579,111774087793607,0), (558686160,36633325790539,0), (561373740,22000015423864,1),
  (581649660,79215749424289,1), (600594059,45473756796707,1), (610591079,49538237867357,0), (616000259,121811893296332,0), (618245579,56635308472982,1), (620014500,45466622362639,1),
  (623654759,2799478525082,0), (627576660,38271111314914,0), (637772940,103618927048114,1), (648498960,119104925751289,0), (650540160,80853534948664,0), (660260279,25529515254482,0),
  (667914779,32626585860107,0), (675449399,59763334399007,0), (687136079,120508943923607,1), (689925600,91033455174139,1), (690588299,59787597888257,1), (735852600,50088817064764,0),
  (736805279,96500221310732,1), (744459779,103597291916357,0), (765357660,41546682363664,1), (771335579,72467235208607,0), (776744759,18631405260707,1), (778990079,79564305814232,0),
  (780759000,91324617045139,0), (784399259,25728475866332,0), (803722500,7797555302014,1), (821480940,65949859987489,0), (827706600,94309026222889,0), (835259040,91499314167739,0),
  (849649500,92962402569514,1), (851332799,82716595229507,0), (853289759,89602111316957,0), (855535079,24425526493607,1), (857211660,85766891521789,1), (860944259,96699181922582,0),
  (878133960,40491220581289,1), (881186040,50554676058364,1), (895576500,52017764460139,1), (896597100,95946811747264,0), (897549779,119429218651982,1), (906774059,77137610267957,1),
  (912738899,27553552419632,1), (922083059,91331751479207,0), (927113040,9610037948989,1), (927877799,27577815908882,0), (932080079,95396232549857,0), (937489259,41560402601957,0),
  (942524100,55002173637889,0), (948545640,49353633340489,1), (981749279,71387509936982,0), (983319059,21998830947332,0), (996003540,11247823473364,1), (1018967040,53830247107114,1),
  (1040399640,93573842498614,0), (1041930540,96412670740864,1), (1056321000,97875759142639,0), (1058294279,16248730616357,0), (1063363140,10046780755489,1), (1066060440,117137156773114,1),
  (1073483399,50482549760882,1), (1087857540,55468032631489,1), (1090579259,57392329337582,0), (1102248000,56931121033264,1), (1109290140,95211628022989,1), (1135461240,77684723252614,1),
  (1136409059,37830757682957,0), (1150028399,121453255817132,1), (1154877059,117007722424832,1), (1162531559,124104793030457,0), (1178180640,96849413547364,1), (1181388240,36740085143239,0),
  (1224107640,55904775437989,1), (1226804940,36885666078739,0), (1227315240,121904932410739,0), (1231422059,61868943104207,0), (1270034640,14960137328614,0), (1295695440,38523451603114,0),
  (1304808059,67856825629832,0), (1307967059,6730163783582,0), (1358298707,25204443499292,0), (1365096240,125180503459489,0), (1384512059,77700869839832,1), (1387549440,82743660761239,0),
  (1399821059,91895011051082,1), (1410512940,125326084394989,1), (1437072959,42361097747207,1), (1444727459,49458168352832,1), (1454262660,57924537607414,1), (1456439940,84381446285614,1),
  (1457898059,83688752365457,0), (1461057059,22562090519207,1), (1468711559,29659161124832,1), (1476366059,36756231730457,0), (1477226160,100506961241164,0), (1487422440,39745291597489,1),
  (1500189660,16979899498039,0), (1505696159,29920860187457,1), (1513617959,113331803803457,0), (1516611600,110686881466639,0), (1523153160,59562323131789,1), (1533349440,124910138864989,0),
  (1548293940,2492170066864,0), (1552911059,107726937786707,0), (1579276440,83965500755614,1), (1584481500,68395619703889,1), (1585502100,112324666991014,1), (1590162959,58193024482832,0),
  (1597817459,65290095088457,0), (1605471959,72387165694082,0), (1608465600,28797605247889,1), (1612965960,15924437715664,0), (1631429100,71380028881639,0), (1658786159,45752786923082,0),
  (1666440659,52849857528707,1), (1676335500,112615828862014,0), (1681856460,17562223240039,0), (1694093940,44658648170614,0), (1704819960,60144646873789,0), (1717057440,87241071804364,0),
  (1722262500,71671190752639,0), (1727783460,102727070507539,1), (1735331159,116723492979332,1), (1740020940,3714010061239,1), (1742985659,123820563584957,1), (1743252959,74024951218457,0),
  (1746246600,32073176296639,1), (1752268140,26424635999239,1), (1754563799,37404529055132,1), (1758561959,88219092429707,0), (1768189500,30726552643264,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 104471297414602, [
  (802019,41564612531501,1), (2075339,98813622174326,0), (7946219,100925238981626,1), (13948200,120072721002352,0), (20275920,59481935647252,1), (23916179,6449797646351,0),
  (27488279,99184853559851,1), (34564320,44705470694002,1), (84895968,23610731645437,1), (99508500,46602875553352,0), (114817500,66802230353977,0), (119225639,92927992924826,0),
  (142747920,94967288675377,1), (151729200,49647943454227,0), (153634439,15941674640951,0), (157036320,80190823722127,1), (165152639,60172282437326,1), (177642720,77754076158877,0),
  (188116139,43794427193576,0), (207473519,20273400714626,1), (213679620,66651796720627,0), (234159779,77893641742976,0), (236315880,93142789824202,0), (248550239,65948725985201,1),
  (254673839,44766699869951,1), (271513739,49570870741451,1), (276364019,97249320360251,1), (294477239,33193015497701,1), (294817320,9766046174002,0), (297164700,52377585994852,0),
  (299327519,80871465116501,0), (303050279,28760076011726,1), (303492420,117896286016627,1), (307088820,121040140980877,1), (317780820,103119821063377,0), (322291019,64493609872751,0),
  (323564339,121742619515576,0), (326013779,12382220767976,1), (329435219,123854236322876,1), (360305939,120759948200951,1), (374096880,22718012276077,0), (374424120,89580794061877,0),
  (383269439,104382092957201,1), (391332179,122732569876976,0), (418309920,80227218956002,1), (429196439,71626382469701,1), (440714639,115856990266076,0), (447920280,114518923853452,0),
  (455561820,32695043515252,1), (467833320,17859652945252,1), (476945939,11548249980326,1), (486641639,83101279778576,0), (496896120,125066147090002,0), (499909439,121279880113451,1),
  (501148739,11901803680826,0), (535815000,54791803175227,0), (536106719,102563024506001,0), (540781920,115712571984127,1), (547075739,105255578570201,0), (552076679,8087583170726,0),
  (555648779,100822639084226,0), (557417700,17438161474852,1), (559070219,86185169262251,0), (560367720,78300004667002,0), (570392280,23894791504702,0), (574889519,10446687568376,1),
  (575676720,98499359467627,0), (593355780,117248566394077,0), (597853019,120178317701501,0), (601575779,68066928596726,0), (615966239,56122012838951,0), (619040880,93688718332327,1),
  (620967179,85063502816351,1), (643930679,68685647572601,1), (647502779,35311218109226,0), (679889700,52923514502977,0), (681794939,17579460165326,1), (686217420,118442214524752,0),
  (698148720,7875227118877,0), (701526420,12532083948502,0), (739240139,29054357474201,1), (757149120,90126722570002,0), (780112620,57371012082502,0), (785167139,122408132363576,1),
  (803722500,93006798743977,1), (808247279,46775716779851,1), (822637739,34830801022076,0), (827488019,82509250640876,1), (828761339,13648774906826,1), (838286820,33240972023377,1),
  (840634200,75852511844227,1), (846961920,15261726489127,1), (850602179,47394435755726,1), (851724839,123380405039951,0), (873415019,49753540153376,1), (873565679,31016580511976,0),
  (877137779,123751636425476,0), (894602880,78948648612952,1), (896378519,33375684909626,1), (897651839,90624694552451,1), (914491739,95428865423951,0), (917566380,46192938125452,1),
  (917893620,113055719911252,1), (919492679,124370355401351,1), (934393439,89642023237826,0), (941503500,22582021195852,1), (946470420,83502790004752,1), (955451700,38183444783602,1),
  (968991779,58240215450476,0), (980320439,56886312750326,1), (982142939,29563890748451,0), (1028069939,122917665637826,1), (1040365620,22431587562502,1), (1049210939,7752747019076,1),
  (1063975500,58067374223977,1), (1075236239,106893364094576,0), (1084251420,13078012456627,1), (1106656139,19227644327951,1), (1116196200,61112442124852,1), (1119146220,121974285317002,0),
  (1121163239,74137653607076,1), (1126120320,3665511734002,0), (1136812320,111854677193377,0), (1136825280,14614006866577,1), (1142887439,41028389419076,1), (1150250339,36577772248076,0),
  (1156121219,38689389055376,0), (1171940519,89060392738376,1), (1175663279,36949003633601,1), (1177819380,11253513605452,1), (1178146620,78116295391252,0), (1190053739,25004087875826,1),
  (1195054679,53945577853226,0), (1200782880,104607288494827,1), (1201756500,113752082052727,0), (1223359200,76398440352352,1), (1224720000,80996371565227,0), (1235980739,118357862765201,0),
  (1238668200,96597795152977,1), (1241618220,31350152968252,1), (1244995920,36007009797877,1), (1251642780,103054425182827,1), (1286864820,26594509075252,1), (1300291380,46738866633577,1),
  (1300618620,113601648419377,0), (1324228500,23127949703977,1), (1367467920,71492362826002,1), (1379399220,87034860797002,1), (1381756320,56715897872752,0), (1382218139,74912352156701,0),
  (1382776920,91691717626627,1), (1394027820,41880507302752,0), (1396725239,3712876058951,0), (1397065320,76915252673377,0), (1397078280,105784067723452,1), (1402362720,54279150309502,0),
  (1424689679,16276510792601,1), (1431683219,94374096884126,0), (1438072380,102423574462327,1), (1448775839,75884624833076,1), (1461363120,10421160383752,1), (1465615739,80688795704576,1),
  (1471739339,59506769589326,1), (1484973000,46056947045227,0), (1489939920,106977715854127,1), (1493580179,93252430438226,0), (1497152279,59878000974851,1), (1505248920,1067585277877,0),
  (1508480939,58524098274701,1), (1516393019,95611534835876,0), (1519537320,112400605701502,0), (1521884700,28902660145477,1), (1524834720,89764503337627,1), (1531808820,97565215131502,0),
  (1554407939,25768387787201,0), (1554772320,64809504644002,0), (1598816880,125352571803577,0), (1602157439,91799740674701,1), (1607445000,81542300073352,0), (1623298439,102744307432826,1),
  (1625120939,75421885430951,0), (1627720920,36552938306002,0), (1644356700,64388013173602,1), (1650684420,3797227818502,1), (1657331280,70844643203452,0), (1662615720,19339725789502,1),
  (1680281820,9220117665877,0), (1680743639,114219204741701,1), (1718214239,26641873400201,0), (1721288880,34728439454827,1), (1724337839,5459847284951,1), (1741177739,10264018156451,0),
  (1744252380,1972728967327,0), (1746178679,39205508133851,1), (1753172219,117303094225376,1), (1764141239,119995648289576,1), (1768189500,104471297414602,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 109594934094046, [
  (8893681,124141085083817,1), (14118181,103482457093817,1), (25106760,110752302531271,0), (29427181,34149536561942,0), (45927000,68650295984671,0), (46032181,75047958501317,1),
  (67369320,74862789096496,1), (79242300,89593153420171,0), (80637120,82651369145746,0), (90332820,117445212730246,1), (102205800,6066091677046,1), (113296320,33918150987121,0),
  (136259820,76500574620871,0), (139992181,121922708923817,1), (148132800,91230938944546,1), (155301181,52589788391942,1), (179261100,90102686694421,0), (185851260,30500811836896,0),
  (199405681,60024814740692,0), (202224600,6575624951296,1), (214714681,116801379585692,0), (218238181,61809914306942,1), (225144360,111771369079771,0), (225188100,49158048585046,1),
  (231778260,115665659104396,0), (239986800,9341662725796,0), (248856181,49253558620067,0), (263314800,118657347328921,1), (264165181,106030123465067,0), (279474181,36697202933192,1),
  (290976181,100706598383192,1), (294078600,50795834109421,1), (304989181,47251820756942,1), (309241800,77712709219546,0), (310092181,24140847246317,1), (320298181,104028385601942,1),
  (321594181,88150242696317,0), (335607181,34695465070067,1), (340005600,9851196000046,1), (350916181,91472029915067,0), (352212181,75593887009442,1), (355168800,36768071110171,0),
  (366225181,22139109383192,0), (369627181,90804783960692,0), (381534181,78915674228192,0), (408852360,74102302019146,0), (427461181,123135883386317,0), (430863181,65692072586942,1),
  (431859600,54071405158171,1), (445321681,105302218787567,1), (446172181,122468637431942,1), (454779360,33157663909771,0), (460630681,35969298255692,1), (469986300,123570703902046,0),
  (474967681,73127098935692,1), (476790181,109912281745067,0), (490276681,3794178403817,1), (492949800,40043642158921,1), (505585681,60570743248817,1), (515913300,82626065792671,1),
  (528160500,80114794655296,1), (539727181,119132407660067,1), (544708681,93569088628817,0), (546633360,77377873067896,1), (551512681,104790952406942,0), (561840300,41681427683296,1),
  (575618400,117674676014296,0), (605944681,68456377255067,1), (607767300,736789573921,0), (615523860,79015658592271,1), (620014500,124335003813421,1), (621253681,125232942100067,1),
  (631581181,81463340599442,1), (646890181,12130420067567,0), (651871681,112676586413192,1), (653694300,85901636841421,0), (657096181,92017958423192,0), (661450860,38071020482896,1),
  (665941500,83390365704046,0), (667472400,35785399795546,1), (670299181,64250705785067,0), (674956681,74184293824442,1), (685608181,121027270630067,0), (705574681,61627938137567,0),
  (706425181,78794356781942,1), (711868500,42445727594671,1), (713399400,120950247063046,0), (714011760,1020672398146,1), (718332181,66905247049442,1), (720883681,118404502982567,0),
  (736192681,49071582450692,1), (737043181,66238001095067,1), (780759000,44083513119046,0), (782119681,93291791608817,1), (782970181,110458210253192,0), (796456681,4340106911942,1),
  (798279181,41125289721317,1), (805865760,45240881556271,1), (815469120,58084586280121,0), (826686000,3138875009671,0), (827074681,117893236601942,1), (842383681,48560316070067,1),
  (848128320,9351368121496,1), (849649500,45721298643421,1), (851792760,4296243446896,0), (872613000,88303722277171,1), (873001681,36003960383192,1), (884359620,59722371804496,0),
  (894055320,94516215388996,0), (897719760,89461090714396,0), (907323120,102304795438246,1), (930286620,18777733695121,0), (930552181,20576425135067,0), (939982320,53571577279621,0),
  (945861181,77352989980067,0), (961170181,8020069448192,1), (962945820,96154000913371,0), (964467000,6414446058421,1), (989573760,7571814495646,0), (991788181,121573199138192,0),
  (996445681,5397301800692,0), (999177120,20415519219496,1), (1005947100,109756112986921,1), (1008872820,55209362803996,1), (1009203181,10674610712567,1), (1010394000,91579293325921,1),
  (1024512181,67451175557567,0), (1027063681,118950431490692,0), (1031836320,97791786437746,1), (1039821181,124227740402567,1), (1051874100,68811474877546,0), (1055130181,54894819870692,1),
  (1070439181,111671384715692,1), (1072990681,37061155271942,1), (1088299681,93837720116942,1), (1089150181,111004138761317,1), (1097801100,27866836768171,0), (1103608681,24504799585067,1),
  (1104459181,41671218229442,0), (1146653820,58484933852746,0), (1181854800,56421497402671,0), (1232186448,32778143912551,1), (1235538360,93755728311646,1), (1235582100,31142407816921,0),
  (1238507820,102705143010871,1), (1267350181,8565997956317,0), (1282659181,65342562801317,0), (1304428860,95393513836021,0), (1327392360,11866452092896,1), (1348552681,50163439466942,0),
  (1350355860,54448875726646,0), (1363861681,106940004311942,1), (1365562800,18752430342046,0), (1379170681,37607083780067,0), (1379340900,94745678673046,0), (1409788681,25050728093192,1),
  (1425097681,81827292938192,0), (1425267900,53801040563671,1), (1430200681,58716319427567,0), (1445509681,115492884272567,1), (1460818681,46159963740692,1), (1465173360,15142023141646,1),
  (1471194900,12856402454296,0), (1491436681,33603608053817,1), (1492627500,103043791996546,1), (1492732681,17725465148192,1), (1508041681,74502029993192,1), (1511100360,100306870409146,0),
  (1517734260,104201160433771,1), (1525942800,123986649432046,0), (1540085400,14494187978671,0), (1558221181,78444846996317,1), (1563048900,57076611612421,1), (1573530181,9111926464442,0),
  (1584481500,21154515777796,1), (1586012400,99659035246171,1), (1607445000,63736939411546,0), (1619191620,35155588938871,0), (1619457181,53332135622567,1), (1631939400,58714397136796,0),
  (1650075181,40775779935692,0), (1653372000,22792301302171,1), (1664938681,4487420953817,0), (1669920181,105033587299442,1), (1678478760,23949669739396,1), (1686687300,43735158737671,0),
  (1701442260,66532093373146,1), (1722262500,24430086826546,1), (1726174681,105484194956942,0), (1737676681,43384105030067,1), (1741483681,36151274425067,1), (1746465181,10587955393817,1),
  (1747369260,25587455263771,0), (1751689681,116038812780692,0), (1755577800,45372944262046,0), (1756792681,92927839270067,1), (1768189500,109594934094046,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 195677443086833, [
  (4439,110579866122079,0), (2699039,182662263634204,1), (3832920,211324158521183,1), (10863720,6046951636433,0), (12003120,82918692332183,0), (12022319,81391607472529,1),
  (12337920,231948124383683,0), (12905039,195036643151704,0), (13540079,75115156316554,1), (15896520,87066401022308,0), (17014439,131203831984579,0), (24585239,82154803330954,1),
  (27873720,47294883361433,1), (29013120,124166624057183,1), (29504520,120064746402308,1), (31616039,217723005600454,1), (35002800,31762745515208,1), (36378720,67918849223933,1),
  (37462680,56078510388608,1), (38009520,140688712264808,1), (39357479,117004722535054,1), (43296239,104841165779704,1), (45931439,166264573950829,0), (48610800,64761090895208,0),
  (49079639,16570591888204,0), (49261079,118425484627804,1), (52012800,73010677240208,0), (54547319,132951522128779,1), (56367479,137628688397554,1), (56904120,6528177506558,1),
  (65636039,20764131613579,1), (66115080,146732298113108,1), (66271079,139049450490304,0), (68080680,130324787493608,0), (73914120,47776109231558,1), (79017120,60150488749058,1),
  (79457519,141980236073029,0), (81648000,155460709654958,1), (81652439,209574902262079,0), (83464319,168012264095029,0), (84347039,43450494062329,1), (87522120,80774454611558,1),
  (88882920,179357011434308,0), (90153000,176084675517458,0), (92088479,180939016708804,0), (95006639,72255299716954,0), (95913720,212286610261433,0), (98658000,196708641379958,0),
  (98662439,230198868124579,1), (100474319,188636229957529,1), (101357039,64074459924829,1), (103995479,195375792812554,1), (107163000,217332607242458,1), (108374519,177040978039279,1),
  (111547800,217378438277708,1), (112923720,15327736274558,1), (115178519,185290564384279,0), (118026720,27702115792058,1), (119002079,202983744664054,1), (124026239,17451202494079,1),
  (124944239,203836201919704,0), (126531720,48326081654558,0), (127809479,224249345020054,1), (131564520,129345531040433,1), (133660800,32793943808333,0), (134155080,73517219301233,0),
  (134383439,35302390723954,1), (135036720,68950047517058,1), (136012079,223607710526554,1), (136195319,231946558268779,1), (140069520,149969496902933,0), (141954239,224460167782204,1),
  (144095519,220351306350529,0), (154723079,8087267263429,1), (156268080,127139530543733,1), (161105519,2768466501154,0), (161635680,118981606269233,0), (164773080,147763496406233,0),
  (166448639,158875956339454,0), (171733079,28711233125929,1), (172572120,48807307524683,0), (172799039,150695116547329,1), (173278080,168387462268733,1), (173932920,147389864347433,0),
  (175203000,144117528430583,1), (176757239,81385496667829,0), (182122319,49424460385654,1), (182437920,168013830209933,0), (183005039,163069496064829,1), (183458639,179499922201954,0),
  (183748680,172603917511733,1), (188664239,95822272771579,0), (188811000,177115873810583,1), (188926319,57674046730654,1), (189468720,200943429037058,0), (189582120,90055239249683,1),
  (190746479,62351212999429,1), (190942920,188637796072433,1), (194685239,50187656244079,0), (195468239,104071859116579,0), (195711120,51982743538433,1), (203076720,233941774417058,1),
  (204216120,72606709400933,0), (204550920,221636141452433,1), (207454079,72021561437179,0), (207618120,80856295745933,1), (209457479,85037575448179,0), (211581720,16358934567683,0),
  (213396239,72874018692829,1), (213836519,66702760674904,1), (214326000,780965686208,1), (216614520,97378383953558,0), (218710800,826796721458,1), (222835439,142547013208954,0),
  (224647319,100984375041904,1), (226467479,105661541310679,0), (227215800,21450762583958,0), (230406239,93497984555329,1), (238180680,66390493319858,0), (238727520,151000695196058,0),
  (240823800,54449107963958,1), (241318080,95172383456858,0), (247232520,171624661058558,0), (247416239,114121950417829,0), (248199239,168006153290329,0), (254447039,11483346975454,1),
  (260106239,182442929394079,1), (265106639,40288152630079,0), (266127120,37464126300308,0), (268798680,140636770424858,0), (270574319,156669082870654,0), (271230120,49838505817808,1),
  (271457039,32107312837954,1), (274632120,58088092162808,0), (279735120,70462471680308,0), (287584319,177293048733154,0), (288240120,91086437542808,0), (288467039,52731278700454,0),
  (289102079,171016597577179,0), (289600920,189668994365558,1), (290871000,186396658448708,0), (291105479,184032611588179,0), (294126239,223690861119079,0), (297909479,192282197933179,0),
  (298105920,210292960228058,1), (300827639,83598480941329,0), (304483439,3335243637079,1), (305136720,5015753343308,0), (306295319,199979411181904,0), (310239720,17390132860808,1),
  (312265800,227690421208958,0), (313641720,25639719205808,1), (315272520,98409582246683,0), (317837639,104222446803829,0), (318858239,200742607040329,0), (321493439,23959209499579,0),
  (322146720,46263685068308,1), (324188039,96041607011704,0), (325873800,22481960877083,0), (326368080,63205236369983,0), (327249720,58638064585808,1), (332282520,139657513971683,1),
  (336095039,110478383115454,0), (336548639,126908809252579,1), (338009519,217257711471154,0), (340315319,3020537195029,1), (342883800,63729892602083,0), (343836479,9760100050054,1),
  (345343680,88045657475483,0), (351388800,84353858464583,0), (353105039,131102348977954,1), (353558639,147532775115079,1), (353848680,108669623337983,0), (358843079,17368051901554,0),
  (358951680,121044002855483,0), (359909039,139351935322954,1), (360846479,30384065912554,1), (362353680,129293589200483,0), (364785239,18220509157204,0), (367416000,133805545499333,0),
  (367456680,141667968717983,1), (370750079,31804828005304,1), (371816039,153788711426704,1), (374224439,87893503673329,1), (374316120,8672415227183,0), (375921000,154429511361833,0),
  (377554079,40054414350304,0), (381024000,166803890879333,0), (381681720,190631446105808,0), (382821120,29296381089683,1), (383155920,178325813141183,1), (383496239,40906871605954,1),
  (384466680,182915900442983,0), (388826039,174412677289204,1), (389279639,190843103426329,1), (392931000,195677443086833,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1, [
  (50331648,336306354311656,1), (100663296,78660889983586,0), (150994944,1788023351950291,1), (201326592,139661722504396,1), (251658240,467225664305401,1), (301989888,1380591789529681,1),
  (352321536,1488393351646111,1), (402653184,968382292988566,0), (452984832,698321508213421,0), (503316480,1412987640614551,0), (553648128,2067600183376456,0), (603979776,651910593309886,1),
  (654311424,150863934606841,0), (704643072,423290641127446,0), (754974720,1779982036908076,0), (805306368,136456414972606,1), (855638016,649184822161786,1), (905969664,422025636192616,0),
  (956301312,1341416503180846,1), (1006632960,360458557559101,1), (1056964608,961440346519381,0), (1107296256,1363202168729311,1), (1157627904,574117102119016,1), (1159816439,484792625454638,0),
  (1162123319,876626370782663,0), (1164436679,1612819456210463,1), (1165259639,325369369337513,0), (1190434439,391984779073388,1), (1192741319,783818524401413,1), (1195054679,1520011609829213,1),
  (1195877639,232561522956263,0), (1246209287,455476153796528,0), (1296540935,1256549447816618,1), (1346872583,1399703253503783,0), (1397204231,132215116885898,0), (1447535879,1994651441495213,0),
  (1497867527,949393587130853,0), (1548199175,1523641851219443,1), (1598530823,1684635990417608,0), (1620985079,1372344014253713,0), (1621393319,1628369926470788,1), (1623706679,220701760491713,1),
  (1624212119,1354395271391663,1), (1649704439,1143728334761513,0), (1680588119,162624672622913,0), (1682629319,1442754233708288,1), (1685765639,891497232263138,1), (1711206119,69816826241663,1),
  (1713247319,1349946387327038,1), (1716383639,798689385881888,1), (1717329719,1766344258090913,1), (1741824119,2120870231267288,0), (1743457079,1001112628728713,0), (1743865319,1257138540945788,1),
  (1746178679,1993331626373588,0), (1747001639,705881539500638,1), (1747947719,1673536411709663,0), (1748044919,407342758985663,0), (1774075079,908304782347463,0), (1776796679,1900523779992338,1),
  (1777302119,890356039485413,0), (1778565719,1580728565328413,0), (1778662919,314534912604413,0), (1802794439,679689102855263,1), (1804693079,815496935966213,0), (1808237639,520265846738138,1),
  (1833678119,1842446692123538,1), (1835719319,978715001802038,0), (1838032679,1714908087229838,1), (1838538119,704740346722913,0), (1839801719,1395112872565913,1), (1890133367,1254839464567553,0),
  (1940465015,2082517674550268,0), (1990796663,1277794009196933,1), (2041128311,426703743342923,1), (2091459959,366780209908613,0), (2141791607,1102195568112503,1), (2192123255,1703048748163718,1),
  (2242454903,916165416321383,1), (2263963079,1567240491654338,1), (2264371319,1823266403871413,1), (2292682439,1338624812162138,1), (2292948119,450328996404788,0), (2297302679,322790391511088,1),
  (2299168919,880662775530038,1), (2325199079,1381624798891838,0), (2325607319,1637650711108913,0), (2329786919,787854929148788,1), (2353918439,1153009119399638,1), (2355817079,1288816952510588,0),
  (2358538679,137174698748588,0), (2359361639,993585863282513,0), (2360307719,1961240735491538,1), (2360404919,695047082767538,0), (2386435079,1196009106129338,1), (2389979639,900778016901263,0),
  (2415154439,967393426637138,0), (2415420119,79097610879788,1), (2417461319,1359227171965163,0), (2421543719,1775625042729038,0), (2447671079,1010393413366838,1), (2448079319,1266419325583913,1),
  (2450392679,2002612411011713,0), (2452161719,1682817196347788,0), (2452258919,416623543623788,1), (2478697319,1173611479202663,1), (2481010679,1909804564630463,0), (2531342327,28455958519853,0),
  (2581673975,1064023744396568,0), (2632005623,2026361474142233,1), (2682337271,1188264306781598,0), (2732668919,166851484837538,1), (2783000567,1305052896336053,0), (2833332215,2113795652281268,1),
  (2883663863,950112464131058,1), (2906941079,1762136969054963,1), (2910168119,1744188226192913,1), (2941103639,1374098033445638,0), (2942146919,1075559252930663,0), (2968585319,1832547188509538,0),
  (2971721639,1281290187064388,1), (2997162119,459609781042913,1), (2999203319,1739739342128288,1), (3003285719,12275961485288,1), (3003382919,889943560168163,1), (3027780119,366801934661663,0),
  (3029821319,1646931495747038,1), (3032640119,1372956840667913,0), (3033903719,2063329366510913,0), (3034000919,797135713786913,1), (3058398119,273994088280413,0), (3062752679,146455483386713,1),
  (3063258119,1280148994286663,0), (3063575639,1002866647920638,0), (3064521719,1970521520129663,0), (3089016119,181186241899163,0), (3090649079,1205289890767463,0), (3091057319,1461315802984538,0),
  (3093370679,53647637005463,0), (3095236919,611520021024413,0), (3119634119,88378395517913,0), (3121267079,1112482044386213,0), (3121675319,1368507956603288,0), (3124494119,1094533301524163,0),
  (3124811639,817250955158138,1), (3175143287,65683198995278,1), (3225474935,87170583412868,0), (3275806583,35427911699408,0), (3326138231,327111594286523,1), (3376469879,435479622290213,0),
  (3426801527,559600632329603,1), (3477133175,354262986815693,0), (3527464823,320360648613233,1), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1184134465573406, [
  (5359079,2058659966417728,0), (18892440,466241712520931,1), (29160119,38438408262928,0), (30618000,1091326619192156,1), (46510319,1655769811200178,1), (61916400,2092207682499281,1),
  (66595079,1965852120036478,0), (76447800,489607683749531,1), (107065800,396799837368281,0), (157397448,1659238588007711,0), (184388400,1720976296974281,1), (212868119,1903876120526053,1),
  (215006400,1628168450593031,0), (251249040,2001077252008181,1), (252875520,21526154534231,0), (261176400,501363344291156,1), (274104119,1811068274144803,1), (276242400,1442552757830531,1),
  (278199479,168267255460978,0), (283085399,453970072460578,0), (284446199,118418147877703,1), (291794400,408555497909906,1), (312485040,1815461559245681,0), (314111520,1979771713178606,0),
  (322412400,315747651528656,1), (335340119,1718260427763553,0), (339435479,75459409079728,1), (345682199,25610301496453,0), (353030400,222939805147406,1), (373721040,1629845866483181,0),
  (383648400,130131958766156,1), (395895600,521781070495031,1), (400172519,891769727228053,1), (405557399,268354379698078,1), (405965520,1701348174034856,0), (426513600,428973224113781,0),
  (436583520,1608540327653606,0), (457131600,336165377732531,1), (466793399,175546533316828,0), (508780440,1125177421827806,1), (518367600,150549684970031,1), (528029399,82738686935578,0),
  (535717800,1241351239437656,0), (539398440,1032369575446556,0), (544699199,795915426460828,1), (551124000,1657454482117781,1), (570016440,939561729065306,0), (581742000,1564646635736531,1),
  (596953800,1055735546675156,0), (599869919,422368264197553,1), (605935199,703107580079578,1), (612360000,1471838789355281,0), (625190519,993121788038053,0), (627571800,962927700293906,0),
  (631252440,753946036302806,0), (650501399,2040984245579953,0), (658189800,870119853912656,0), (686426519,900313941656803,0), (704214000,1193415250211531,0), (706352519,427730495321803,1),
  (722341919,236752571435053,1), (747662519,807506095275553,1), (750043800,591696314768906,1), (783577919,143944725053803,1), (828824519,242114802559303,1), (879156167,1609713482039518,1),
  (906049919,2102190283698178,1), (912523320,213535276714106,0), (931370519,529082556131803,1), (981702167,801548648313268,1), (1018325520,1989052497816731,1), (1034995320,1986165142595981,0),
  (1038873600,716677547895656,0), (1048943520,1896244651435481,0), (1065613320,1893357296214731,1), (1096231320,1800549449833481,0), (1100109600,531061855133156,0), (1130727600,438254008751906,1),
  (1148758319,2129089827744553,0), (1153534079,1390443472472728,1), (1168843079,295310885173978,1), (1178695800,1436247716838281,0), (1182376440,1227266052847181,1), (1194102000,1852350959518406,1),
  (1202986199,870161703565828,0), (1209994319,2036281981363303,1), (1212994440,1134458206465931,1), (1214770079,1297635626091478,1), (1230079079,202503038792728,1), (1238571119,1421275319343553,0),
  (1239931800,1250632024075781,1), (1255338000,1666735266755906,0), (1257975479,827202964767853,0), (1271230319,1943474134982053,1), (1285956000,1573927420374656,1), (1299807119,1328467472962303,0),
  (1315116119,233334885663553,1), (1331785800,972208484932031,0), (1347192000,1388311727612156,0), (1362403800,879400638550781,1), (1376352119,140527039282303,0), (1393021800,786592792169531,1),
  (1413787079,2067940751055853,1), (1437588119,47719192901053,1), (1447930199,498930318040828,1), (1498261847,160720781033668,1), (1509166199,406122471659578,1), (1536259079,1882325058293353,1),
  (1555501320,408431754114731,0), (1560060119,2005964751545428,0), (1564155479,363163732861603,0), (1569041399,648866549861203,1), (1616737320,222816061352231,1), (1621296119,1913156905164178,1),
  (1631638199,220506778897078,0), (1647355320,130008214970981,1), (1677973320,37200368589731,1), (1681851600,911574025296281,1), (1712469600,818766178915031,0), (1739209320,1995445927234106,1),
  (1743087600,725958332533781,0), (1748044919,1898013021659428,0), (1764118440,1607778223010306,1), (1794736440,1514970376629056,0), (1809280919,1805205175278178,0), (1849910519,1280826111819928,1),
  (1882909800,1445528501476406,0), (1886590440,1236546837485306,1), (1913527800,1352720655095156,0), (1936457399,92019471573703,1), (1944145800,1259912808713906,1), (1947826440,1050931144722806,0),
  (1997693399,2143072876599328,0), (2005381800,1074297115951406,0), (2035999800,981489269570156,1), (2086331448,1269445633206461,1), (2094854519,909594726294928,0), (2113225319,1739296872943303,1),
  (2157111119,29157623624803,0), (2174461319,1646489026562053,0), (2194546079,1956571335398353,0), (2198479320,603328231515356,1), (2235697319,1553681180180803,1), (2255782079,1863763489017103,1),
  (2279583119,1987403182269178,0), (2312339400,1702414727698031,0), (2317018079,1770955642635853,1), (2340819119,1894595335887928,0), (2358169319,1368065487418303,1), (2382187320,46481153227856,0),
  (2402055119,1801787489506678,1), (2412805320,2097534558253481,0), (2439490079,1585339949873353,0), (2465429400,1238375495791781,0), (2480981400,204378235871156,1), (2511599400,111570389489906,1),
  (2526665400,1052759803029281,0), (2533508399,259073595059953,0), (2542217400,18762543108656,0), (2543931479,1022099442168478,1), (2550178199,972250334585203,1), (2585763119,1523363950362928,0),
  (2634071400,1884200255371781,0), (2654762040,1147245065300681,1), (2656388520,1311555219233606,0), (2666403479,836483749405978,0), (2672650199,786634641822703,0), (2685380040,1054437218919431,1),
  (2687006520,1218747372852356,1), (2737338168,584193743459036,1), (2778452399,2031703460941828,0), (2788875479,650868056643478,0), (2839207127,1598356551504568,1), (2839688399,1938895614560578,0),
  (2850292919,227471786796928,0), (2856358199,508211102678953,0), (2900924399,1846087768179328,0), (2911528919,134663940415678,1), (2917594199,415403256297703,1), (2967925847,1441469061094918,0),
  (2972084519,1281562682029303,0), (2972764919,41856094034428,1), (3023096567,1864213220782768,0), (3073428215,1230552423883183,1), (3093341400,492082559653031,1), (3115658520,2063298774921731,1),
  (3144650040,1806180774607556,1), (3156472919,1907293806297553,0), (3206804567,416410817235268,0), (3215813400,120851174128031,1), (3217028519,910331296504303,0), (3238130520,1692067389396731,1),
  (3258338519,1290106896458053,0), (3268748520,1599259543015481,1), (3278264519,817523450123053,1), (3297740040,1342141542701306,0), (3319574519,1197299050076803,1), (3329984520,1413643850252981,1),
  (3380316168,1168883175660911,0), (3380810519,1104491203695553,0), (3399181319,1934193350343928,1), (3400736519,631907757360553,0), (3442046519,1011683357314303,0), (3443067119,224054101025428,1),
  (3493398767,301623715806268,1), (3503282519,918875510933053,1), (3521653319,1748577657581428,1), (3524653440,559049558902181,1), (3536379000,1184134465573406,1)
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

private def list_0 : List ℕ := [1449443, 1450155, 1450869, 1451123, 1458893, 1459605, 1460319, 1460573, 1591779, 1591905, 1592619, 1592775, 1600643, 1610175, 1610805, 1611773, 1619625, 1620255, 1621223, 1621515, 1629075, 1629579, 1629705, 1630419, 1630673, 1630965, 1630995, 1639029, 1639869, 1640025]
private def rows_ok_0 : PLift (checkRows orbitTable list_0 [
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,80,93),(18,65,42),(8,82,60),(16,88,80),(20,68,195),(14,21,32),(4,35,26),(3,4,29),(9,69,61),(10,86,80),(19,183,127),(21,166,108),(12,129,109),(11,149,127),(17,139,135),(22,66,57),(24,164,19),(23,0,24),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,52,1),(18,69,51),(8,59,41),(16,137,131),(20,33,162),(15,86,13),(5,77,37),(6,35,151),(9,22,16),(10,28,23),(19,125,48),(21,50,177),(12,55,36),(11,136,120),(17,175,170),(22,95,82),(24,8,90),(23,0,25),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,85,62),(18,45,20),(8,67,53),(16,162,154),(20,137,73),(13,10,22),(5,148,113),(6,61,34),(9,183,176),(10,172,168),(19,173,117),(21,14,148),(12,137,123),(11,16,2),(17,72,69),(22,151,144),(24,165,21),(23,0,26),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,58,86),(18,74,57),(8,43,27),(16,46,39),(20,134,69),(14,29,2),(4,12,2),(3,3,31),(9,25,19),(10,194,191),(19,155,98),(21,81,7),(12,15,0),(11,180,167),(17,73,70),(22,119,115),(24,208,80),(23,0,27),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,63,29),(18,113,134),(8,96,107),(16,81,86),(20,124,63),(14,37,16),(4,19,28),(3,33,2),(9,36,43),(10,181,183),(19,188,134),(21,167,112),(12,151,159),(11,140,154),(17,20,22),(22,160,165),(24,168,27),(23,0,28),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,35,34),(18,122,147),(8,76,93),(16,132,136),(20,92,26),(15,23,71),(5,16,47),(6,1,40),(9,187,192),(10,118,122),(19,131,61),(21,53,182),(12,78,89),(11,125,142),(17,52,56),(22,189,2),(24,9,96),(23,0,29),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,68,1),(18,99,112),(8,89,102),(16,153,164),(20,0,133),(13,30,1),(5,84,128),(6,36,73),(9,155,160),(10,64,72),(19,179,124),(21,16,151),(12,156,172),(11,10,27),(17,158,162),(22,55,63),(24,169,28),(23,0,30),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,41,19),(18,129,160),(8,58,78),(16,38,49),(20,193,128),(14,8,23),(4,37,7),(3,32,7),(9,190,0),(10,83,90),(19,163,112),(21,83,12),(12,40,57),(11,174,184),(17,160,164),(22,19,28),(24,2,88),(23,0,31),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,40,62),(18,81,142),(8,22,70),(16,114,63),(20,119,109),(13,41,20),(5,142,100),(6,90,56),(9,54,9),(10,109,56),(19,72,55),(21,183,169),(12,132,176),(11,75,122),(17,140,11),(22,0,26),(24,68,158),(23,0,40),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,3,43),(18,107,6),(8,94,142),(16,73,20),(20,151,138),(15,61,16),(5,79,42),(6,39,155),(9,161,112),(10,21,167),(19,194,176),(21,82,61),(12,184,44),(11,193,61),(17,3,77),(22,157,183),(24,43,139),(23,0,41),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,30,8),(18,89,154),(8,103,152),(16,105,48),(20,56,44),(13,46,23),(5,152,122),(6,67,37),(9,129,82),(10,161,112),(19,57,37),(21,44,23),(12,75,127),(11,100,148),(17,105,185),(22,27,52),(24,186,85),(23,0,42),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,60,66),(18,71,136),(8,19,73),(16,23,166),(20,143,125),(15,77,28),(5,112,78),(6,0,130),(9,58,12),(10,142,94),(19,126,110),(21,184,170),(12,86,138),(11,135,177),(17,37,109),(22,106,127),(24,146,33),(23,0,43),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,9,76),(18,169,98),(8,125,6),(16,1,146),(20,48,39),(14,28,19),(4,20,29),(3,35,5),(9,181,138),(10,171,126),(19,76,60),(21,190,178),(12,87,164),(11,3,94),(17,58,134),(22,32,73),(24,187,93),(23,0,44),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,74,8),(18,60,31),(8,159,74),(16,77,44),(20,123,114),(15,72,38),(5,104,53),(6,115,59),(9,144,116),(10,60,36),(19,162,151),(21,40,28),(12,130,41),(11,121,28),(17,44,126),(22,134,192),(24,155,53),(23,0,45),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,65,16),(18,66,40),(8,121,34),(16,62,28),(20,80,71),(15,47,22),(5,114,68),(6,132,82),(9,102,75),(10,4,175),(19,12,196),(21,84,71),(12,35,149),(11,176,103),(17,172,53),(22,152,16),(24,49,145),(23,0,46),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,72,5),(18,68,49),(8,109,24),(16,145,120),(20,177,170),(14,18,5),(4,23,10),(3,23,15),(9,105,79),(10,169,139),(19,53,42),(21,113,103),(12,191,116),(11,41,157),(17,71,163),(22,178,40),(24,40,141),(23,0,47),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,55,43),(18,110,124),(8,170,117),(16,69,52),(20,187,180),(15,12,99),(5,45,67),(6,81,101),(9,113,97),(10,153,132),(19,168,160),(21,43,34),(12,152,92),(11,117,58),(17,120,13),(22,35,109),(24,156,58),(23,0,48),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,49,53),(18,114,133),(8,139,87),(16,57,33),(20,141,132),(15,96,81),(5,50,76),(6,97,125),(9,73,55),(10,96,76),(19,16,11),(21,90,79),(12,62,2),(11,170,123),(17,50,141),(22,56,126),(24,54,148),(23,0,49),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,54,38),(18,118,143),(8,119,68),(16,142,123),(20,41,36),(14,34,26),(4,5,14),(3,18,24),(9,78,59),(10,59,45),(19,58,49),(21,115,109),(12,20,166),(11,30,175),(17,156,46),(22,77,149),(24,44,144),(23,0,50),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,33,71),(18,127,152),(8,61,11),(16,24,12),(20,42,37),(15,62,42),(5,65,98),(6,144,20),(9,188,168),(10,176,157),(19,96,92),(21,159,155),(12,77,23),(11,114,66),(17,101,191),(22,98,164),(24,32,138),(23,0,51),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,39,82),(18,5,61),(8,184,162),(16,64,56),(20,49,46),(15,57,46),(5,139,75),(6,51,147),(9,87,77),(10,49,42),(19,171,170),(21,45,42),(12,171,145),(11,108,81),(17,6,102),(22,129,22),(24,159,62),(23,0,52),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,74,8),(18,148,31),(8,86,57),(16,102,92),(20,172,167),(13,29,28),(5,48,149),(6,128,65),(9,130,121),(10,79,74),(19,93,90),(21,189,187),(12,18,188),(11,34,7),(17,68,167),(22,186,74),(24,72,171),(23,0,53),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,31,91),(18,8,67),(8,153,128),(16,53,40),(20,5,196),(15,33,27),(5,146,87),(6,68,12),(9,49,35),(10,189,179),(19,21,19),(21,91,86),(12,84,58),(11,161,147),(17,133,27),(22,148,41),(24,57,151),(23,0,54),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,64,53),(18,157,43),(8,161,141),(16,78,66),(20,106,104),(13,36,33),(5,58,8),(6,99,49),(9,11,7),(10,129,123),(19,82,79),(21,48,46),(12,162,141),(11,64,33),(17,38,130),(22,17,107),(24,192,105),(23,0,55),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,37,76),(18,9,75),(8,137,115),(16,134,128),(20,102,99),(14,11,10),(4,30,17),(3,9,0),(9,51,39),(10,151,144),(19,65,62),(21,116,114),(12,47,22),(11,21,190),(17,39,132),(22,173,70),(24,47,147),(23,0,56),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,15,8),(18,17,80),(8,81,56),(16,22,16),(20,103,100),(15,4,104),(5,4,108),(6,110,57),(9,159,151),(10,69,57),(19,104,102),(21,160,158),(12,99,80),(11,104,86),(17,188,80),(22,191,79),(24,36,140),(23,0,57),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,89,86),(18,141,32),(8,120,104),(16,186,176),(20,156,150),(15,8,1),(5,21,133),(6,96,52),(9,172,164),(10,140,131),(19,32,28),(21,19,17),(12,49,24),(11,5,179),(17,48,146),(22,112,1),(24,0,122),(23,0,58),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,55,43),(18,41,124),(8,100,106),(16,94,98),(20,30,32),(13,3,8),(5,145,6),(6,91,114),(9,99,100),(10,173,177),(19,97,100),(21,191,193),(12,45,51),(11,25,31),(17,151,51),(22,85,187),(24,75,174),(23,0,59),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,46,91),(18,47,135),(8,172,178),(16,71,74),(20,164,166),(13,12,13),(5,153,17),(6,69,86),(9,175,179),(10,25,29),(19,84,86),(21,51,52),(12,180,189),(11,51,65),(17,115,17),(22,117,21),(24,194,107),(23,0,60),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,77,48),(18,29,119),(8,98,108),(16,0,4),(20,50,51),(15,103,107),(5,115,136),(6,2,29),(9,106,108),(10,9,13),(19,144,145),(21,192,195),(12,190,5),(11,99,102),(17,47,150),(22,190,100),(24,154,60),(23,0,61),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_1 : List ℕ := [1640415, 1640445, 1647893, 1648479, 1649573, 1657425, 1658055, 1658769, 1658925, 1659315, 1790229, 1790355, 1799093, 1799175, 1800519, 1801095, 1809129, 1809255, 1810545, 1817993, 1818579, 1819419, 1819673, 1819965, 1819995, 1828029, 1829123, 1836893, 1836975, 1837605]
private def rows_ok_1 : PLift (checkRows orbitTable list_1 [
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,3,43),(18,82,6),(8,94,105),(16,18,20),(20,161,163),(15,49,52),(5,95,126),(6,76,98),(9,128,131),(10,160,163),(19,111,114),(21,161,163),(12,122,134),(11,101,110),(17,66,171),(22,88,195),(24,38,143),(23,0,62),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,70,19),(18,34,126),(8,138,148),(16,178,184),(20,18,19),(15,54,59),(5,121,143),(6,66,87),(9,145,148),(10,34,41),(19,36,38),(21,21,24),(12,69,82),(11,188,8),(17,128,34),(22,10,114),(24,4,125),(23,0,63),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,23,56),(18,116,87),(8,5,42),(16,161,174),(20,155,158),(14,0,3),(4,21,1),(3,36,16),(9,30,48),(10,35,46),(19,103,109),(21,6,9),(12,193,33),(11,160,187),(17,64,178),(22,122,37),(24,196,111),(23,0,64),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,39,82),(18,97,61),(8,112,149),(16,89,104),(20,91,97),(13,24,31),(5,80,12),(6,60,154),(9,72,85),(10,66,77),(19,105,113),(21,196,3),(12,66,101),(11,14,63),(17,35,137),(22,180,105),(24,76,177),(23,0,65),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,6,48),(18,131,101),(8,164,13),(16,126,140),(20,23,27),(14,9,14),(4,0,25),(3,34,19),(9,185,3),(10,137,149),(19,77,83),(21,120,129),(12,88,131),(11,1,49),(17,2,107),(22,169,94),(24,55,153),(23,0,66),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,90,91),(18,11,12),(8,39,110),(16,50,72),(20,35,43),(15,93,10),(5,106,107),(6,116,117),(9,193,18),(10,124,146),(19,186,1),(21,47,58),(12,42,106),(11,83,145),(17,55,169),(22,30,155),(24,163,69),(23,0,67),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,83,1),(18,18,23),(8,2,69),(16,31,58),(20,184,189),(15,78,95),(5,117,124),(6,133,141),(9,150,171),(10,67,87),(19,31,40),(21,94,104),(12,148,16),(11,144,9),(17,183,90),(22,47,176),(24,63,162),(23,0,68),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,13,62),(18,166,0),(8,14,85),(16,59,90),(20,85,96),(13,5,15),(5,27,38),(6,4,21),(9,119,137),(10,14,39),(19,95,107),(21,56,64),(12,30,102),(11,29,107),(17,83,194),(22,113,45),(24,198,115),(23,0,69),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,41,19),(18,151,160),(8,126,1),(16,177,13),(20,176,181),(15,90,7),(5,147,2),(6,92,113),(9,52,71),(10,192,17),(19,150,157),(21,1,8),(12,43,115),(11,78,146),(17,9,119),(22,185,125),(24,157,65),(23,0,70),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,65,16),(18,30,40),(8,121,187),(16,10,28),(20,83,94),(15,35,63),(5,130,141),(6,17,32),(9,70,91),(10,143,170),(19,120,129),(21,164,173),(12,163,39),(11,79,153),(17,33,144),(22,84,25),(24,41,149),(23,0,71),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,88,25),(18,139,14),(8,147,52),(16,6,160),(20,14,75),(13,14,34),(5,86,18),(6,63,157),(9,17,184),(10,53,24),(19,172,33),(21,22,88),(12,1,105),(11,95,182),(17,65,49),(22,53,9),(24,109,20),(23,0,80),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,45,8),(18,3,56),(8,20,122),(16,149,121),(20,45,101),(15,3,41),(5,22,118),(6,7,93),(9,127,98),(10,162,127),(19,116,154),(21,121,165),(12,65,169),(11,17,128),(17,129,113),(22,18,163),(24,82,204),(23,0,81),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,54,38),(18,59,143),(8,54,180),(16,99,68),(20,142,3),(14,7,25),(4,4,6),(3,26,28),(9,147,123),(10,113,91),(19,178,39),(21,31,99),(12,157,95),(11,23,158),(17,186,176),(22,83,54),(24,14,160),(23,0,82),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,35,34),(18,62,147),(8,76,9),(16,157,136),(20,154,15),(15,73,15),(5,111,116),(6,119,122),(9,136,118),(10,114,93),(19,75,136),(21,77,141),(12,175,114),(11,151,87),(17,86,76),(22,96,61),(24,185,126),(23,0,83),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,59,8),(18,38,121),(8,44,173),(16,170,147),(20,11,74),(13,43,18),(5,32,44),(6,9,24),(9,64,47),(10,2,180),(19,166,25),(21,85,143),(12,168,107),(11,105,40),(17,114,104),(22,170,142),(24,15,161),(23,0,84),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,84,38),(18,26,111),(8,3,143),(16,108,85),(20,67,118),(15,17,75),(5,154,15),(6,5,28),(9,28,14),(10,11,190),(19,132,181),(21,55,123),(12,54,185),(11,57,183),(17,125,116),(22,71,39),(24,46,175),(23,0,85),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,52,1),(18,93,51),(8,171,144),(16,188,171),(20,139,7),(13,11,40),(5,119,41),(6,3,83),(9,156,142),(10,43,30),(19,182,51),(21,27,98),(12,50,12),(11,76,37),(17,32,24),(22,48,33),(24,113,34),(23,0,86),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,10,82),(18,117,86),(8,49,16),(16,141,129),(20,168,28),(15,98,51),(5,55,137),(6,103,30),(9,68,57),(10,145,135),(19,121,175),(21,128,175),(12,110,79),(11,195,166),(17,96,89),(22,13,194),(24,91,3),(23,0,87),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,67,76),(18,90,52),(8,17,181),(16,103,93),(20,120,188),(15,66,21),(5,90,25),(6,135,62),(9,5,189),(10,100,89),(19,138,191),(21,57,131),(12,74,48),(11,45,13),(17,8,5),(22,162,147),(24,48,178),(23,0,88),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,20,11),(18,4,2),(8,92,88),(16,84,83),(20,65,127),(14,4,30),(4,13,11),(3,11,8),(9,88,86),(10,101,99),(19,185,59),(21,37,111),(12,6,195),(11,4,194),(17,149,148),(22,78,76),(24,23,166),(23,0,89),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,35,34),(18,153,147),(8,185,183),(16,180,179),(20,4,70),(13,32,17),(5,54,52),(6,131,127),(9,126,124),(10,130,128),(19,187,64),(21,29,105),(12,71,68),(11,70,68),(17,112,111),(22,141,139),(24,116,39),(23,0,90),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,24,82),(18,161,162),(8,79,80),(16,158,159),(20,135,6),(13,38,19),(5,66,69),(6,105,108),(9,8,10),(10,184,185),(19,177,46),(21,92,149),(12,11,13),(11,89,92),(17,78,79),(22,167,168),(24,24,167),(23,0,91),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,4,5),(18,13,16),(8,48,50),(16,42,43),(20,130,1),(14,12,36),(4,31,32),(3,10,14),(9,41,42),(10,8,10),(19,161,30),(21,146,10),(12,93,96),(11,54,56),(17,81,82),(22,130,131),(24,83,1),(23,0,92),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,79,34),(18,21,27),(8,179,182),(16,116,117),(20,131,2),(15,5,76),(5,9,13),(6,111,120),(9,153,154),(10,117,119),(19,5,73),(21,194,67),(12,147,153),(11,129,133),(17,28,29),(22,145,146),(24,73,201),(23,0,93),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,50,11),(18,145,150),(8,32,36),(16,97,101),(20,186,52),(15,9,80),(5,29,36),(6,102,112),(9,165,167),(10,193,195),(19,141,6),(21,59,137),(12,97,100),(11,35,38),(17,93,94),(22,64,67),(24,52,182),(23,0,94),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,17,71),(18,44,77),(8,12,37),(16,172,187),(20,62,129),(13,4,42),(5,150,61),(6,94,14),(9,95,103),(10,26,40),(19,0,71),(21,30,110),(12,91,125),(11,59,88),(17,0,1),(22,44,59),(24,117,42),(23,0,95),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,84,38),(18,78,111),(8,64,101),(16,35,51),(20,190,66),(14,31,20),(4,15,36),(3,6,22),(9,13,24),(10,98,110),(19,167,41),(21,147,13),(12,118,150),(11,42,80),(17,166,173),(22,34,50),(24,87,7),(23,0,96),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,89,86),(18,120,32),(8,116,166),(16,70,96),(20,185,57),(14,1,33),(4,24,18),(3,37,30),(9,26,50),(10,84,105),(19,4,80),(21,41,122),(12,53,111),(11,181,52),(17,110,118),(22,75,110),(24,30,172),(23,0,97),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,69,82),(18,123,37),(8,135,186),(16,138,156),(20,8,77),(15,43,25),(5,19,5),(6,149,129),(9,21,37),(10,85,106),(19,94,159),(21,89,153),(12,70,128),(11,118,165),(17,15,26),(22,81,118),(24,190,137),(23,0,98),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,61,91),(18,130,46),(8,99,154),(16,125,144),(20,147,24),(15,24,14),(5,26,11),(6,10,152),(9,173,195),(10,27,47),(19,137,8),(21,134,188),(12,174,37),(11,171,39),(17,142,154),(22,108,133),(24,98,12),(23,0,99),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_2 : List ℕ := [1838865, 1846929, 1847055, 1847769, 1848315, 1848345, 1856505, 1857219, 1988679, 1989675, 1999223, 1999545, 2007705, 2008673, 2016525, 2017155, 2018415, 2018445, 2025975, 2026605, 2027475, 2027865, 2027895, 2035425, 2036769, 2036925, 2037023, 2037315, 2044875, 2045379]
private def rows_ok_2 : PLift (checkRows orbitTable list_2 [
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,45,8),(18,140,56),(8,20,91),(16,111,121),(20,53,126),(15,100,84),(5,39,35),(6,48,47),(9,90,111),(10,104,125),(19,17,89),(21,2,80),(12,187,61),(11,115,169),(17,193,4),(22,140,172),(24,77,207),(23,0,100),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,87,43),(18,164,103),(8,40,133),(16,163,5),(20,183,61),(13,0,45),(5,23,82),(6,38,89),(9,34,67),(10,15,44),(19,13,88),(21,35,119),(12,139,28),(11,36,130),(17,165,180),(22,38,80),(24,120,56),(23,0,101),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,42,25),(18,22,138),(8,111,4),(16,122,148),(20,13,87),(15,79,74),(5,125,20),(6,137,41),(9,146,174),(10,116,147),(19,139,18),(21,135,0),(12,192,90),(11,163,69),(17,23,42),(22,4,51),(24,100,17),(23,0,102),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,75,91),(18,167,108),(8,118,15),(16,143,175),(20,115,194),(13,6,2),(5,33,99),(6,11,75),(9,110,140),(10,61,95),(19,193,78),(21,95,162),(12,85,173),(11,67,155),(17,123,143),(22,65,116),(24,35,176),(23,0,103),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,27,43),(18,33,159),(8,33,132),(16,109,124),(20,113,191),(15,36,30),(5,134,46),(6,19,84),(9,62,94),(10,0,31),(19,22,99),(21,4,87),(12,14,113),(11,106,185),(17,74,92),(22,43,90),(24,78,5),(23,0,104),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,2,19),(18,158,104),(8,84,169),(16,76,110),(20,173,47),(15,39,32),(5,157,72),(6,8,77),(9,80,109),(10,73,103),(19,148,26),(21,65,144),(12,160,63),(11,6,111),(17,138,159),(22,153,11),(24,59,188),(23,0,105),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,26,62),(18,85,70),(8,127,51),(16,119,152),(20,78,153),(15,18,20),(5,57,34),(6,106,78),(9,114,157),(10,16,52),(19,143,23),(21,138,5),(12,21,144),(11,159,90),(17,106,124),(22,102,158),(24,102,26),(23,0,106),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,57,25),(18,55,48),(8,136,62),(16,139,183),(20,179,60),(13,25,27),(5,131,109),(6,139,121),(9,83,122),(10,154,1),(19,3,85),(21,97,168),(12,104,29),(11,53,168),(17,7,30),(22,159,29),(24,37,179),(23,0,107),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,31,91),(18,35,67),(8,77,30),(16,106,87),(20,108,38),(13,37,47),(5,28,89),(6,43,95),(9,177,162),(10,3,187),(19,91,20),(21,62,185),(12,76,32),(11,112,71),(17,192,84),(22,111,182),(24,142,112),(23,0,116),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,51,93),(18,25,64),(8,75,35),(16,9,185),(20,122,54),(15,67,89),(5,156,71),(6,104,18),(9,186,169),(10,38,22),(19,140,68),(21,63,186),(12,27,186),(11,162,134),(17,88,187),(22,14,92),(24,6,181),(23,0,117),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,80,93),(18,125,42),(8,145,140),(16,133,130),(20,98,31),(14,35,6),(4,9,3),(3,21,17),(9,65,63),(10,165,164),(19,67,195),(21,172,117),(12,124,117),(11,93,85),(17,45,145),(22,193,87),(24,123,81),(23,0,118),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,28,5),(18,92,168),(8,129,123),(16,182,181),(20,148,84),(15,68,102),(5,96,85),(6,140,124),(9,194,191),(10,150,148),(19,35,164),(21,96,20),(12,126,120),(11,77,72),(17,57,157),(22,123,23),(24,84,50),(23,0,119),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,55,43),(18,10,124),(8,170,0),(16,41,52),(20,58,192),(15,34,82),(5,0,51),(6,72,126),(9,29,38),(10,92,102),(19,24,153),(21,150,93),(12,177,3),(11,19,46),(17,21,122),(22,68,171),(24,127,97),(23,0,120),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,63,29),(18,15,134),(8,157,176),(16,127,135),(20,159,95),(14,13,27),(4,33,8),(3,12,25),(9,32,45),(10,55,70),(19,74,9),(21,174,124),(12,143,170),(11,84,109),(17,121,31),(22,91,6),(24,124,89),(23,0,121),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,47,71),(18,72,54),(8,28,90),(16,54,67),(20,171,110),(15,108,48),(5,88,49),(6,27,148),(9,44,60),(10,48,62),(19,184,135),(21,125,54),(12,98,146),(11,152,186),(17,184,87),(22,137,72),(24,16,193),(23,0,122),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,39,82),(18,76,61),(8,184,45),(16,34,56),(20,117,59),(15,87,29),(5,91,60),(6,46,13),(9,6,20),(10,186,5),(19,27,165),(21,152,100),(12,4,60),(11,11,74),(17,103,12),(22,161,89),(24,129,101),(23,0,123),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,22,1),(18,88,73),(8,114,165),(16,11,25),(20,21,160),(15,50,106),(5,103,83),(6,79,58),(9,117,134),(10,65,82),(19,119,50),(21,33,171),(12,19,81),(11,150,192),(17,161,62),(22,7,128),(24,118,79),(23,0,124),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,94,76),(18,39,24),(8,158,18),(16,169,3),(20,79,17),(15,55,2),(5,132,105),(6,71,53),(9,133,152),(10,136,158),(19,45,180),(21,101,32),(12,167,25),(11,60,116),(17,18,127),(22,120,49),(24,92,61),(23,0,125),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,30,8),(18,128,154),(8,46,130),(16,45,75),(20,29,175),(15,44,0),(5,24,59),(6,150,33),(9,15,40),(10,138,166),(19,190,142),(21,127,60),(12,119,194),(11,143,15),(17,59,181),(22,42,179),(24,22,197),(23,0,126),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,21,16),(18,132,163),(8,10,95),(16,29,61),(20,182,121),(15,26,88),(5,30,74),(6,15,54),(9,166,2),(10,78,107),(19,34,174),(21,154,106),(12,26,112),(11,0,98),(17,189,99),(22,62,8),(24,131,104),(23,0,127),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,84,38),(18,94,111),(8,134,25),(16,173,14),(20,174,112),(15,40,109),(5,63,110),(6,138,31),(9,66,93),(10,6,37),(19,152,108),(21,68,11),(12,121,7),(11,139,18),(17,16,131),(22,5,143),(24,11,191),(23,0,128),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,7,34),(18,144,1),(8,131,21),(16,7,30),(20,82,25),(15,101,53),(5,43,94),(6,50,100),(9,89,115),(10,159,188),(19,122,63),(21,36,176),(12,46,135),(11,141,24),(17,41,155),(22,104,46),(24,119,86),(23,0,129),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,78,11),(18,96,115),(8,167,65),(16,167,8),(20,140,81),(15,105,60),(5,70,120),(6,45,88),(9,101,132),(10,32,58),(19,54,189),(21,102,39),(12,183,83),(11,47,137),(17,100,14),(22,20,156),(24,95,64),(23,0,130),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,14,43),(18,19,84),(8,63,168),(16,37,82),(20,90,40),(15,94,58),(5,123,73),(6,123,70),(9,180,23),(10,33,71),(19,2,146),(21,130,66),(12,140,56),(11,132,43),(17,147,60),(22,135,99),(24,25,200),(23,0,131),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,36,16),(18,170,63),(8,31,150),(16,55,100),(20,146,93),(13,7,39),(5,40,7),(6,16,134),(9,104,143),(10,115,152),(19,106,44),(21,136,70),(12,136,52),(11,91,191),(17,177,91),(22,24,177),(24,71,45),(23,0,132),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,67,76),(18,156,52),(8,151,71),(16,168,19),(20,34,178),(15,91,56),(5,1,127),(6,107,64),(9,33,74),(10,97,133),(19,156,118),(21,72,15),(12,142,64),(11,126,44),(17,98,19),(22,103,60),(24,13,195),(23,0,133),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,12,38),(18,28,95),(8,7,124),(16,118,150),(20,144,88),(14,24,15),(4,27,16),(3,27,20),(9,141,182),(10,134,178),(19,87,29),(21,179,140),(12,10,133),(11,55,164),(17,179,95),(22,181,136),(24,128,103),(23,0,134),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,92,71),(18,36,100),(8,146,66),(16,2,36),(20,145,89),(15,37,6),(5,138,102),(6,23,146),(9,56,96),(10,51,88),(19,128,70),(21,38,180),(12,67,178),(11,131,50),(17,117,43),(22,3,154),(24,121,94),(23,0,135),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,0,82),(18,83,7),(8,83,26),(16,32,91),(20,149,105),(15,31,11),(5,56,81),(6,85,118),(9,149,4),(10,121,174),(19,10,149),(21,132,69),(12,161,108),(11,124,73),(17,25,152),(22,36,12),(24,29,203),(23,0,136),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,30,8),(18,53,154),(8,163,113),(16,65,112),(20,76,22),(13,21,9),(5,129,155),(6,6,42),(9,1,53),(10,155,7),(19,123,69),(21,73,18),(12,9,155),(11,62,189),(17,85,10),(22,93,69),(24,150,130),(23,0,137),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_3 : List ℕ := [2045505, 2046219, 2046795, 2054325, 2054829, 2054955, 2055825, 2055923]
private def rows_ok_3 : PLift (checkRows orbitTable list_3 [
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,90,91),(18,91,12),(8,39,177),(16,21,72),(20,107,55),(15,19,97),(5,64,93),(6,109,143),(9,107,158),(10,63,111),(19,43,192),(21,156,118),(12,72,17),(11,178,138),(17,153,75),(22,58,31),(24,134,110),(23,0,138),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,18,53),(18,58,165),(8,47,188),(16,47,107),(20,10,157),(13,26,16),(5,135,14),(6,145,22),(9,76,125),(10,12,54),(19,115,56),(21,139,78),(12,154,103),(11,82,22),(17,54,182),(22,121,97),(24,74,51),(23,0,139),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,44,86),(18,50,155),(8,8,155),(16,151,15),(20,64,12),(15,92,70),(5,97,140),(6,142,25),(9,46,92),(10,19,68),(19,66,15),(21,107,49),(12,34,182),(11,26,172),(17,63,190),(22,15,184),(24,99,67),(23,0,140),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,81,16),(18,137,105),(8,97,72),(16,27,95),(20,16,169),(15,85,65),(5,151,92),(6,55,156),(9,120,178),(10,20,75),(19,14,158),(21,133,76),(12,179,158),(11,119,96),(17,108,40),(22,132,124),(24,31,206),(23,0,141),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,14,43),(18,106,84),(8,175,156),(16,60,115),(20,136,86),(13,44,35),(5,62,10),(6,136,80),(9,163,27),(10,50,108),(19,130,81),(21,74,25),(12,31,8),(11,48,20),(17,174,97),(22,188,174),(24,152,133),(23,0,142),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,73,25),(18,146,109),(8,55,29),(16,17,79),(20,165,116),(15,69,45),(5,3,101),(6,74,26),(9,81,135),(10,156,18),(19,52,7),(21,157,126),(12,94,73),(11,173,156),(17,36,168),(22,150,138),(24,135,114),(23,0,143),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,32,48),(18,102,79),(8,174,160),(16,155,26),(20,152,111),(15,83,64),(5,31,144),(6,44,153),(9,170,31),(10,81,141),(19,169,133),(21,75,26),(12,181,165),(11,113,97),(17,61,195),(22,101,86),(24,18,202),(23,0,144),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,78,11),(18,149,115),(8,38,23),(16,113,165),(20,72,20),(14,22,17),(4,34,22),(3,13,1),(9,84,139),(10,120,182),(19,101,47),(21,181,145),(12,59,38),(11,32,12),(17,136,67),(22,175,166),(24,132,108),(23,0,145),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rows_ok_0.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_1.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_2.down) (checkRows_sound orbitTable_ok rows_ok_3.down)))

end A249609CertH2

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  A249609CertH2.all_rows
