import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/-!
# Shared-orbit binary long-division parity certificate for `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1`

Verifies all 150 column-22 residue rows in `H1` via folded `2^22`-bit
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
private def orb3 : Orbit := (359286283125, 136929481768, [
  (112439,97606222484,1), (232139,13340714234,0), (395939,295135910609,1), (515639,210870402359,1), (799139,49113807359,1), (1025939,135280301234,1),
  (1265339,326035567859,1), (1309439,332809989359,1), (1404900,346141590643,0), (1417500,315794947393,0), (1631700,159188295268,0), (1688400,22628400643,1),
  (1915200,194961388393,1), (2268000,63827943643,1), (2551500,99601036768,0), (4183200,121859850268,1), (5215439,60277777484,1), (5317200,264952222768,0),
  (5498939,257807465609,0), (5618639,173541957359,1), (6349439,131823963734,0), (6412439,295481544359,0), (6632939,329353651859,1), (6728400,99704726893,1),
  (7785839,198496714109,1), (7862400,242797099393,0), (8069339,36740119109,0), (8352839,234269807234,1), (8996400,26603188768,1), (9909900,341475535018,1),
  (10413900,205468654393,1), (11043900,125281624393,1), (11452439,94495518734,1), (11547900,348561026893,0), (11572139,10230010484,0), (12404700,81420701518,1),
  (12649439,329699285609,0), (12888839,161168269109,1), (13041000,345346633018,0), (13273139,117549289859,0), (13538700,224513074018,1), (13822200,260286167143,1),
  (14022839,232714455359,0), (14175000,129152722393,0), (14306339,70957860359,1), (14589839,268487548484,0), (14729400,231045551893,0), (14956200,44092256518,1),
  (16090200,187184629018,1), (16726500,91824277393,1), (17224200,330277001518,0), (17689439,128713259984,0), (17809139,44447751734,0), (18256439,164486353109,0),
  (18376139,80220844859,0), (18641700,149856184018,0), (18842339,357142605359,1), (19125839,195386010359,0), (19169939,202160431859,1), (19769400,308121878143,1),
  (20543339,105175601609,1), (20903400,91927967518,1), (22320900,270793433143,1), (23075939,288914503109,0), (23454900,54599522518,1), (23814000,267579039268,1),
  (23926439,162931001234,1), (23989439,326588581859,0), (24209939,1174406234,0), (24613139,114438586109,0), (25123439,38848484984,1), (25218900,117504865018,0),
  (26082000,194477501143,1), (26365500,230250594268,1), (26636400,296370330643,0), (26863200,109417035268,0), (27499500,14056683643,1), (27770400,80176420018,1),
  (29312939,323132244359,1), (30749339,30518711609,0), (31676400,14160373768,1), (31682700,358273335268,1), (31883339,102064897859,1), (32166839,299594585984,1),
  (33944400,300345118768,0), (35549939,357349985609,1), (35833439,195593390609,0), (35991900,39737271268,1), (36179939,197494376234,1), (36803639,344630663609,0),
  (36986339,64736452859,0), (37087139,182874068609,1), (37125900,182829643768,0), (37138500,152483000518,0), (37409400,218602736893,0), (37629900,46822763143,0),
  (37989000,259802279893,1), (38272500,295575373018,0), (38403839,333812327234,0), (39904200,317834186518,1), (40811400,288593571268,1), (41566439,357695619359,0),
  (41786939,32281443734,1), (41906639,307302218609,0), (42190139,145545623609,1), (42455700,280505741518,1), (42808500,149372296768,0), (42939839,260710789109,0),
  (43092000,185145389893,0), (43223339,98954194109,1), (43306200,28538737768,1), (43506839,296483882234,1), (44357339,170500380359,0), (44717400,222577525018,1),
  (46134900,42156707518,1), (46889939,354239281859,1), (47268900,185249080018,1), (47519939,194383672484,1), (47803439,32627077484,1), (48143639,341519959859,1),
  (48402900,328341452518,0), (48937439,104173263734,0), (49032900,248154422518,0), (49896000,325127058643,1), (50179500,1613868643,0), (50670900,255239914393,1),
  (52718400,353918350018,1), (52843439,190927334984,0), (53246639,304191514859,1), (53530139,142434919859,1), (53581500,71604703018,0), (54079200,310057427143,0),
  (54323939,264374506859,0), (54362700,345830520268,0), (54664139,213981106109,1), (54715500,214697075518,0), (54947639,52224511109,1), (55213200,93863516518,1),
  (56630700,272728982143,0), (57764700,56535071518,0), (59483639,338409256109,1), (59767139,176652661109,1), (60277439,101062559984,0), (60901139,248198847359,1),
  (62217839,39850822859,1), (63995400,140143875643,1), (64354500,353123392393,0), (65488500,136929481768,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 335759719103, [
  (252961,216129439681,0), (378961,250692814681,1), (737100,293143077728,0), (1134000,132008623478,1), (1159200,87560123228,1), (1442700,126443920103,0),
  (2136661,157993842931,0), (2161861,308621031181,1), (2576700,281979107603,0), (2646961,154260998431,1), (2728861,104869935556,0), (3572100,322694763353,1),
  (4404661,61562026681,0), (4788961,23265807181,0), (4996861,8438119306,1), (5273100,196711261478,0), (5827500,296703105353,1), (5978700,30012103853,1),
  (7087500,229995791603,1), (8090161,353968179181,1), (8530200,20679992603,1), (10017961,20500737181,1), (10206000,298431274103,1), (10231200,253982773853,0),
  (10363500,200271289103,1), (11226600,294698429603,0), (11648700,89115475103,1), (11781000,35403990353,1), (12159961,248791829056,1), (13041000,327982959728,1),
  (13136461,157371702181,1), (13218361,107980639306,1), (14742000,201999457853,1), (15486361,11548823056,0), (15762600,198266613353,1), (15845461,181911698431,0),
  (17577000,231551143478,1), (17729161,123776101681,1), (18113461,85479882181,0), (18321361,70652194306,1), (19278000,105567641603,0), (19435500,7407656603,1),
  (20022361,177971473681,1), (20298600,101834797103,1), (20381461,348334349056,0), (20507461,23611440931,0), (20589361,333506661181,1), (20720700,255538125728,0),
  (20853000,201826640978,0), (22138200,90670826978,1), (22270500,36959342228,0), (22850100,92502685853,0), (23115661,164215250431,0), (23216461,48151437181,1),
  (23682661,319750437931,1), (23814000,9135825353,1), (23839200,323973608228,0), (23971500,270262123478,0), (24274861,266626530556,0), (25484461,311005904056,1),
  (25968600,160938168353,1), (25975861,14659526806,0), (26334961,185022402181,0), (26542861,170194714306,1), (26649000,38687510978,1), (26806500,299813809103,0),
  (28218661,126886805431,0), (28803600,190489853978,0), (29169961,244125773431,1), (29792700,62674493228,0), (29925000,8963008478,0), (30486661,30454989181,1),
  (30504600,64506352103,1), (30996961,26722144681,0), (31210200,257093477603,1), (31437961,147693957181,0), (32344200,53342381978,1), (33705961,51262140931,0),
  (33831961,85825515931,1), (34172161,322861141681,1), (35614861,143753732431,0), (35878500,106950176603,0), (36099961,348679982806,1), (36181861,299288919931,0),
  (36458100,162493520228,1), (36880200,316196848853,1), (38241961,217684791556,1), (38297700,151329550103,0), (39275161,285532696681,0), (39576600,230929002728,1),
  (40976161,33565692931,0), (41568361,339728068681,0), (41927461,150804660931,0), (42411600,260480688353,0), (42808500,99346234103,1), (42833700,54897733853,1),
  (42966000,1186249103,1), (43836361,243296252431,0), (44112600,134497186478,1), (44195461,54372844681,1), (44251200,249316718228,0), (44661661,325971845431,1),
  (45927000,167781716603,1), (46929661,229540029181,1), (46947600,164048872103,0), (47030461,113476215931,1), (47369700,317752200728,0), (47496661,25788933556,0),
  (47502000,264040715978,0), (48857461,255358870306,0), (48939361,205967807431,0), (49298461,17044399681,0), (49424461,51607774681,0), (49764661,288643400431,0),
  (49789861,79984305556,0), (50066100,232484354603,1), (50356861,235519493056,1), (51483600,67617055853,1), (51880500,265768884728,0), (52032661,192211584181,0),
  (52038000,167608899728,0), (52542961,188478739681,1), (52617600,223152243353,1), (53323200,56453085728,1), (53455500,2741600978,0), (54300661,95779767931,0),
  (54810961,92046923431,1), (54999000,334204367228,1), (55024200,289755866978,0), (55156500,236044382228,0), (55377961,247582110931,0), (57135661,154883139181,0),
  (57160861,305510327431,0), (57991500,265596067853,0), (58571100,321139411478,1), (59428861,209078511181,1), (59692500,139612565978,0), (60977700,28456751978,1),
  (61110000,334031550353,1), (61689600,30288610853,1), (62181961,317572945306,1), (62522161,195322287931,0), (63089161,350857475431,0), (63107100,224707595228,1),
  (63114361,142198380556,0), (64790161,98890471681,1), (64890961,342112941556,0), (65488500,335759719103,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 7502129828, [
  (1377900,254659886828,1), (1417500,201921114203,1), (1562400,245747473703,0), (1661281,5929147456,1), (1679040,70810382528,0), (2484061,49589602756,0),
  (2715300,188303144453,0), (2979900,80880174953,0), (3071581,163533199831,1), (3096540,265229366903,0), (3247981,259826762581,1), (3638581,319068387331,1),
  (3814981,56075666956,0), (3929281,268783614331,0), (4496281,65032518706,1), (5207281,174524353081,0), (5953500,105489297953,1), (6098400,149315657453,0),
  (6197281,172351798081,0), (7020061,216012253381,1), (7515900,343734641828,1), (7632540,168797550653,0), (7654500,338792079203,1), (8174581,126204754831,1),
  (8668800,286290312578,1), (8933400,178867343078,0), (9032281,231455169331,0), (9032400,226663553078,0), (9072000,173924780453,0), (9288061,119580437131,0),
  (9333540,42814048778,0), (12123061,178683808381,0), (13428781,274066873081,1), (13469400,82435526828,0), (13608000,77492964203,0), (14128081,322179091081,1),
  (14985781,68143222456,1), (15808561,111803677756,0), (16396081,225747274831,0), (16572481,322040837581,0), (16704540,335220201278,0), (17509561,219122957131,1),
  (18076561,15371861506,1), (18104400,33799920578,1), (18840481,225609021331,0), (19521900,228218904953,1), (20655900,24467809328,0), (20695500,331015319828,0),
  (21240540,238788385028,1), (21499081,188418829831,1), (22356781,293669244331,1), (22525981,158728890706,1), (23410800,152530051328,0), (23675400,45107081828,0),
  (23918281,277177576831,0), (24057781,41702240581,1), (24057900,131787088703,0), (24624781,197237428081,0), (24880561,85362695881,1), (25776540,142356568778,1),
  (26609400,122454977453,0), (27628981,121400445706,0), (28310281,130357297456,0), (28328040,133024457528,1), (29628900,143094249953,1), (29727900,190890459953,1),
  (29767500,138151687328,0), (30011281,237676576831,0), (30011400,229774256828,1), (30578281,33925481206,1), (30834061,281337032131,1), (31046400,337513234328,0),
  (31289281,143417315581,1), (31446540,201459940028,0), (32139781,17433813706,1), (32164981,287823096331,1), (32482800,318952701953,0), (32864040,36592641278,0),
  (33102061,184905215881,1), (34256581,95097717331,0), (34974781,76537184956,1), (35317800,348504387578,0), (37242781,339391651831,0), (37382281,103916315581,1),
  (37400040,299447108153,0), (38205061,147576770881,0), (38436300,57653586953,1), (38700900,309516900578,1), (38792581,261520367956,1), (38799900,357313110578,1),
  (39510781,242959835581,1), (39570300,213188774453,0), (40217400,192445811828,1), (40386481,28079333206,1), (40518540,8596307528,0), (41067781,37036184956,0),
  (41634900,27578513078,1), (41674500,334126023578,0), (41778781,146528019331,1), (42478081,194640237331,1), (43335900,260881294328,0), (43375500,208142521703,1),
  (44158561,343551107131,0), (44613781,205631390581,1), (45054540,271450774403,1), (45313081,253743608581,1), (45489481,350037171331,1), (46170781,358994023081,0),
  (46170900,290432979953,1), (46339981,224053669456,1), (47581081,157311792331,0), (47772900,116653268078,1), (47871781,107027019331,0), (48607981,127621853206,1),
  (48694561,150687474631,1), (49190400,311072252453,1), (49329000,306129689828,0), (49849081,60879976081,1), (50567281,42319443706,1), (50706781,166130390581,1),
  (50706900,194001163703,0), (51442981,186725224456,1), (51477300,49876827578,0), (52124281,195682076206,0), (52425540,204570643778,0), (52835281,305173910581,0),
  (53710981,90293408206,1), (53797561,113359029631,0), (53825400,262436646203,1), (54595800,118312310078,0), (54999000,5946777953,0), (56013300,312731294453,0),
  (56376900,253104534953,0), (56916061,250229994631,1), (57483061,46478899006,0), (58788781,141861963706,0), (58928281,265672910581,0), (59131800,21880493828,1),
  (59184061,153798178381,0), (59778900,1137531203,1), (60549300,216299478203,0), (61056781,45430147456,1), (61497540,11707011278,1), (62330400,351091703078,0),
  (62514900,342179289953,1), (62631540,167242198778,0), (63173581,123094051081,1), (63667800,284734960703,1), (63932400,177311991203,1), (64049040,2374900028,1),
  (64071000,172369428578,1), (65488500,7502129828,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 36956071693, [
  (9119,223937662334,1), (142319,166187200334,1), (425819,4430605334,1), (709319,201960293459,1), (1288019,300633791459,1), (1571519,138877196459,1),
  (2349900,6125541193,0), (2551500,358913909818,0), (3483900,149217913693,1), (3541799,96431396909,1), (3779820,114016597543,1), (3827700,22651772068,0),
  (4675799,167977583159,1), (4678200,129971051443,1), (4819500,285812371693,0), (4913820,257108970043,1), (4961700,165744144568,0), (5033700,9443625193,0),
  (6035400,111889468693,0), (6167700,152535997693,0), (6391019,263305346459,1), (7241519,137321844584,1), (7342319,15935271584,1), (7465320,219780525043,1),
  (7808519,173094937709,1), (8363700,235734978943,1), (9211799,94876045034,1), (9778799,130649138159,1), (10912799,202195324409,1), (10987200,42106014568,1),
  (11065619,23297270459,1), (11482319,163076496584,1), (11907000,102280850443,0), (12344519,99993399584,1), (12483119,292373144834,0), (13041000,245373222943,1),
  (13183319,270395775959,1), (14458500,64952405443,1), (15592500,208044777943,0), (15732299,326623474409,0), (15734700,87976550818,1), (16524900,357635064943,1),
  (16820820,322433748793,1), (17104320,358206841918,0), (17586119,255044699834,1), (17942400,177214247443,1), (17954820,106239838168,1), (19076400,320306619943,1),
  (19136700,157967385193,0), (19532819,246127349084,0), (19816319,84370754084,0), (20210400,104112709318,0), (20342700,144759238318,1), (22252799,199084620659,1),
  (23539619,91732752959,0), (24028200,250523165818,0), (24919319,47042309084,1), (26053319,118588495334,0), (27355799,161756175659,1), (28489799,233302361909,1),
  (28926119,251933996084,1), (29011320,64245337543,1), (29342819,32426939084,1), (29565900,206765933068,1), (29767500,200268018568,0), (29849400,242539026193,0),
  (29861820,171564616918,1), (29909700,80199791443,0), (30060119,323480182334,1), (30145320,207337710043,0), (30205019,328630125209,1), (30476819,103973125334,0),
  (30872819,243016645334,1), (30901500,343360391068,1), (31043819,139746218459,0), (31339019,40890028334,1), (32117400,169437488068,1), (33309299,357730511909,0),
  (33547320,277328544418,0), (33595200,185963718943,1), (33667200,29663199568,0), (34445700,293282998318,1), (34729200,329056091443,1), (34801200,172755572068,1),
  (34879619,88622049209,0), (35163119,286151737334,1), (35296319,228401275334,0), (35863319,264174368459,0), (36442019,3561583334,0), (36725519,201091271459,1),
  (36997319,335720554709,0), (37109819,277234386584,0), (37393319,115477791584,0), (39546299,32661970034,0), (40113299,68435063159,1), (41674500,265592797318,0),
  (42950700,288616942693,0), (42962519,235309012709,1), (43186320,56468578168,1), (43913819,347225220959,1), (44226000,228264352318,0), (45158400,18568356193,0),
  (45454320,342653323168,1), (45502200,251288497693,0), (46066799,264409399409,1), (46350299,102652804409,1), (46352700,358607777068,0), (47426400,304753101193,1),
  (47637119,354587219834,0), (47770200,178186959568,1), (47842200,21886440193,1), (48005820,305324878168,1), (48053819,135080162834,0), (48204119,31074029834,0),
  (48916019,71997065834,0), (50886299,29551266284,0), (52587299,136870545659,0), (52740119,317258774834,0), (53156819,97751717834,0), (53440319,295281405959,0),
  (54019019,34668620834,0), (54574319,7541309084,1), (54857819,205070997209,0), (54970319,146584829084,1), (55093320,121793356918,1), (55253819,344114517209,1),
  (55849500,257816037943,0), (55991700,137747810818,1), (56104319,218131015334,0), (56133000,293589131068,0), (57125700,280840183318,0), (57197700,124539663943,1),
  (57361320,48691818793,1), (57409200,316613276443,0), (58259700,64646272693,0), (58495320,191784191293,1), (58615200,303405129568,1), (59110319,293726054084,1),
  (59260619,189719921084,1), (59393819,131969459084,1), (59616900,46564689943,0), (59677200,243511738318,1), (59677319,329499147209,0), (59749200,87211218943,1),
  (59912820,11363373793,0), (60883200,230303591443,1), (60923819,342559165334,1), (61207319,180802570334,0), (62017200,14109680818,1), (63434700,192975146443,1),
  (63927299,133759841909,0), (65488500,36956071693,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 150327582749, [
  (22799,637543521787,0), (38880,588341333924,0), (61560,932074098299,0), (90720,466561725974,0), (90839,623794211212,0), (106920,560842712774,1),
  (113400,810294490349,0), (129600,904575477149,1), (136080,95330340449,0), (152280,189611327249,1), (174960,533344091624,1), (181559,252562825687,0),
  (204120,67831719299,1), (220320,162112706099,0), (226800,411564483674,0), (249480,755297248049,0), (249599,238813515112,1), (265680,849578234849,0),
  (288360,134614084949,0), (311040,478346849324,0), (333720,822079613699,0), (340319,926279043862,0), (356400,107115463799,0), (362880,356567241374,1),
  (379080,450848228174,0), (385560,700300005749,0), (408240,1044032770124,0), (408359,912529733287,1), (424440,79616842649,0), (447120,423349607024,0),
  (469800,767082371399,0), (498960,301569999074,1), (499079,541298347762,0), (515160,395850985874,1), (537840,739583750249,1), (560520,24619600349,0),
  (567119,527549037187,0), (583200,368352364724,1), (605880,712085129099,1), (628560,1055817893474,0), (657720,590305521149,1), (657839,156317651662,1),
  (673920,684586507949,0), (696600,1028319272324,1), (725760,562806899999,1), (725879,142568341087,1), (741960,657087886799,0), (764640,1000820651174,1),
  (787320,285856501274,1), (810000,629589265649,0), (816599,830033869837,0), (832680,973322030024,1), (878040,602090644499,0), (884639,816284559262,0),
  (900720,945823408874,1), (907200,136578272174,0), (929880,480311036549,0), (952560,824043800924,1), (968760,918324787724,0), (975240,109079651024,0),
  (975359,445053173737,0), (991440,203360637824,1), (997920,452812415399,1), (1014120,547093402199,0), (1020600,796545179774,0), (1036800,890826166574,1),
  (1043280,81581029874,1), (1043399,431303863162,0), (1059480,175862016674,0), (1082160,519594781049,0), (1104840,863327545424,1), (1111320,54082408724,0),
  (1127520,148363395524,0), (1134119,60072477637,0), (1150200,492096159899,0), (1156680,741547937474,0), (1172880,835828924274,0), (1179360,26583787574,0),
  (1195560,120864774374,0), (1202040,370316551949,1), (1202159,46323167062,0), (1218240,464597538749,1), (1224720,714049316324,0), (1240920,808330303124,1),
  (1247400,1057782080699,1), (1263600,93366153224,0), (1270080,342817930799,0), (1286280,437098917599,1), (1292879,733788695812,1), (1308960,780831681974,1),
  (1331640,65867532074,1), (1338120,315319309649,0), (1354320,409600296449,0), (1360919,720039385237,0), (1377000,753333060824,1), (1399680,38368910924,0),
  (1422360,382101675299,0), (1445040,725834439674,1), (1451520,975286217249,1), (1451639,348807999712,1), (1467720,10870289774,0), (1474200,260322067349,0),
  (1490400,354603054149,0), (1513080,698335818524,1), (1519560,947787596099,1), (1519679,335058689137,1), (1535760,1042068582899,1), (1564920,576556210574,0),
  (1581120,670837197374,0), (1603800,1014569961749,1), (1610280,205324825049,0), (1610399,1022524217887,0), (1626480,299605811849,0), (1649160,643338576224,0),
  (1671840,987071340599,0), (1678439,1008774907312,0), (1694520,272107190699,0), (1717200,615839955074,1), (1746360,150327582749,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 143216147687, [
  (265561,910785395899,0), (500580,123405408662,0), (1020600,165613214687,0), (1116061,948113840899,1), (1350961,291177647524,0), (2930461,668461573774,0),
  (3052080,179398076162,1), (3667561,1060099175899,0), (3708180,655735697537,0), (5103000,255201482687,0), (5263261,462888494524,0), (6123600,277598549687,0),
  (7920061,168882551524,0), (8675100,333591217187,0), (9321480,778919566037,0), (11435461,1041746023774,1), (12893580,857309300537,0), (13778100,445576552187,0),
  (14380740,212433749987,1), (16425061,542167001524,0), (16659961,963089657524,1), (18020761,1022815169524,0), (18361080,515354081162,1), (18881100,557561887187,1),
  (18976561,654152336524,0), (19089961,299843179399,0), (19483740,324419084987,1), (20572261,56941655149,1), (20790961,374500069399,1), (21641461,411828514399,0),
  (21942900,624753088187,0), (22963500,647150155187,0), (23099580,3421121162,1), (23229061,840794561524,0), (23342461,486485404399,1), (23984100,669547222187,1),
  (24079561,878123006524,0), (24586740,436404419987,1), (25515000,703142822687,0), (25780561,952779896524,1), (26535600,725539889687,1), (26631061,990108341524,1),
  (26865961,333172148149,1), (27045900,736738423187,0), (28066500,759135490187,1), (28445461,710456074399,0), (29087100,781532557187,0), (31638600,837525224687,0),
  (31734061,136220162149,1), (31774680,193796190662,1), (32148900,848723758187,0), (32241240,604382422487,0), (32284980,204994724162,0), (33305580,227391791162,0),
  (33435061,210877052149,1), (35881261,728853665149,0), (36221580,907302753662,1), (36950461,5881675024,0), (39429180,361774193162,1), (39623461,893098823149,1),
  (39939480,372972726662,0), (41089561,546833057149,0), (41202961,192523900024,0), (41844600,1061495894687,1), (41940061,584161502149,1), (42174961,1005084158149,0),
  (42447240,828353092487,0), (43641061,658818392149,0), (44906400,50828246312,1), (45927000,73225313312,0), (47043061,808132172149,1), (48638761,210921490774,1),
  (48857461,528479905024,1), (49499100,151615047812,0), (49594561,920117507149,0), (49635180,585744863162,0), (49829461,263181313774,1), (50145480,596943396662,0),
  (54082080,221392576787,1), (54602100,263600382812,0), (54697561,66229327774,1), (55112400,274798916312,1), (56398561,140886217774,1), (56511961,864435910024,0),
  (57249061,178214662774,1), (57483961,599137318774,0), (58820580,787318466162,1), (59063461,976421245024,1), (60215400,386784251312,1), (60307740,142442915612,0),
  (60351480,820914066662,0), (61501561,364856887774,1), (62766900,442776918812,0), (63787500,465173985812,0), (63923580,899303801162,1), (63947761,882833500774,0),
  (64166461,122533065649,1), (64808100,487571052812,0), (64903561,514170667774,1), (65016961,159861510649,0), (65410740,254428250612,0), (66499261,994818835774,1),
  (66604561,588827557774,0), (66839580,501355914287,1), (67359600,543563720312,0), (70241461,81205144399,1), (71820961,458489070649,0), (71942580,613341249287,1),
  (72462600,655549055312,0), (72598680,11820021287,1), (72972900,666747588812,0), (74153761,252915991399,1), (74259061,924783562774,1), (76681080,101408289287,1),
  (77045580,725326584287,0), (77565600,767534390312,0), (78168240,534391588112,0), (79362061,70895383399,0), (79475461,794445075649,0), (80212561,108223828399,0),
  (80627400,834725591312,1), (81808261,588871996399,0), (82026961,906430410649,1), (82668600,879519725312,0), (83271240,646376923112,0), (85866480,302981892287,0),
  (86887080,325378959287,0), (87251580,949297254287,0), (87771600,991505060312,0), (88101961,865102489399,0), (88281900,1002703593812,0), (89438580,381371626787,0),
  (89462761,924828001399,0), (89568061,518836723399,1), (89681461,164527566274,1), (90418561,556165168399,1), (90531961,201856011274,0), (91854000,3234478937,0),
  (92119561,630822058399,0), (94784461,388498236274,1), (95521561,780135838399,0), (95562180,515754028787,1), (95756461,123199645024,0), (95936400,92822746937,0),
  (97117261,182925157024,1), (98073061,892121173399,1), (98487900,148815414437,0), (99508500,171212481437,1), (99644580,605342296787,1), (100009080,151401742412,0),
  (100624561,1004106508399,0), (103176061,38232994024,0), (103216680,683732031287,1), (103410961,459155650024,0), (103726980,694930564787,1), (104611500,283197816437,0),
  (104877061,112889884024,1), (105112080,263387077412,0), (105632100,305594883437,0), (105727561,150218329024,1), (108183600,361587550937,0), (108392461,985753356274,1),
  (108693900,372786084437,0), (112766580,431365079912,0), (113286600,473572885937,0), (113796900,484771419437,0), (116440740,296422751237,0), (117634561,672816559024,1),
  (117869580,543350414912,1), (118389600,585558220937,0), (118485061,710145004024,0), (119920500,619153821437,0), (120186061,784801894024,1), (121149961,467821181899,0),
  (121271461,165194145649,1), (122472000,675146488937,0), (123628680,53814521912,0), (124002900,708742089437,0), (125289061,1008772564024,0), (127575000,787131823937,0),
  (127711080,143402789912,1), (128691061,80227494649,0), (128804461,803777186899,0), (130286761,560875662649,0), (130505461,878434076899,0), (131657400,876720091937,0),
  (132943561,266869719649,0), (133178580,879306419912,0), (133698600,921514225937,1), (134028961,725120820649,0), (135730080,935299087412,1), (136250100,977506893437,1),
  (136345561,416183499649,1), (136458961,61874342524,0), (136580461,837106155649,1), (136760400,988705426937,1), (136896480,344976392912,0), (137917080,367373459912,1),
  (137941261,896831667649,1), (138046561,490840389649,0), (140332500,1067095161437,0), (141353100,11633379062,1), (141489180,445763194412,1), (141683461,1061076825649,1),
  (141999480,456961727912,0), (144000061,752139504649,1), (144040680,501755861912,1), (144507240,912342093737,0), (145435500,101221647062,1), (145595761,154928823274,0),
  (145701061,826796394649,1), (145814461,472487237524,0), (146456100,123618714062,1), (146551561,864124839649,0), (146966400,134817247562,1), (148252561,938781729649,0),
  (151654561,10236660274,0), (152205480,680932397912,1), (153590580,249388910537,0), (154110600,291596716562,1), (154620900,302795250062,1), (156020461,920428577524,0),
  (156662100,347589384062,1), (156757561,234207330274,1), (158193000,381184984562,0), (158458561,308864220274,1), (158693580,361374245537,1), (159309061,346192665274,1),
  (159349680,837711866912,0), (159422461,1069742357524,0), (159543961,767115321274,0), (160904761,826840833274,1), (161123461,66540398149,1), (161860561,458178000274,1),
  (162367740,226431916862,0), (163561561,532834890274,0), (164646961,991085991274,1), (164919240,282424584362,1), (164962980,960895735412,0), (165847500,549162987062,1),
  (166113061,644820225274,0), (166226461,290511068149,1), (168559261,84937988899,0), (168777961,402496403149,1), (169515061,794134005274,0), (170022240,394409919362,1),
  (170065980,1072881070412,1), (173502000,717140989562,1), (173638080,73411955537,0), (174522600,739538056562,1), (174618061,1018104675274,1), (174852961,361168481899,1),
  (176319061,14902715899,1), (176432461,738452408149,1), (177210180,151801690037,0), (177584400,806729257562,0), (178605000,829126324562,1), (178870561,126888050899,1),
  (179625600,851523391562,0), (179955961,585139151899,1), (181422061,238873385899,0), (182177100,907516059062,0), (182272561,276201830899,1), (182779740,674373256862,0),
  (183844080,297382625537,0), (184086961,1074408413149,0), (184824061,388187165899,0), (184937461,33878008774,1), (186259500,997104327062,0), (186525061,462844055899,1),
  (186760080,977293588037,0), (187882740,786358591862,1), (187926480,386970893537,0), (188971261,980820668899,0), (189076561,574829390899,1), (189189961,220520233774,0),
  (189927061,612157835899,0), (189967680,431765027537,0), (190040461,257848678774,1), (190341900,8833745687,1), (191362500,31230812687,0), (191498580,465360628037,0),
  (191741461,332505568774,1), (191863080,11420073662,1), (192383100,53627879687,1), (192985740,898343926862,0), (196465500,143216147687,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 1223973980776, [
  (2835119,866860314863,1), (7938119,2154691667363,0), (13041119,208946471738,0), (15398759,588366414563,1), (17860500,538063803901,0), (20501759,1876197767063,0),
  (20824020,21852885601,1), (21012059,2004980902313,0), (21466739,1688583817463,0), (26115059,59235706688,1), (26341859,116472655688,0), (31444859,1404304008188,0),
  (32125259,1576014855188,1), (34303500,214550613901,0), (35721000,3085730175151,1), (38029619,48078649238,0), (40415760,1575048006001,0), (43132619,1335910001738,1),
  (44241120,3218412059101,0), (47813220,1787799404476,1), (48235619,2623741354238,0), (51200100,1197844069276,0), (52164000,2762216985151,0), (53338619,677996158613,0),
  (56545020,1883609079976,0), (62101620,2532501882226,1), (62183819,2910237169613,1), (63877259,3122034618938,0), (65885400,1065017019151,0), (66622619,796869480488,0),
  (70397759,1534020354563,1), (74405520,1197698903101,0), (75500759,2821851707063,1), (75596220,1798686867601,0), (79186259,518375580188,0), (79696559,647158715438,1),
  (80603759,876106511438,0), (83745900,379106842276,0), (86921100,3059600263651,0), (87885000,1390396631401,1), (89302500,1027999644526,1), (90809759,218192668313,1),
  (91611119,636001657988,1), (92266020,511788726226,1), (93456720,1112776690726,0), (93997260,2750894023501,1), (95232359,1334313173813,1), (96714119,1923833010488,1),
  (97822620,1160681528476,1), (103114739,2892426168713,0), (104781600,2373690086776,0), (110126520,3059455097476,1), (111317220,426866513851,1), (115765319,264583630238,0),
  (117352919,665242273238,0), (119466900,2240863036651,0), (123606000,18576277651,0), (127987020,2373544920601,1), (128175059,3180826919813,1), (129718260,1379073669751,0),
  (132767759,1106298588938,1), (133278059,1235081724188,1), (133543620,3022437722851,0), (137327400,1554952859776,0), (138607859,2580150025688,1), (140502600,1001869733026,0),
  (143710859,634404830063,1), (151404120,2336527545976,0), (156241559,563169714188,0), (156696239,246772629338,0), (160501619,1853842176113,1), (163708020,1001724566851,0),
  (169264620,1650617369101,0), (169346819,852506638988,0), (170934419,1253165281988,1), (174449819,2140337991488,1), (177187500,1194422295151,1), (178605000,832025308276,1),
  (179552819,194592795863,1), (181568520,315814389976,0), (182759220,916802354476,0), (183299760,2554919687251,1), (187086359,1880241681938,1), (187125120,964707192226,0),
  (187766759,2051952528938,0), (190697220,2767671085726,0), (192189359,3168073034438,0), (192869759,106207333313,0), (195048000,508512118276,0), (196555259,1036307754563,1),
  (196749119,1300803487988,0), (197972759,1394038685813,0), (200619720,230892177601,1), (201160260,1869009510376,1), (201852119,2588634840488,0), (208557720,2081760908851,0),
  (212601359,1852245348188,0), (214926059,2438924075438,0), (215380739,2122526990588,1), (217289520,2177570584351,0), (222928319,1440429647738,0), (224515919,1841088290738,1),
  (233134319,782515804613,0), (234721919,1183174447613,1), (234827759,994313253938,1), (235150020,1491660407476,0), (236881260,497189156626,0), (239930759,2282144606438,1),
  (240706620,2140553209726,0), (244490400,673068346651,0), (245770859,522419495063,0), (246451259,694130342063,0), (248629500,1684358135776,0), (250330619,1888726496738,1),
  (251554259,1981961694563,0), (258567120,1454643032851,1), (258756239,134787294338,1), (260536619,1230812653613,1), (261079859,1152337004438,0), (262139220,24030378226,1),
  (263404559,1739015731688,1), (266182859,2440168356938,0), (272061720,720828018226,0), (272602260,2358945351001,1), (276427620,768732855976,0), (278097419,2429011299488,0),
  (279999720,2571696749476,0), (283200419,483266103863,0), (288731520,2667506424976,1), (289922220,34917841351,0), (291818819,2658270165863,0), (294288120,82822679101,0),
  (300032759,1282053350813,0), (302024819,2000356322738,1), (302211000,2860204153276,0), (303628500,2497807166401,1), (303718259,2212153772063,1), (303912119,2476649505488,0),
  (306592020,1981596248101,0), (307782720,2582584212601,1), (309558359,452428660688,0), (310238759,624139507688,1), (312337739,722710303088,0), (314118119,1818735662363,1),
  (314661359,1740260013188,0), (315932400,1163004187276,1), (316986059,2326938740438,0), (317440739,2010541655588,1), (321489000,1811896989526,0), (324452520,1295686071226,0),
  (324867359,1082346170063,0), (326183760,301214820376,1), (326349119,1671866006738,0), (327192059,1669024897313,0), (332295059,2956856249813,1), (332749739,2640459164963,0),
  (342313020,609775894351,1), (344044260,2848881191626,1), (346987919,413275269488,1), (351653400,3024760381651,0), (352090919,1701106621988,0), (352196759,1512245428313,0),
  (354415619,2287785349238,0), (354828600,2471677254901,1), (357299759,2800076780813,1), (357493619,3064572514238,0), (358717259,3157807712063,0), (361364220,524853681976,1),
  (362596619,1118827318613,1), (365730120,572758519726,0), (369302220,2375722413226,1), (372689100,1785767078026,0), (373345859,382437826313,1), (373653000,116563445776,0),
  (375670559,969116553563,0), (376125239,652719468713,0), (377905619,1748744827988,1), (378448859,1670269178813,1), (379765260,1477060837876,0), (383590620,3120424890976,1),
  (385876559,311202710438,1), (386331239,3228382173713,0), (387162720,1689812236351,0), (390979559,1599034062938,1), (392931000,2301832830151,0), (393878819,2546284830863,1),
  (395894520,1785621911851,1), (397085220,2386609876351,0), (398981819,600539635238,0), (400569419,1001198278238,1), (409374000,1978319640151,1), (410881259,154423241438,0),
  (411075119,418918974863,0), (413100119,929963162363,1), (419311620,1748604537226,0), (421824359,2916106030688,1), (426384119,1048836484238,0), (429252059,1557039562313,1),
  (429706739,1240642477463,0), (431615520,413801558101,0), (432030359,2258192187563,0), (433346760,2652906855376,0), (434355059,2844870914813,1), (439458059,899125719188,0),
  (439912739,582728634338,1), (444131100,2275702918651,0), (444561059,2186957071688,1), (445015739,1870559986838,1), (445095000,606499286401,1), (445468259,2415904867688,1),
  (450666720,328879345726,0), (451207260,1966996678501,0), (455032620,376784183476,1), (457666319,2476293996488,0), (458604720,2179748076976,0), (458816400,2142875868526,0),
  (461991600,1589792741776,0), (462955500,3154165657651,1), (464356919,931207443863,1), (464373000,2791768670776,0), (471784619,2805717523613,0), (472893120,2924450554726,1),
  (474862619,348928140488,1), (476465220,1493837900101,0), (482233500,2105858493901,1), (485611859,2846115196313,1), (486387720,2190635540101,1), (487936559,199217375438,0),
  (492529259,1358265592688,0), (493494239,1170651643088,0), (495274619,2266677002363,0), (498597239,2458482995588,0), (499049759,3003827876438,1), (500094000,1419948317026,0),
  (503057520,903737398726,0), (504152759,1058082680813,0), (504248220,1504725363226,0), (507732419,2177044295738,0), (508575359,2174203186313,1), (512186220,122017546351,0),
  (515160119,817977827363,0), (516350819,1118471809613,1), (516537000,1096435127026,1), (517954500,734038140151,1), (520263119,2105809179863,0), (520918020,217827221851,0),
  (522108720,818815186351,0), (522649260,2456932519126,0), (526474620,866720024101,1), (530258400,2632811709151,0), (533433600,2079728582401,0), (533547119,2224682501738,0),
  (534397500,410524950151,1), (538778520,2765493593101,0), (539193359,200461656938,1), (540509760,1771022342251,0), (544335120,180809847226,0), (546621059,2074971736688,1),
  (548118900,1946901532276,0), (548856119,2854600011113,1), (551213759,443405813,0), (551294100,1393818405526,1), (552178739,3046406004338,0), (552258000,2958191321401,0),
  (552631259,358174337063,1), (557281739,1100660808713,1), (557734259,1646005689563,1), (561313919,2764967304488,0), (561930059,2704889246063,0), (565767720,1297863563851,1),
  (565979400,1260991355401,0), (566416919,819222108863,0), (569154600,707908228651,1), (570118500,2272281144526,1), (574499520,1393673239351,1), (578947619,747986992988,1),
  (580056120,2042566041601,0), (589396500,1223973980776,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 345425646274, [
  (396900,1081418153524,1), (2441880,2717814230224,1), (2936099,1428434627012,0), (3208140,2290972349374,1), (5203980,2758386694849,0), (9774119,1301331271787,1),
  (10306980,2520417857974,0), (11623500,2498032641274,1), (12417300,736441107649,0), (13414140,1815034675624,1), (15213539,596051779562,1), (15309000,2865095683774,1),
  (15409980,2282449021099,1), (17991839,2094166705562,0), (20412000,2627126846899,0), (20808900,129542806024,1), (25911900,3125150517274,1), (27317099,321024092012,0),
  (33074039,988000452062,0), (37932300,2780173471399,1), (42996539,2642894847062,0), (45817380,2311867390849,0), (48553139,2405548150937,0), (48579480,2352439855474,1),
  (50934539,1379949124562,0), (51357899,2131764744887,0), (51686640,1647056673124,1), (51754799,1421902149137,1), (54208980,1704969089224,0), (54999000,2092085801899,0),
  (56023380,1835929717099,1), (58684500,2459148844399,0), (58785480,1876502181724,1), (60857039,3034843519562,0), (63355619,2477177289287,1), (63787500,2221180007524,1),
  (64184400,2957172514774,0), (66413639,2797496823437,1), (68795039,1771897797062,1), (69615299,1813850821637,1), (71332380,1122023206474,1), (72098640,695181325624,1),
  (74378099,2996229317012,0), (75411000,1140210454399,1), (79197480,924626834224,0), (81216119,2869125961787,1), (89433839,428384847437,0), (91513800,1898288958274,1),
  (92238599,154601441387,1), (98759099,1888818782012,1), (102134639,347817620312,0), (102687480,1061053412974,1), (105336299,2597748166637,0), (107163000,1815233168149,0),
  (107559900,2551225675399,0), (107790480,823084576099,1), (112266000,1577264331274,1), (112662900,2313256838524,0), (114707880,716076367099,1), (116619599,2280767454512,1),
  (116937119,419446758662,1), (118786500,734263615024,1), (119810880,478107530224,0), (119995139,739766292812,1), (122572980,518679994849,0), (124683300,1968279792649,1),
  (125680140,3046873360624,1), (127675980,280711157974,1), (129786300,1730310955774,1), (132778980,42742321099,0), (133074900,1361381491024,1), (134480099,2672716127012,0),
  (137855639,1131714965312,1), (138177900,1123412654149,0), (142831080,1129177825099,1), (147934080,891208988224,0), (150159539,1761010333937,0), (150198300,778435608274,0),
  (155716139,1523663637812,1), (158083380,310129527724,1), (158097539,498064611437,1), (158520899,1249880231762,0), (160875839,1996179537437,0), (162162000,328316775649,0),
  (163186380,72160690849,1), (163680599,1722396131387,1), (163952640,2878895358124,0), (173161800,1324364116399,0), (173576639,1915612310312,0), (176053500,219442144399,1),
  (176450400,955434651649,1), (176778299,931966308512,0), (178736339,2388128209937,1), (186206580,723230985724,0), (186656400,479496977899,0), (188061599,614985596387,0),
  (191437139,2307560982812,0), (194241899,2033777576762,1), (196596839,2780076882437,1), (206239619,2379190121162,1), (209297639,2699509655312,0), (209323980,2940362864224,0),
  (211664880,2661821562724,0), (212102399,2425726249262,1), (212431140,2234979681874,1), (214426980,2702394027349,1), (214457339,3172025554937,0), (215743500,2680008810649,1),
  (217262099,2898242148887,1), (220056480,2054923261099,0), (224100119,2771138793662,0), (227158139,3091458327812,1), (229539539,2065859301437,1), (229962899,2817674921762,1),
  (230031900,73550138524,1), (232076880,1709946215224,0), (232843140,1283104334374,1), (234685080,79315309474,1), (234838980,1750518679849,1), (236155500,1728133463149,0),
  (239941980,1512549842974,1), (241258500,1490164626274,1), (241643099,1790831613887,1), (247400039,2457807973937,1), (248220299,2499760998512,0), (250178339,722346351812,0),
  (255097080,2361016510099,1), (259503599,2182780286387,0), (259821119,321459590537,1), (263431980,1648976421724,1), (265260539,2849756646437,0), (267907500,2403156176899,0),
  (268038839,1114295024312,1), (268304400,3139148684149,0), (268534980,1411007584849,1), (273010500,2165187340024,0), (277364099,2574728958887,1), (279531000,1322186623774,0),
  (283941299,50081795387,1), (285899339,1506243696812,1), (288319500,1451280829399,0), (288704099,1232460290762,0), (298472580,1955069670724,0), (298600139,1425676469687,1),
  (298922400,1711335662899,0), (303759839,1898192369312,1), (306807480,1243029582349,1), (310904039,2054971838312,1), (313085099,125049755762,0), (313402619,1497305608037,0),
  (316460639,1817625142187,1), (318842039,792026115812,0), (319265399,1543841736137,0), (321620339,2290141041812,0), (324425099,2016357635762,0), (324697140,233241818749,1),
  (327219480,291154234849,1), (328764539,2446920510812,1), (331795980,462687327349,1), (333906300,1912287125149,0), (334321139,2209573814687,1), (336702539,1183974788312,0),
  (337125899,1935790408637,1), (337194900,1543357660399,1), (337522799,1225927812887,1), (341901000,569396316274,0), (342297900,1305388823524,1), (346625039,2838869183312,1),
  (348421500,2959972148149,1), (348806099,908947100762,0), (352054080,1073185157599,0), (355285980,599113906099,0), (355383299,1617876485387,1), (357341339,3074038386812,0),
  (359421300,722442940774,0), (364524300,484474103899,0), (368072640,3060871527499,1), (370068480,294709324849,1), (370594980,3118783943599,0), (373243799,2009825157887,0),
  (375070500,639387150649,1), (375697980,2880815106724,1), (378006599,3192203653262,0), (382346039,389189980187,1), (384527099,1692844445762,1), (385276500,163449476899,1),
  (390707399,3111636426137,0), (391797000,2554025308774,1), (392821380,2297869223974,0), (393062339,624359183687,0), (395867099,350575777637,0), (398690640,1633058506249,0),
  (400686480,2100472851724,0), (402387599,2084793118262,0), (402705119,223472422412,0), (406085400,3181143184774,0), (408567899,270008550512,0), (410922839,1016307856187,1),
  (413727599,742524450137,1), (415841580,2948939518849,0), (419073480,2474868267349,1), (420565619,615421094912,1), (423623639,935740629062,1), (424176480,2236899430474,1),
  (426428399,661957223012,0), (429048900,493495144774,0), (434151900,255526307899,1), (435927539,1565035997687,1), (441069300,148518098899,1), (441484139,1327689301562,1),
  (442066140,1227111666874,0), (443865539,302090275187,1), (445378500,1672140795649,0), (446172300,3144125810149,1), (449064000,2039203838149,0), (451275300,2906156973274,0),
  (453788039,1956984670187,1), (455969099,27062587637,0), (459217080,2542992679474,1), (461726039,694038947687,1), (464504339,2192153873687,1), (471648539,2348933342687,0),
  (471687300,1954281625774,0), (477205139,2111586646562,0), (479586539,1085987620187,0), (480338640,1059133664374,1), (482364839,2584102546187,1), (483651000,1504162793149,1),
  (484675380,1248006708349,1), (485441640,821164827499,1), (488754000,1266193956274,0), (492836400,2369249506024,0), (494650800,2500210133899,1), (497489580,2375014676974,0),
  (497542500,1395288161899,0), (497939400,2131280669149,1), (500225339,2976051218687,1), (503030099,2702267812637,0), (503042400,1893311832274,0), (507695580,1899077003224,1),
  (509550599,1202908605137,1), (509868119,2575164457412,1), (509959800,1786303623274,1), (512926139,2895483991562,1), (515062800,1548334786399,0), (518085839,134423343062,1),
  (520165800,1310365949524,1), (525230039,291202812062,1), (527728619,2967113129912,1), (528817140,415217988124,0), (530786639,53856115937,0), (530812980,882632333599,1),
  (533591399,3013649258012,0), (533988299,2303786662262,0), (540918000,989341322524,0), (545589119,125485254287,1), (548647139,445804788437,1), (549229140,2696919188749,0),
  (551028539,2653782310187,0), (551071080,1493130163849,0), (551224980,3164333534224,1), (551848799,2695735334762,1), (553335300,1380356783899,1), (553565880,2885792232724,1),
  (558438300,1142387947024,0), (559435140,2220981514999,0), (561430980,2688395860474,1), (563132099,2378754622637,1), (563449619,517433926787,1), (563541300,904419110149,1),
  (571667339,1310269360562,1), (574472099,1036485954512,0), (574714980,67183564849,1), (576586080,303285979474,0), (580992599,2770703295137,1), (584293500,583394483149,1),
  (584368139,1229702133437,0), (589396500,345425646274,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 4204796091739, [
  (76561,5428540660028,1), (170100,3974292943864,0), (1058400,12111997643989,1), (1263780,12145067881189,0), (1682100,11266819435114,1), (1777561,818477702528,1),
  (1908900,10959481904614,1), (2100661,4613531339903,1), (2951161,2308499861153,1), (3667561,9708350569403,1), (3801661,3468382403,0), (4060980,13025293352314,0),
  (5103000,11301866697364,0), (5368561,5098287611903,0), (5929261,8249395947278,0), (6161400,5196903207739,0), (6219061,2793256133153,0), (8386261,1590416119778,1),
  (8980380,11029717645189,1), (9163980,6110198916064,1), (9517140,26764458964,0), (9525600,5308784852614,0), (9830880,9877201905814,0), (10282561,5792492998778,1),
  (11456161,7282515157403,1), (12757500,929225042989,0), (12962880,962295280189,0), (13157161,2672452199903,0), (14021280,8869496832439,0), (14434261,13223411243528,0),
  (14439600,7991248386364,0), (14906761,11942838199778,0), (15516900,6531395116489,0), (16135261,8613348286028,1), (17860500,8026295648614,0), (18918900,1921332158989,0),
  (19186380,11211693814564,1), (20811661,9951498974903,0), (22113000,2263716951739,1), (22283100,2033213803864,0), (23795100,9325740295114,0), (24640261,13587363582278,1),
  (25139761,12233614936028,0), (26527140,5000779755214,1), (26840880,839052160189,0), (27216000,9360787557364,0), (27292561,1728358549403,0), (27377640,3848264015839,0),
  (28479780,3288894304939,1), (28898100,2410645858864,0), (30426480,5321635515439,1), (32732280,11538480649939,1), (32767261,5573672271653,1), (33377400,10352894673364,0),
  (33995761,2244182357903,0), (35075880,13033381182064,0), (35514061,7470717671903,0), (35797561,6702373845653,0), (36733140,5182755924589,0), (39328380,7270802485189,1),
  (39973500,6085216508614,1), (41272261,10547687567903,1), (41650261,9523229132903,0), (42122761,8242656089153,1), (43000261,5864449007903,1), (44019061,12444732968153,0),
  (44226000,322637811739,1), (44396100,92134663864,1), (44431380,355708048939,1), (45489780,8262909601189,0), (46134900,7077323624614,1), (48286980,9143135072314,1),
  (48648600,8341721008864,1), (48926761,3814569301028,0), (51011100,469566718864,0), (51856261,9887181471653,0), (53743140,10156771220839,0), (54056880,5995043625814,0),
  (54845280,9597401509939,0), (57188880,11092302042064,1), (58309380,232464928939,0), (58846140,3241676784589,1), (59132761,4178521639778,0), (59510761,3154063204778,0),
  (59742900,2649236836489,1), (60010261,1800314558528,0), (60860761,13507448121653,0), (61879561,6075567040028,1), (63107100,2761118481364,0), (63768600,11206160711989,0),
  (66509100,12163220565739,1), (66544380,12426793950814,0), (67189500,11241207974239,1), (67602780,6321830461189,1), (68021100,5443582015114,1), (68488261,6847505457278,0),
  (68515261,6774329854778,1), (68866261,5823047022278,0), (68871600,4291066275739,0), (69365761,4469298376028,0), (69534061,13354613815028,1), (70796880,6664215253939,1),
  (71603640,13978270777714,0), (72500400,13385830829614,1), (72705780,13418901066814,0), (73124100,12540652620739,1), (75856140,8215692080839,1), (76142761,114387190403,1),
  (76169880,4053964485814,0), (76520761,13102093797278,0), (76545000,12575699882989,1), (76993261,11821520753528,0), (77020261,11748345151028,1), (77603400,6470736393364,1),
  (78721261,7138282193528,0), (78889561,2011432590653,1), (79740061,13718566153778,1), (80422380,12303550830814,1), (80797500,6813121186114,1), (80959140,1300597644589,1),
  (85220100,820039341364,0), (85498261,2783371007903,1), (85525380,5388456394564,1), (85876261,1758912572903,0), (85881600,9265081571989,1), (86544061,9290479365653,1),
  (86958900,7805228302114,0), (88657380,10485714810814,0), (89095561,2375384929403,0), (89302500,9300128834239,0), (90034261,4502034829778,1), (90628380,12485527000189,0),
  (90884761,2197003351028,0), (90984600,2349987135739,0), (93555000,3537550137364,1), (93716640,12037191637714,0), (93760380,3570620374564,0), (95704261,3147323346653,0),
  (96581761,769116265403,1), (97969140,6274612940839,0), (101868480,6595468701064,1), (103176061,6250803351278,1), (103385761,10353194519153,1), (104026561,3945771872528,0),
  (104209261,8121338642903,0), (104236261,8048163040403,0), (104404561,2921313437528,1), (104592600,11934065389489,1), (104819400,11626727858989,1), (105255061,616281958778,1),
  (105727561,13347873956903,1), (106105561,12323415521903,1), (106971480,13692539306689,1), (108745261,9840002464778,0), (111223980,7929960609814,1), (111815161,1519936460528,0),
  (111863761,1388220376028,0), (111890761,1315044773528,1), (112473900,1254086204614,0), (112714261,13095353939153,1), (113591761,10717146857903,1), (113760061,5590297255028,1),
  (114232561,4309724211278,1), (115083061,2004692732528,1), (115461061,980234297528,1), (115668000,1596470997364,1), (116326980,1014866173564,1), (116399761,3106884197903,1),
  (116993880,4781869163314,1), (117350100,8658494340739,0), (120125880,9879127579564,0), (120186061,2186668901903,0), (121829400,2588578113364,0), (121887061,11588770986278,0),
  (122034780,2621648350564,0), (122265061,10564312551278,1), (122453100,1743399904489,1), (122737561,9283739507528,0), (122947261,13386130675403,1), (123115561,8259281072528,0),
  (123588061,6978708028778,1), (124816561,3649218115028,1), (124904761,8080899494153,0), (125193600,2700459758239,0), (126081900,10838164458364,0), (126605761,3470836536653,1),
  (126705600,9992986249489,1), (126801061,12282976373153,0), (126932400,9685648718989,0), (128691061,7160684198153,0), (128825161,11467967053028,0), (129084480,11751460166689,1),
  (129446100,10950046103239,0), (129541561,4855652719403,0), (129675661,9162935574278,1), (129751261,8958043887278,0), (130126500,10028033511739,0), (130288140,4515509970214,0),
  (131452261,4347980929778,0), (132093061,11952723325028,0), (132943561,9647691846278,1), (133409761,13054914790403,1), (133528500,5417970554239,0), (134003880,9755884459564,0),
  (134455561,5549858106278,0), (134549100,4034951666989,0), (135110761,8444851832903,0), (135210600,12479993897614,1), (137781000,13667556899239,0), (138180661,124785828653,1),
  (138439980,13085952075439,0), (139044780,7595663646814,0), (139106880,2840790023314,0), (140125561,4195146623153,1), (142238880,7938048439564,0), (142884000,6752462462989,1),
  (142960561,10523873402528,1), (143615761,13418867129153,1), (143811061,8218841923778,0), (144209880,9937860628939,0), (144466261,11113835650403,0), (146551561,791518270028,0),
  (146685661,5098801124903,1), (147341880,1022954003314,0), (147611761,2588877959153,0), (147987000,13849533068614,1), (148194900,8897085318364,0), (148252561,10193620354403,1),
  (148462261,283846480403,1), (149481061,6864130440653,1), (150331561,4559098961903,0), (151197480,9810381026689,1), (151864380,13577384016439,1), (152120761,4380717383528,0),
  (152316061,13192857220028,0), (152401140,2574430830214,1), (152409600,7856451223864,1), (153166561,10887825741278,1), (153297900,1981990882114,0), (155641500,3476891414239,1),
  (157323600,10538914757614,1), (157608061,12862604171903,1), (157986061,11838145736903,1), (158400900,9079061487739,0), (158458561,10557572693153,1), (160552980,11144872935439,1),
  (161219880,899710883314,0), (161476261,7049701201028,1), (161756640,3908922738964,1), (162070380,13759360185814,1), (162522061,13556809558778,0), (163695661,1034666675528,0),
  (164412061,8434517383778,1), (165158640,13311024823339,1), (165262561,6129485905028,1), (165472261,10231877072903,1), (166055400,12718584875239,0), (166113061,3824454426278,0),
  (166260780,12751655112439,0), (166322880,7996781488939,0), (166679100,11873406666364,0), (167341561,494964512528,1), (167814061,13226556510653,1), (168664561,10921525031903,1),
  (169419600,12830466520114,1), (170176561,6823691291903,1), (172200661,6008681971778,1), (173310480,7869301886689,1), (174618061,8798469722528,0), (176319061,4188406765028,1),
  (177169561,1883375286278,0), (178681561,11797706588153,0), (178766640,8882938035214,1), (178775100,152793386989,0), (178810380,416366772064,0), (179080380,4721210440189,0),
  (179532061,9492675109403,1), (179868780,8323568324314,1), (180382561,7187643630653,0), (180513900,7137982347739,0), (180705661,10982697268028,1), (181556161,8677665789278,0),
  (183123061,13772485018778,0), (183869640,1967843598964,1), (183973561,11467453540028,0), (184534261,606396833528,1), (184824061,9162422061278,0), (187186561,2759556842528,0),
  (188887561,12161658926903,1), (190061161,13651681085528,0), (191567880,11152960765189,1), (191762161,9041618128028,0), (192213000,9967374788614,0), (192626280,5047997275564,0),
  (194179561,11831405878778,1), (194740261,970349172278,0), (196465500,4204796091739,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 5339919598712, [
  (382561,8859715792324,0), (2457000,8345896322462,0), (4635061,3097137095449,1), (5598000,3771137383712,0), (7560000,4888349104337,1), (7582500,9432618208712,0),
  (7771500,13975282584962,0), (8585161,7085785133824,0), (9538981,1433919839749,0), (9738061,10194207701074,1), (9850500,7895930556212,1), (11173500,11670251106212,1),
  (11268961,8119679370199,1), (11299500,686528981837,0), (11930461,2552556558949,0), (12150000,7116353633087,0), (12837661,1323206436949,0), (13688161,170690697574,1),
  (13791481,9683506184749,1), (14701500,12393662544962,0), (15309000,8979442986212,0), (17033461,9649627164574,0), (17392561,13833731088574,0), (18711000,6674411507462,1),
  (19466881,13335931586374,1), (22495561,6918636652324,0), (22598881,2419287097624,1), (23458500,12687969683087,1), (24309000,5105629292462,1), (24413281,13972751895499,1),
  (24902521,9706652783224,0), (25159500,11535453943712,0), (26293500,10767110117462,0), (26548981,6407935135999,1), (26748061,1156057955449,0), (27711000,2800597813712,0),
  (27994500,9614594378087,1), (28593000,9987533194337,0), (28687500,12258865382462,1), (29160000,9603361281212,1), (29516281,7057657459249,0), (30010500,2021020890587,1),
  (30294000,8835017454962,1), (30641461,5221540376449,1), (30735000,5422402624337,1), (31851061,8253128561074,1), (32089500,9953833903712,0), (32319000,11466450634337,0),
  (34020000,10313934894962,1), (34950661,13394292338824,0), (35904481,7742427044749,0), (36476881,4297781840749,1), (37422000,8008903416212,1), (40053661,6479197902574,0),
  (41579881,11394852446374,0), (42453000,6824293114337,1), (43398961,1945969327699,1), (43902000,13627056581837,1), (44343000,10214441751212,0), (44608561,4977557512324,0),
  (44711881,478207957624,1), (45004500,12101602026212,0), (45156661,13576268508199,1), (45193500,2632101360587,0), (45855000,4519261635587,1), (46682881,4479758010124,1),
  (47015521,7765573643224,0), (47398500,13593357291212,0), (48249000,6011016900587,1), (48501961,9043039933324,0), (48595500,327069881837,0), (48661981,4466855995999,1),
  (48861061,13227143857324,1), (49814881,7575278563249,1), (50778781,6269094058624,1), (51242461,10000099787074,0), (51880500,5218602152462,1), (52754461,3280461236449,1),
  (52811161,3203626853824,1), (53764981,11563926601624,0), (54337381,8119281397624,1), (55494961,4237521090199,1), (56038500,7072063136837,0), (56371021,9100065551974,0),
  (59440500,4767031658087,1), (59652000,13853965138712,0), (59773021,4490002594474,0), (60502500,6271624748087,1), (60597961,11334591695824,0), (61141500,3614515918712,0),
  (61164000,8158785023087,1), (61259461,5767468884574,0), (63463500,7379208099962,0), (63692881,9453773306374,0), (64543381,8301257566999,0), (64881000,13424860838087,0),
  (66960000,7345508809337,0), (67269661,11635189368199,1), (68639281,10090593615499,1), (68795881,2538678870124,1), (71442000,12982918712462,1), (71824561,10133548977949,1),
  (73381021,61915806349,0), (73899000,1976730394337,0), (75600000,824214654962,1), (78363000,1176292005587,1), (78458461,1143926210824,1), (78484021,7158986411974,1),
  (79002000,12531348218087,0), (79875000,9493276931837,1), (80725500,1910936541212,0), (81180061,11468040886699,1), (81283381,6968691331999,0), (81292500,1526764628087,1),
  (81553381,13275272863249,0), (81765000,12883425568712,0), (82174500,8713700008712,0), (83372461,3826389744574,1), (84279661,2597039622574,1), (84820500,2250176066837,1),
  (85130161,1444523883199,1), (85432561,5705462189824,1), (86751000,2610277058087,0), (89382661,9694110228199,1), (90153000,305245579337,1), (92727961,5160881653324,1),
  (93672000,4815815393087,0), (93937561,8192469837949,1), (94040881,3693120283249,1), (94522500,11245640044337,0), (94900500,6318803754962,1), (95468461,6117941507074,0),
  (97924500,8940608565587,1), (98190061,2429891141074,0), (98586000,10827768840587,0), (98738161,11028602136949,0), (98775000,1358268174962,1), (100129500,5889699454337,1),
  (100597021,5217907271974,0), (101452500,9664020004337,1), (102140161,6418539179449,0), (102303000,2081679613712,1), (103093981,766673885374,0), (104611500,11527109357462,1),
  (104823961,7452433415824,0), (107918881,5571615026374,0), (108769381,4419099286999,1), (111901381,7514619840124,0), (112171500,11075538863087,0), (112383000,6150307301837,0),
  (113233500,12580131953087,1), (113895000,455127186212,1), (114462000,70955273087,0), (115312500,6500779924337,1), (115344000,7257890653712,0), (115785000,3845275823087,0),
  (116163000,12930604575587,0), (116598661,837936651949,1), (116635500,10275100474337,0), (117607021,10191922568224,1), (117612000,5721203001212,1), (118124881,5753591195749,0),
  (118457521,9039406828849,0), (119596500,11382683826212,1), (120037500,7970068995587,1), (120103981,5740689181624,1), (120303061,488812001074,1), (121014000,3416171522462,0),
  (122220781,7542927244249,1), (122684461,11273932972699,0), (123322500,12861601266212,0), (124196461,4554294422074,1), (125023500,11709085526837,0), (125779381,9393114583249,1),
  (127323781,627832807999,1), (127480500,702897208712,0), (127813021,10373898737599,1), (128331000,7132721859962,1), (129356161,11574530645074,1), (129771000,3710478660587,1),
  (131094000,7484799210587,0), (131576281,8877419152999,1), (131733000,4827690381212,1), (131755500,9371959485587,0), (131944500,13914623861837,1), (132039961,12608424881449,1),
  (132583500,11257515032462,0), (132795000,6332283471212,0), (133173000,1405447181837,1), (134014381,5573540700124,0), (134023500,7835271833087,1), (134761561,8920374515449,0),
  (134874000,252931442462,1), (134905500,1010042171837,1), (135472500,625870258712,0), (136197000,4027251992462,1), (136679281,1962324716749,0), (136953961,1278723373324,0),
  (138163561,4310311557949,0), (138266881,13823127045124,0), (138402000,976342881212,1), (139252500,7406167532462,0), (142416061,12559897902949,1), (142884000,6613752784337,0),
  (142964161,7146443856949,1), (143369881,6908032608874,1), (143734500,13043577435587,0), (144797461,9332853832699,0), (144823021,1335748991974,1), (145341000,9619729508087,0),
  (146191500,2037389117462,0), (146309461,2613215282074,0), (147042000,8467213768712,1), (147253500,3541982207462,0), (147319981,10896680647249,1), (147519061,5644803466699,0),
  (147631500,12627310959962,0), (148482000,5044970569337,1), (149436781,12698918709874,1), (149926021,8432819597599,0), (151412461,9710285887699,0), (152622061,12741874072324,0),
  (152734500,9169763741837,1), (152766000,9926874471212,0), (152995381,536941006999,0), (153711000,4615866268712,0), (154057500,12944084291837,1), (154183500,1960362167462,0),
  (155034000,8390186818712,0), (155721661,3870872808199,0), (156127381,3632461560124,0), (156262500,9893175180587,1), (157247881,8786527351999,1), (157342500,3823451520587,1),
  (157963500,8740659441212,1), (158792281,21245576749,0), (160276561,2369232417949,1), (160824661,10967943413824,0), (160927981,6468593859124,1), (162445500,365904302462,1),
  (162683521,5157248548849,0), (164902500,3371881026212,0), (165114000,12458814506837,0), (165482881,4966953468874,0), (165753000,9801705677462,1), (166603500,2219365286837,0),
  (166910461,7391774692699,1), (166936021,13406834893849,0), (168925500,5984057468087,0), (169735381,13216539813874,1), (170028000,4458602912462,1), (170180161,12302435322574,1),
  (170217000,9001267288712,0), (170878500,10888427563712,1), (171162961,1629195995824,1), (171549781,10757839569874,1), (171571500,13532698568087,1), (172039021,6491740457599,0),
  (172327500,3679025989337,0), (172768500,266411158712,0), (173525461,7769206747699,1), (173619000,6696235809962,0), (173685481,3193022810374,1), (174595500,2142338336837,1),
  (175108381,12608026908874,1), (178788481,10290093415999,1), (179360881,6845448211999,1), (180905281,12092331478624,1), (183352500,2436645474962,0), (183825000,13793306415587,0),
  (184463881,13942518817624,0), (184796521,3216169408849,1), (185337000,8098126299962,1), (185526000,12640790676212,0), (185621461,10060758510199,0), (186187500,515785909337,1),
  (186282961,4493635698949,0), (186754500,131613996212,1), (186786000,888724725587,1), (187595881,3025874328874,0), (187605000,6561438647462,0), (187636500,7318549376837,1),
  (188040661,2111769837574,1), (188739000,5793094821212,1), (188928000,10335759197462,1), (189023461,5450695552699,1), (189049021,11465755753849,1), (189566881,7027424381374,0),
  (189589500,12222919472462,1), (190535461,12743222043949,0), (191385961,11590706304574,0), (191545981,7014522367249,0), (192698881,10122944934499,1), (193662781,8816760429874,0),
  (195638461,5828127607699,1), (195695161,5751293225074,1), (196465500,5339919598712,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 15410417187397, [
  (3061800,22070744986522,1), (4592700,12789960348397,0), (14730779,2098278502436,0), (26977979,15418934100686,0), (36741600,19668659550772,1), (38272500,10387874912647,1),
  (49941479,8867792003186,1), (56065079,15528119802311,0), (75966779,18257762342936,0), (82090379,24918090142061,1), (94337579,13016848664936,0), (94915800,20105402357272,1),
  (120362879,22406819004686,1), (123424679,13126034366561,1), (125533800,11042989122397,1), (146388179,6574892269061,1), (160744500,24582016123897,1), (163806300,6020446847647,1),
  (172413479,15964862608811,1), (190784279,10723948930811,1), (195955200,12899146050022,0), (197486100,3618361411897,0), (216809579,20113919270561,1), (231165900,1216275976147,0),
  (255660300,4055104218397,1), (271921979,4391178236561,0), (284169179,17711833834811,0), (289340100,1653018782647,1), (313256279,17821019536436,1), (318427200,1871390185897,1),
  (319958100,17812502623147,1), (324550800,15192045784147,1), (336219779,11269877438936,0), (353637900,15410417187397,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 21512489899016, [
  (5742781,12166411782757,0), (7409761,5984074721857,1), (8300880,19331202215441,0), (9491580,308626643441,1), (11362680,10050417577316,0), (12553380,16249739080691,0),
  (14928181,6925498104757,1), (16050841,13571267810332,0), (21976920,4780387712216,0), (24800580,4348497603566,0), (25038720,20721500149466,0), (26086741,8779228683457,1),
  (35210700,3060106324391,1), (37387980,19440387917066,0), (37891681,19045110985132,0), (38272500,19001218761641,0), (39422581,9764326347007,0), (40347720,24761371109591,0),
  (40449780,10159603278941,0), (44151361,10242317085232,0), (45682261,961532447107,0), (52050600,15070533503141,1), (56949480,20398795742441,0), (58235641,15657927885832,0),
  (63413280,3608461181441,1), (66475080,19549573618691,0), (71571481,16643025549382,0), (73102381,7362240911257,0), (75660480,16929116779691,0), (76300261,17121016287607,0),
  (77831161,7840231649482,0), (78722280,7648332141566,0), (80348641,2106769139707,1), (81879541,18047881576957,1), (82974780,4566869006816,1), (90323100,12559262365766,0),
  (90384541,22536627088207,0), (93384900,3278477727641,0), (102325561,10679059891732,1), (103720381,23521724751757,0), (104747580,17038302481316,0), (108313081,20901267912757,1),
  (109000080,13956839346566,0), (109843981,11620483274632,1), (114028441,24926580779332,0), (114878941,153558255082,1), (116348400,21949232705516,1), (121247280,2055597869441,0),
  (130772880,1206375745691,0), (132943561,1616646656857,1), (134719200,16708319027516,0), (136005361,8276974455982,0), (136794420,22468471375466,0), (137536261,24218086893232,1),
  (140053741,18484624383457,1), (141992881,18499182477007,0), (143523781,9218397838882,1), (147272580,11445568209191,0), (148558741,22973369894707,1), (150089641,13692585256582,0),
  (150572520,18537786116966,0), (157682700,10157176930016,1), (159859980,1315561447316,1), (162819720,6636544639841,1), (165881520,22577657077091,1), (166623361,24436458296482,0),
  (168154261,15155673658357,1), (169685161,5874889020232,1), (171216061,21816001457482,1), (172202641,141426510457,0), (173733541,16082538947707,0), (175672681,16097097041257,1),
  (183708000,19547147269766,0), (183769441,11290499820832,1), (185783220,85402542341,0), (189831600,985577993516,0), (198132480,24026187385316,0), (201834061,12753588222607,1),
  (204256080,5464618109066,1), (204351541,7020125712832,0), (205882441,22961238150082,0), (206426761,10133131383607,1), (207413341,13680453511957,1), (210475141,20340781311082,0),
  (212795100,19656332971391,1), (214387441,2228086585957,1), (214632180,9043482773441,0), (215856900,10375548333266,0), (215918341,18169199023207,0), (217693980,24984595210691,0),
  (217932120,16135700681216,1), (224157780,8194260649691,0), (228104100,23696203931516,1), (231165900,14415419293391,0), (233241120,20175571641341,0), (235377781,7253055209632,1),
  (238575661,17011830585982,0), (239562241,20559152714332,0), (240657480,18433453113191,1), (241093141,11278368076207,1), (242624041,1997583438082,0), (249598141,15767113587457,0),
  (251129041,6486328949332,1), (256204620,13624429543841,0), (256306680,24244558788566,0), (257191200,23805389633141,0), (259266420,4343644905716,0), (261539161,3909546390982,0),
  (262328220,20284757342966,0), (262933981,16752211251007,1), (264464881,7471426612882,0), (265492080,21624101949566,1), (268553880,12343317311441,1), (270588481,20792082211132,1),
  (272806380,9261854176691,1), (273242041,18157067278582,1), (276303841,24817395077707,0), (280154700,17254247535641,1), (282229920,23014399883591,1), (283216500,7973462897516,1),
  (285291720,13733615245466,1), (288353520,4452830607341,0), (293688061,10788245593357,0), (295463700,21294118495766,0), (297538920,1832373768341,0), (298831680,18651824516441,1),
  (299675581,21010453614382,1), (301206481,11729668976257,1), (304268281,18389996775382,0), (309303241,6923071755832,0), (311317020,23123585585216,1), (323564220,11222344108091,0),
  (323666280,21842473352816,0), (326626020,1941559469966,1), (327367861,8386160157607,1), (329687820,17882671907216,0), (330429661,15046487956732,1), (331960561,5765703318607,1),
  (332947141,9313025446957,1), (333355381,18608368178632,0), (334478041,32240808832,1), (336417181,46798902382,0), (339921241,23082555596332,0), (340165980,6859768740941,0),
  (344513941,20462098757332,0), (347514300,14852162099891,0), (350576100,5571377461766,1), (353637900,21512489899016,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 5232012125456, [
  (2561220,9919371627281,1), (5623020,638586989156,0), (6327720,7910701338656,1), (8402940,13670853686606,1), (8684820,16579699426406,1), (17661121,10669192739437,1),
  (18574920,21231356936906,1), (19230901,16686191452162,1), (20650140,1769612209481,0), (20722921,17329520538562,1), (25354501,4784949975037,1), (26025300,14621982465206,1),
  (28586520,19309341967031,1), (34710120,747772690781,0), (38272500,2720740988081,1), (40046281,3314929147762,1), (41538420,14680214839406,1), (44600220,5399430201281,1),
  (46957320,14068428289031,1), (49737240,1878797911106,1), (52799040,17819910348356,1), (54402721,14927435102812,1), (54441601,5003321378287,1), (55933621,5646650464687,1),
  (55972501,20944433815537,0), (56069701,8745098041912,1), (57503401,11663649177412,1), (67359600,2829926689706,0), (70625520,14789400541031,1), (72195181,10193628350137,1),
  (75256981,16853956149262,1), (75762540,11268768250856,0), (78824340,1987983612731,0), (82095001,2303141646037,1), (89613421,3244565028937,1), (90323100,21500681667581,0),
  (93384900,12219897029456,0), (104849640,11377953952481,0), (112615801,5440064184787,1), (112713001,18462625486537,1), (114035040,8757497113481,1), (114146701,21381176622037,0),
  (114243901,9181840848412,0), (118700521,3462936432187,1), (120158640,15417824912606,0), (120231421,19404048869437,0), (125033220,17016442232906,1), (137985120,12387315105281,1),
  (141046920,3106530467156,1), (142616581,12049785277762,1), (143404020,11775528554906,0), (144764701,12318763387162,0), (146183940,24807795252356,0), (146392801,16060540050787,1),
  (147826501,18979091186287,1), (147923701,6779755412662,1), (149454601,22720867849912,1), (150985501,13440083211787,0), (166367520,5224386457406,1), (169147440,18256653154856,1),
  (170134020,3215716168781,0), (176913601,19197462589537,1), (178405621,19840791675937,0), (181506301,16577005750537,1), (183134401,20318782414162,1), (186769800,19207781933456,0),
  (200790781,12486528084262,0), (202078800,23247652893581,0), (210481740,6464597379356,0), (210554521,1497593802937,0), (211468320,16645557468656,1), (212085421,17438706240187,1),
  (213655201,23455704952912,0), (218247901,20835248113912,0), (221479920,14723542498781,0), (224541720,5442757860656,1), (228104100,7415726157956,0), (232939681,19365227286637,0),
  (234227700,14076053957081,0), (234470581,10084442648512,1), (236001481,803658010387,0), (236788920,18763413458906,1), (239850720,9482628820781,1), (241308601,20755525220662,0),
  (247296121,5755836166312,0), (250396801,2492050240912,1), (257191200,7524911859581,1), (265594140,15963753420731,1), (269681281,23623469650012,0), (272743081,5061900373762,1),
  (276519301,9072655146787,1), (279445021,12634535368687,1), (283216500,16914882199331,1), (285777720,21602241701156,0), (288839520,12321457063031,1), (291901320,3040672424906,1),
  (300299281,14561056415137,1), (301791420,7692329935406,0), (301830181,5280271777012,1), (304853220,23633442372656,1), (305509201,21490362323662,0), (308571001,2928793047412,1),
  (308668201,15951354349162,0), (317926620,12430642764656,1), (321489000,14403611061956,0), (330173820,529401287531,0), (330878520,7801515637031,0), (333940320,23742628074281,1),
  (336297420,7189729086656,1), (337040881,18819298778512,0), (337658101,3147164450662,0), (339150121,3790493537062,0), (339189001,19088276887912,1), (339286201,6888941114287,0),
  (340817101,22830053551537,0), (343125720,21122171235281,0), (343781701,16467820048912,0), (353637900,5232012125456,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 14478571661933, [
  (3254580,34276770106958,0), (7654500,40683140051933,0), (11079180,6883290743708,1), (11513340,33022116631883,1), (15309000,24851213316308,1), (15746519,41362347541204,0),
  (15867900,22894536218933,1), (20604780,32020265606708,1), (26388180,17255932398083,0), (26822340,1358263160633,0), (28259280,16188338871083,1), (28746900,36291448497683,0),
  (31176900,33267177873308,0), (31225619,40767892054579,0), (34042680,1424005662458,0), (38491319,7031243358829,0), (38710019,38632705000579,0), (38880119,11833681123954,1),
  (41697180,27628574052458,0), (44055900,4627595026433,1), (45927000,3560001499433,1), (49086119,1279063300204,0), (54140400,27807892792058,0), (56740619,14381347495204,0),
  (57440340,22103546469383,0), (59364900,15000236680808,1), (64395119,27483631690204,1), (69328019,6968851529329,0), (69449400,38180534446433,0), (69498119,22206322778329,1),
  (74186280,5269768708583,1), (82328400,9540951599558,1), (87358619,24753989149579,0), (87624180,16710003889958,1), (94065300,10487227680308,0), (95013119,37856273344579,1),
  (97637400,19913593253933,0), (99508500,18845999726933,0), (101768519,443706027454,1), (102667619,8922062413954,1), (103367340,11184976306883,0), (104464080,7101662146958,1),
  (109374300,20859869334683,0), (110322119,22024346608954,1), (111021840,37389544696883,0), (114817500,29218641381308,0), (115425119,16747037697079,1), (117028800,5027942599058,1),
  (117077519,26648274417454,0), (117976619,35126630803954,1), (119773080,17474303801333,1), (123079619,29849321892079,1), (124683300,31232510989058,1), (126330840,5725691225633,0),
  (130734119,915110961454,0), (133115519,4057232819329,0), (133285619,19294704068329,0), (133985340,31930259615633,0), (135082080,27846945455708,1), (139992300,41605152643433,0),
  (140041019,23918631876829,1), (140940119,32396988263329,0), (141639840,16098332880008,0), (146043119,27119679351454,1), (147646800,25773225907808,1), (148424519,30261801209329,1),
  (148594619,3462777332704,0), (150391080,38219587110083,0), (155350019,8086705141204,1), (156249119,16565061527704,0), (169006619,24390036810829,0), (171558119,733134792079,0),
  (171653580,22266342928208,0), (176272319,32689883240704,0), (176491019,22254849756829,1), (178313519,5357062600579,1), (179212619,13835418987079,1), (181009080,16928375293208,0),
  (183926819,3755672310079,1), (186867119,26937703182079,0), (186962580,32638984582583,1), (191581319,16857956505079,1), (191800019,6422923021204,0), (193573800,14854655745308,0),
  (193622519,31561630990579,0), (202006019,37904800323079,0), (202176119,11105776446454,1), (206890319,1026029769454,1), (207109019,32627491411204,0), (207230400,5424823958933,0),
  (207279119,5828467534579,0), (208882800,25227297399683,1), (209830619,24208060641454,0), (211967280,14550553346708,1), (214544819,14128313964454,1), (214763519,3693280480579,1),
  (214933619,18930751729579,0), (216586019,28831988449954,0), (222418019,16795564675579,1), (222539400,15797465613308,0), (222588119,32033035924579,1), (224191800,35599939054058,0),
  (230072519,29897848870579,1), (232624019,6240946851829,1), (234590580,32214373520708,1), (237727019,963637939954,0), (237897119,16201109188954,1), (240278519,19343231046829,0),
  (240544080,5888487684458,0), (240714180,36363430182458,0), (242245080,16382446785083,1), (245381519,14065922134954,0), (245502900,10338180532058,0), (247204019,39204630104329,1),
  (247933019,32445515241829,0), (253157400,36542748922058,0), (253206119,369182453329,0), (255757619,18748775560204,0), (256023180,4699576711208,1), (260471819,8669028883204,0),
  (263677680,30904145101208,1), (265548780,29836551574208,0), (267907500,6835572548183,0), (268515119,26573750843329,1), (270896519,29715872701204,1), (271162080,26633770993208,1),
  (271332180,15072218365583,1), (272863080,37127730093833,0), (273203280,14004624838583,0), (276169619,39676035038329,0), (278986680,41276786755583,0), (279420840,25379117518133,0),
  (283654019,37540847984329,1), (283775400,15251537105183,0), (286471080,37006412647583,1), (288172080,5463876622583,0), (288512280,24377266492958,0), (291089819,19041670537579,0),
  (291308519,8606637053704,1), (291429900,41456105495183,1), (294295680,9612933284333,0), (298963019,21708921248704,0), (299084400,25624178759558,1), (301514519,40088514355579,0),
  (301684619,13289490478954,0), (301780080,5342559176333,1), (301950180,35817501674333,1), (303821280,34749908147333,1), (306398819,3209743801954,0), (306617519,34811205443704,0),
  (311475780,18917981411708,1), (313834500,37953497511308,0), (314272019,5876994513079,1), (316993619,39494058868954,1), (319130280,3086054676083,1), (321489000,22121570775683,1),
  (321926519,18979278708079,0), (324648119,10559847938329,1), (324743580,41919769220708,1), (326784780,29290623066083,1), (329702400,4332966942683,0), (329751119,5282539026454,0),
  (334926900,33561805957058,1), (337235519,3147351972454,1), (337356900,30537535332683,0), (339957119,36764416328329,0), (340052580,10255915749458,1), (340222680,40730858247458,1),
  (342093780,39663264720458,1), (342581400,17729879221433,0), (344452500,16662285694433,1), (345011400,14705608597058,0), (352714619,2552896485829,0), (355266119,20932489592704,0),
  (355531680,9067004776208,1), (360320400,25078250251433,0), (360369119,15655180680829,1), (361972800,2844228566558,1), (365057280,34203979639208,0), (365544900,12270594140183,1),
  (370575119,5100562857079,0), (371274840,3541977193133,1), (375678119,41859749070829,0), (378229619,18202847052079,0), (378929340,29746545583133,0), (386583840,13914618847508,0),
  (390987119,26027822335204,0), (392590800,23589511875308,0), (393538619,2370920316454,1), (393804180,13980361349333,1), (394238340,40119187237508,1), (395675280,12912767822333,0),
  (396162900,33015877448933,1), (398471519,23892635281204,1), (400294019,6994848124954,1), (401193119,15473204511454,1), (401892840,24287260501883,1), (403817400,17183950713308,0),
  (406296119,10195895599579,1), (408847619,28575488706454,1), (415554300,18130226794058,1), (415603019,33199416514954,1), (416332019,26440301652454,0), (416502119,41677772901454,1),
  (420997500,26488998840683,1), (423257519,4265205584329,1), (430912019,17367489779329,1), (431811119,25845846165829,1), (432510840,2996048685008,0), (439561080,14623343814458,1),
  (441262080,25117302915083,1), (444179819,28868383683829,1), (444568619,33670821448954,0), (447120119,10013919430204,1), (447819840,13368690339383,0), (452223119,4736610518329,1),
  (454774619,23116203625204,1), (454870080,24995985468833,0), (459488819,13036456948204,0), (459707519,2601423464329,0), (461530019,27740131433704,1), (463128840,23741331993758,1),
  (464565780,38571407704208,1), (465053400,16638022205183,0), (467362019,15703707659329,1), (467532119,30941178908329,1), (469184519,40842415628704,0), (470083619,7284276889579,1),
  (471880080,3826091098208,1), (474797819,39241025338204,1), (475186619,2006967977704,1), (476839019,11908204698079,1), (478003680,7975147759958,0), (479534580,30030659488208,0),
  (482841119,15109252172704,0), (485488080,3704773651958,1), (490495619,28211536367704,0), (492877019,31353658225579,1), (493142580,29909342041958,1), (493312680,18347789414333,0),
  (497980019,26076349313704,0), (499753800,12125013204683,0), (500797080,14077415306333,1), (505415819,7577171866954,0), (505804619,12379609632079,1), (507457019,22280846352454,0),
  (508356119,30759202738954,1), (510492780,27652837541708,0), (513070319,20679456061954,1), (513410400,2695181418308,1), (515111519,35383130547454,0), (515840519,28624015684954,0),
  (518147280,11820910806083,0), (520724819,33781740256954,0), (520943519,23346706773079,1), (523495019,41726299879954,0), (523760580,8618130225083,0), (523930680,39093072723083,0),
  (525461580,19112089325708,0), (528379319,4847529326329,1), (528598019,36448990968079,1), (531585180,23261145987458,0), (535815000,41229068560058,0), (536033819,17949813521329,0),
  (538075019,32653488006829,0), (539239680,7429219251833,0), (541110780,6361625724833,0), (544028400,23440464727058,1), (544077119,35854535481454,0), (546724080,3158845143833,0),
  (548765280,32566194114833,0), (549252900,10632808615808,0), (553384019,16821561271204,0), (554378580,29363413533833,1), (556079580,39857372634458,0), (564561900,21005450270183,1),
  (566433000,19937856743183,0), (566991900,17981179645808,0), (569422019,36267014798704,0), (574695119,4190682010204,1), (577342080,23904128452583,1), (577512180,12342575824958,1),
  (579383280,11274982297958,0), (579870900,31378091924558,0), (582300900,28353821300183,1), (587037780,37479550687958,0), (589396500,14478571661933,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 54331742476733, [
  (7802881,2860293442141,0), (9072000,23025619936733,0), (16821961,7799821402816,0), (22265161,25203275672941,1), (23500800,30822435944483,1), (24019081,19206108437266,1),
  (28992600,27576994283483,1), (37574161,29486714736691,1), (39603481,16353504221266,1), (42843481,35874503411266,1), (43912800,15354461547608,0), (45927000,5786099754233,1),
  (51030000,43147207143608,1), (51295561,26403696250066,0), (54999000,29450778532358,0), (58401000,17710982579858,0), (65280600,12294106759733,1), (65583961,37731012885316,0),
  (66339000,45288926675483,1), (69946081,32056425628516,0), (75411000,13982804135483,0), (78398161,22585618467316,0), (82128600,48389824302233,0), (88604161,7117644070441,1),
  (90228600,36143872410983,0), (95331600,18534178482233,1), (97222561,39254013441316,1), (98733600,6794382529733,0), (102540600,32921849905358,1), (105148800,23921339675108,1),
  (107428561,23786039044441,1), (117369000,34104391342358,1), (119145600,46297209450983,0), (123984961,37783894849066,1), (126079081,29438768422891,0), (134531161,19967961261691,0),
  (136560481,6834750746266,0), (145152000,48170993699858,0), (146766481,46337577667516,0), (150006481,10887775539391,1), (163776600,41488728032858,1), (168879600,23879034104108,1),
  (177109081,7069697756641,0), (178605000,42671269469858,0), (180117961,35166237643441,0), (191899800,54381350795108,0), (195933481,23738092730641,0), (205896600,21786419252858,0),
  (209488561,34018699030066,1), (214326000,29345014604858,1), (218370600,33711302078483,0), (223398000,53009693382983,0), (227231881,27609052477141,1), (231903000,23660203501733,0),
  (236250961,32548580437816,0), (237826800,5835708072608,1), (238620481,17067410731891,1), (241694161,49952034707941,0), (243318600,2590266411608,1), (244944000,33628453668608,0),
  (252066481,21120435525016,1), (254224321,37639552269916,0), (255630600,54339045224108,1), (263730600,42093093332858,1), (265356000,18160479271733,0), (267132600,30353297380358,0),
  (277830000,30085362097358,1), (279169081,17302357742266,1), (279606600,42278180205983,0), (289375081,1834383345391,1), (290115961,27260384062816,0), (292383961,29930923232191,0),
  (296454600,23403096430358,1), (297827161,47334377502316,0), (300018600,26810205809108,1), (310357321,35021895064291,1), (320563321,19553920667416,1), (324188881,18090299002141,1),
  (331695000,9117663470483,1), (333207961,23029826962816,1), (333471600,21310481579108,1), (335302081,14684700536641,1), (339886800,38437438724483,1), (341145961,4891313396566,0),
  (343754161,5213893375441,0), (345508081,54187527457891,1), (347004000,11259383002358,0), (350973000,52533755709233,0), (364332481,15885121113766,0), (367416000,50762209923608,0),
  (371385000,37065781312358,0), (372784561,6414313952566,0), (376488000,19456087383608,1), (378102600,16502000160983,1), (379890000,7716291431108,1), (387072961,17741630587816,1),
  (389340961,20412169757191,0), (392931000,17684541597983,0), (399887161,2596236169816,0), (401916481,44433826972516,0), (406225800,29394622923233,1), (411717600,26149181262233,0),
  (415362481,48486851765641,0), (420222600,51770492699108,0), (422623321,29786580653041,1), (427593600,26334268135358,0), (428652000,4358286732983,1), (428917561,3796656746941,1),
  (432696600,8724574206608,1), (433755000,41719394122358,1), (436454881,12854984590891,0), (444441600,7459184359733,0), (450917161,35197966821691,1), (458136000,12554991114233,1),
  (464853600,46962011280983,0), (468255481,26348195370016,0), (469956600,29352317352233,0), (478756321,27168923447416,0), (482381881,25705301782141,0), (485050561,1178999541316,0),
  (494991000,50286272249858,0), (496503961,50396243203441,0), (498598081,42051116777266,0), (499338961,12506316176566,1), (501870600,44869396429733,1), (504063000,18980149709858,0),
  (515403000,34818297852983,1), (517256161,17112335219191,1), (517422481,3748710433141,0), (519580321,20267827178041,0), (524475000,3512175312983,0), (525874561,49248704590066,0),
  (529786321,4799852781166,0), (531192600,37919195479733,0), (536080561,33780730193191,0), (543617881,42839058037141,0), (544395600,8063549659733,1), (550368961,45108046828441,1),
  (552636961,47778585997816,1), (554212800,13450710852608,1), (559315800,50811818241983,0), (561330000,41243456448608,1), (563183161,29962652410441,0), (564807600,47566376580983,1),
  (566433000,23633762519858,1), (568452481,36350441085016,1), (570315481,36580855355641,1), (573804000,53168339274233,0), (575713321,17650169972416,0), (578907000,35558645345483,0),
  (592213561,31163072987566,0), (592428600,46486073607233,0), (594216000,37700364877358,0), (599319000,20090670948608,0), (601095600,32283489057233,1), (605761081,17064388905391,1),
  (606501961,42490389622816,0), (614136600,42251739224108,1), (617943600,13408405281608,1), (620551800,4407895051358,0), (621345481,14211784689391,1), (631146600,38523560779733,0),
  (631846321,15032512766791,0), (638140561,44013390178816,0), (640143000,44125523472983,1), (647022600,38708647652858,1), (648081000,16732666250483,0), (648346561,28545415781941,0),
  (655883881,37603743625891,0), (660555000,28657549076108,0), (667272481,27062101880641,1), (684282600,4365589480358,0), (686890800,50335880568233,0), (689170561,21644319512566,1),
  (692382600,47090438907233,0), (694008000,23157824846108,1), (694273561,41395732973191,1), (695784600,35350642954733,1), (708561961,52723049608441,1), (709317000,25299544377983,0),
  (710829961,422787459691,0), (714420000,7689850449233,0), (718389000,48964223156108,1), (718767961,37255075211566,1), (721035961,39925614380941,0), (726894000,19614733274858,0),
  (736851481,28497469468141,1), (739009321,45016586213041,1), (749215321,29548611816166,1), (760347000,14115009044858,0), (762123600,26307827153483,1), (765930600,52435294529108,0),
  (772406161,15208584524191,1), (774160081,9211417288516,0), (774900961,34637418005941,0), (775656000,16256728576733,1), (779538481,21826787469391,1), (780759000,53617835966108,0),
  (788130000,28181611402358,1), (789744481,6358813072516,1), (805140000,24453432957983,0), (808542000,12713637005483,0), (808973881,25467332945266,1), (811857600,3889651806608,1),
  (813645000,50074744394858,1), (815421600,7296761185358,0), (815724961,27736321736566,1), (817992961,30406860905941,0), (828198961,14938886509066,1), (834877800,34391968497608,0),
  (838745161,52093754239816,0), (841995000,7213912775483,0), (845472600,13536832907858,1), (847363561,29259322292566,0), (848874600,1797036955358,1), (849117481,23262155056891,0),
  (855289800,18923994100733,0), (857304000,9355632307358,0), (860392800,1314300171983,1), (861348600,13721919780983,0), (866376000,33020311085483,0), (871117081,54663465131641,1),
  (874881000,3670821204233,0), (882063961,9650690134066,1), (886788000,17552336688608,1), (894878161,49476097034191,0), (896907481,36342886518766,0), (898608600,34349662926608,0),
  (900147481,893084390641,1), (907408321,37163614596166,0), (921239881,20232018534016,0), (927120600,6635736638483,1), (927990961,22501007325316,0), (940805161,7355612907316,1),
  (942834481,49193203710016,0), (948232321,30262518326791,0), (953127000,8509520887358,0), (954526561,4272594420691,1), (956280481,53246228503141,1), (958438321,14794543929916,1),
  (961632000,34130832324233,0), (969835561,8556033484441,0), (973539000,48012347808608,0), (977372881,17614361328391,0), (981288961,2802475828441,1), (984123961,19883350119691,0),
  (986391961,22553889289066,1), (988761481,7072719583141,1), (989982000,46240802022983,0), (996861600,40823926202858,1), (998967481,46575546504391,0), (1002041161,24489369162316,1),
  (1004365321,27644861121166,1), (1007559000,40555990919858,1), (1008379800,40341189419483,0), (1009335600,52748809028483,0), (1010659561,1654937215066,1), (1014571321,12176886724291,0),
  (1018196881,10713265059016,1), (1019466000,54437506404233,0), (1020865561,41157764136316,0), (1022868000,42697710451733,1), (1027971000,25088016522983,1), (1037421961,184818622816,1),
  (1055100481,43957889298766,1), (1056321000,37197986221733,1), (1058340481,8508087170641,0), (1059798600,43520906354108,0), (1060498321,25027203915541,0), (1069615800,48908067546983,0),
  (1074718800,31298373618233,0), (1076733000,21730011824858,1), (1076998561,38540106930691,0), (1083612600,16313136004733,1), (1084535881,47598434774641,0), (1093554961,52537962735316,0),
  (1093895161,50190003544816,0), (1095649081,44192836309141,1), (1095924481,37056793029391,1), (1096086600,28238018830358,0), (1101114000,47536410134858,0), (1104101161,34722029147941,1),
  (1106130481,21588818632516,1), (1112934600,9362935054733,1), (1114722000,577226324858,0), (1122925561,51390424121941,0), (1128243600,11504654586608,1), (1130462881,5477950647766,1),
  (1143072000,12687196023608,1), (1149687961,49920305529691,1), (1149951600,7270320203483,0), (1150028161,47572346339191,1), (1157322600,36804896957858,1), (1160234161,32104371942316,1),
  (1162263481,18971161426891,0), (1165503481,38492160616891,0), (1178793000,54331742476733,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 34266299456702, [
  (265561,62703871408804,0), (945961,37336393397929,1), (1286161,64353788677804,0), (1458000,69474355464827,0), (1701000,62108653371077,1), (3158881,58810852328854,0),
  (3402000,10548738714827,1), (4347961,69303540484804,0), (4688161,16918667194054,0), (4860000,45756794722952,1), (5103000,38391092629202,0), (5368561,70953457753804,0),
  (6561000,73599148637327,0), (6804000,66233446543577,0), (8505000,14673531887327,1), (8747881,37597630298854,0), (9428281,12230152287979,1), (9450961,77553126829804,1),
  (9791161,25168253539054,0), (9962881,43342877931979,1), (9963000,49881587895452,0), (11129281,67914860116729,1), (11492161,1450692797179,1), (11663881,19625317190104,1),
  (13608000,18798325059827,0), (13873561,31767922615054,1), (15065881,51592464276979,1), (15066000,54006381067952,0), (15309000,46640678974202,0), (16767000,2446466411702,1),
  (17010000,74483032888577,1), (17275561,63735069701929,0), (17933281,52446885719854,1), (17955961,38367591691054,1), (18273481,62012429104,0), (18468000,30288820326077,0),
  (18953881,54096802988854,1), (18976561,40017508960054,0), (19556521,42971646546454,0), (19656961,14650030949179,0), (19997161,41667426229054,1), (20169000,58131174240452,1),
  (20412000,50765472146702,1), (21257521,19254085804579,1), (21335281,5011764236104,0), (21357961,70334738777929,0), (22113000,78607826061077,1), (23814000,27047911404827,1),
  (24659521,51221232891454,0), (25272000,62255967412952,1), (25515000,54890265319202,0), (25780561,24549534563179,1), (26360521,27503672149579,0), (26460961,78584325122929,1),
  (26801161,26199451832179,1), (27216000,3330350662952,1), (27458881,14911267850104,1), (28674000,38538406671077,1), (28917000,31172704577327,0), (29840281,45228497667979,1),
  (30180481,72245892947854,0), (30375000,66380760585452,0), (30618000,59015058491702,0), (31463521,35753258494579,0), (31881481,48528332205979,1), (32076000,14820845929202,0),
  (32319000,7455143835452,1), (33777000,42663199843577,0), (34020000,35297497749827,0), (35721000,63139851664202,0), (36984481,56777918550979,0), (37007161,42698624522179,0),
  (37179000,18945639101702,0), (37422000,11579937007952,0), (37664881,31410440540104,0), (38267521,20285284097704,1), (38880000,46787993016077,1), (39123000,39422290922327,1),
  (40581000,74630346930452,1), (40824000,67264644836702,0), (42281881,69122835260104,1), (42525000,15704730180452,0), (43982881,45405274518229,0), (44226000,43547084094827,1),
  (45171961,55897962674179,1), (45683881,21687713776354,1), (45927000,71389438009202,1), (46192561,57547879943179,1), (47213161,59197797212179,1), (47384881,77372421605104,1),
  (47628000,19829523352952,0), (47893561,33830319201304,1), (48573961,8462841190429,1), (48914161,35480236470304,0), (50252281,78226843047979,0), (50274961,64147549019179,0),
  (50615161,11762675728429,1), (50787000,3477664704827,0), (51030000,75514231181702,0), (51295561,65797466288179,0), (51975961,40429988277304,0), (52316161,67447383557179,1),
  (52487881,6219739379479,1), (52996561,42079905546304,0), (53676961,16712427535429,0), (54432000,51796670439827,0), (54697561,18362344804429,0), (55377961,72397135364179,1),
  (56133000,236755783577,1), (56398561,74047052633179,1), (57078961,48679574622304,0), (58679521,53283629477704,1), (58779961,24962013880429,1), (59120161,51979409160304,0),
  (59291881,70154033553229,1), (59535000,55921463612327,1), (60480961,1244453138554,1), (60993000,11727251049827,0), (61236000,4361548956077,0), (61478881,16973664436354,0),
  (61501561,2894370407554,0), (62181961,56929160967304,1), (62522161,4544287676554,1), (62693881,22718912069479,0), (62937000,32203902870452,0), (63179881,72658372265104,1),
  (63782521,61533215822704,1), (64223161,60228995505304,1), (64638000,60046256784827,1), (65561281,23573333512354,0), (65583961,9494039483554,0), (66096000,15852044222327,1),
  (67184521,14098094338954,0), (67262281,79258041341104,0), (67284961,65178747312304,0), (67797000,43694398136702,1), (68040000,36328696042952,1), (68885521,69782802167704,1),
  (68963281,55540480599229,0), (68985961,41461186570429,1), (69303481,3155607308479,0), (71199000,19976837394827,1), (71442000,12611135301077,0), (71684881,33472837126354,0),
  (72287521,22347680683954,1), (72387961,73428333657304,1), (72705481,35122754395354,1), (73143000,40453489215452,0), (73385881,9755276384479,0), (74406481,11405193653479,0),
  (74844000,68295843129827,1), (76545000,16735928473577,0), (78246000,44578282387952,0), (79947000,72420636302327,0), (81913561,35892715787554,1), (83349000,48703075560452,1),
  (83591881,26254449074479,1), (83614561,12175155045679,0), (84612481,27904366343479,1), (84635161,13825072314679,0), (85895521,70814000460829,1), (85995961,42492384863554,1),
  (86508000,32351216912327,0), (86751000,24985514818577,0), (88208881,63966843794479,0), (88452000,52827868732952,1), (90153000,1267954076702,1), (90418561,76109449219429,1),
  (91098961,50741971208554,0), (91439161,77759366488429,1), (92799961,27024410466679,0), (93140161,54041805746554,0), (93311881,72216430139479,1), (93312000,64318363999202,1),
  (93555000,56952661905452,0), (94500961,3306849724804,0), (95012881,48498869397604,0), (95013000,12758449342952,1), (95256000,5392747249202,0), (95521561,4956766993804,1),
  (96179281,73070851582354,1), (96201961,58991557553554,1), (96542161,6606684262804,1), (96713881,24781308655729,0), (96714000,40600803257327,1), (96957000,33235101163577,0),
  (97902961,35273996811679,1), (98658000,61077455077952,0), (98923561,36923914080679,0), (99944161,38573831349679,0), (100359000,9517540421702,1), (101622481,28935564636604,0),
  (101645161,14856270607804,0), (101816881,33030895000729,1), (101817000,44725596429827,0), (102060000,37359894336077,0), (102325561,68891061167554,0), (103323481,5218003894729,0),
  (103518000,72567950344202,1), (103761000,65202248250452,0), (104026561,45173500425679,0), (104606521,48127638012079,0), (104706961,19806022414804,0), (105219000,21008035687952,1),
  (105462000,13642333594202,0), (106307521,24410077270204,1), (106385281,10167755701729,0), (106919881,41280481345729,1), (106920000,48850389602327,0), (107163000,41484687508577,0),
  (108108961,51773169501679,0), (108620881,17562920603854,0), (108864000,69327041422952,0), (109106881,67502380799479,1), (109787281,42134902788604,1), (109809961,28055608759804,1),
  (110565000,17767126766702,0), (110807881,43784820057604,0), (110830561,29705526028804,0), (111410521,32659663615204,1), (111510961,4338048017929,1), (112266000,45609480681077,1),
  (112508881,20067259315729,0), (113189281,74102049875479,1), (113529481,21717176584729,0), (113724000,1415268118577,1), (113967000,73451834595452,1), (114209881,75751967144479,0),
  (114812521,64626810702079,1), (114912961,36305195104804,1), (117369000,49734273853577,0), (119070000,77576627767952,1), (120333481,6249202187854,0), (120771000,26016713111702,0),
  (122229000,61224769119827,1), (122472000,53859067026077,1), (122714881,36566432005729,1), (123317521,25441275563329,1), (123735481,38216349274729,0), (124173000,2299152369827,1),
  (125631000,37507208377952,0), (127332000,65349562292327,1), (127575000,57983860198577,1), (128861161,32386641590929,0), (129032881,50561265983854,0), (129276000,6423945542327,0),
  (130977000,34266299456702,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 60490574906239, [
  (3207600,381246502114,0), (4738500,3220074744364,1), (47628119,17466757776707,0), (49134600,85546093769614,0), (62937119,31660898987957,0), (71186159,118311133959257,0),
  (73629000,4857860268739,1), (81147420,80453187376039,0), (86495159,6395789793632,0), (91854000,104710784064364,0), (96592500,47440283902489,0), (100953659,75850027771757,1),
  (104110920,123035611009789,1), (114817500,21183722321239,1), (124173119,88437463832957,1), (124937759,56051020543757,1), (137781000,63766145954989,0), (140246759,70245161755007,0),
  (147901259,77342232360632,1), (173001420,124673396534164,0), (177498659,20711248451132,1), (185248620,21274537095289,0), (186915600,88821664818364,0), (195964920,41146334791039,0),
  (207191520,19927913441914,1), (208372619,40395755117957,1), (209137259,8009311828757,0), (209879100,5294603075239,1), (210826919,64690440282707,1), (223681619,54589896329207,1),
  (224446259,22203453040007,1), (229635000,107986355113114,1), (231175620,106439384362789,0), (239585159,22227716529257,1), (246110400,114516699934114,0), (247239659,29324787134882,0),
  (252598500,24459293369989,1), (255806100,90459450342739,0), (276995819,27955517558207,0), (278769600,6932388599614,0), (288573959,67648968405257,1), (292037400,73572061824739,0),
  (292572119,118463531779832,1), (293336759,86077088490632,1), (295026419,16648731567707,1), (296228459,74746039010882,1), (300066120,108077169887164,0), (300226619,125560602385457,1),
  (300991259,93174159096257,1), (301733100,49514812233364,0), (308645759,100271229701882,0), (312823620,89697576780289,1), (321489000,26097078894364,1), (323029620,24550108144039,1),
  (323784659,100295493191132,1), (330588659,36543175186757,0), (333745920,44421905839789,1), (338430960,74328042825514,1), (344972520,23203484490664,0), (347660100,8570174123989,1),
  (358750620,48752938670914,0), (361195319,106023294220082,1), (361462619,56227681853582,0), (363916919,80522367018332,0), (365118959,12510189084632,1), (367416000,111261926161864,1),
  (367936020,65785908124414,0), (384357960,33383404716139,1), (390899520,108368331758164,0), (391920120,26187893668414,1), (407133659,107513881243007,1), (422442659,121708022454257,1),
  (430085819,43787444293832,1), (430284960,118548251983639,0), (436826520,67423693648789,1), (437740319,50884514899457,1), (446426759,101909015226257,0), (448116419,32480658303332,0),
  (449318459,90577965746507,1), (450604620,92973147829039,1), (452781900,119430056507239,0), (456972959,97675036352132,0), (460810620,27825679192789,0), (469220159,109030349321132,1),
  (469390259,123200227043132,0), (473568120,9446086085914,0), (476874659,116127419926757,0), (483774120,70408102826539,1), (491333159,59472172528007,0), (505717020,69061479173164,0),
  (506642159,73666313739257,0), (506737620,112990526460289,0), (514285319,121855220955707,1), (517006919,96354293753957,1), (518208959,28342115820257,1), (522138960,36658975764889,1),
  (522207119,79156679194832,0), (525863459,35439186425882,0), (529594319,9939876790082,0), (530626259,53867306511257,1), (537516119,93350820406082,1), (538280759,60964377116882,0),
  (540417420,49335262412914,1), (544635900,37540780288489,1), (545102460,79241399398639,0), (567599400,80123203922239,0), (567878159,4333393207382,1), (568065960,121823823032389,0),
  (575532659,11430463813007,0), (579734939,79248880453982,0), (583187159,18527534418632,1), (590562900,122705627555989,1), (590830319,66716441635082,1), (591029460,38296761289264,0),
  (594753959,99312821876507,1), (598591620,31101250241539,0), (602408459,106409892482132,1), (606139319,80910582846332,0), (606406619,31114970479832,1), (608860919,55409655644582,1),
  (613992960,80879184923014,0), (614061119,38212041085457,0), (617717459,120604033693382,1), (620534520,29754626588164,1), (622480259,12922668401882,0), (632271420,93555471571039,1),
  (634312620,55304080768414,0), (643498020,72337050221914,1), (644518620,116266097509039,1), (648625439,17013030527732,1), (659453400,124343413080364,0), (659732159,89498240474882,0),
  (663934439,31207171738982,0), (666461520,114919473855664,0), (677751419,119283291095207,1), (682684319,25771803525707,0), (682951619,102085676536082,0), (686607959,58368183767132,1),
  (690606119,109182747141707,0), (691370759,76796303852507,1), (694262459,65465254372757,1), (701161920,95193257095414,1), (726166620,99524289926539,1), (728622659,27262390548632,0),
  (732824939,95080807189607,1), (740479439,102177877795232,0), (747088920,54248618986039,1), (748133939,109274948400857,0), (751307400,42454136861614,0), (751574819,89645438976332,0),
  (758315520,33030197636914,1), (761950919,71241582380207,1), (770052420,96831042619789,1), (772093620,58579651817164,0), (778461959,17423545657757,0), (780759000,121088639308114,0),
  (793015920,13303980876664,0), (804242520,118195044904414,0), (808461000,106400562779989,0), (809369939,39942027868982,1), (812822159,105330167210507,0), (815979420,55886404510414,1),
  (818020620,17635013707789,1), (820476659,112427237816132,1), (824678939,54136169080232,1), (826686000,80144001198739,0), (833733119,123784168351082,0), (838495919,16102803059582,0),
  (841387619,4771753579832,1), (843696119,125014673877332,0), (852115259,99725301193757,0), (853804919,30296944270832,1), (854388000,65455924670614,0), (861906420,14941766401039,1),
  (863947620,102799860975289,0), (889554960,87430327020514,1), (895576500,81781786723114,0), (897021659,57288458495507,0), (898784100,21672458318989,1), (901223939,125106875136482,0),
  (904676159,64385529101132,1), (907833420,100106613668539,0), (908878439,6094460365232,0), (910278119,68645389030457,1), (912319319,112574436317582,1), (916242959,19061331182132,0),
  (919973819,119671506923207,0), (923278500,67093710194989,1), (923897459,26158401787757,1), (928660259,44586521873132,0), (930349919,101267650327082,1), (930796920,16579551925414,0),
  (941503500,40837148613739,1), (943044120,39290177863414,0), (969205500,26149072085614,1), (981221159,9246749780507,1), (985423439,77065166421482,0), (986823119,13506609709832,1),
  (988971120,124455025130914,0), (999240419,39031800400832,1), (1000442459,97129107844007,1), (1004440619,21834185841707,1), (1008096959,104226178449632,0), (1010394000,42474934138114,0),
  (1015132500,111313919353114,0), (1015751459,111323249055257,1), (1050111659,73120385231132,0), (1056321000,1530296028739,0), (1056841020,82163763368164,0), (1057861620,126092810655289,0),
  (1061968439,21926387100857,0), (1076987459,41990328523382,1), (1078677119,98671456977332,1), (1084641959,49087399129007,1), (1091094419,124196647668332,0), (1091541420,62437546607914,1),
  (1095759900,50643064483489,0), (1103788620,85148172545914,0), (1125211500,3168081553114,0), (1129950000,72007066768114,0), (1149715620,44203534436539,1), (1151382600,111750662159614,0),
  (1155222119,43532677656707,0), (1161186959,120058105185257,1), (1162876619,50629748262332,0), (1171658520,42856910783164,1), (1175877000,31062428658739,1), (1215058439,37758313836482,0),
  (1217065500,47388290711239,1), (1217585520,1912272673789,1), (1220273100,113388447683989,0), (1221804000,116227275926239,0), (1231767119,114503383712957,0), (1241569620,88423743594664,0),
  (1277290620,112626574121539,0), (1291603439,108729019892732,0), (1302897960,97257040166764,0), (1312127100,31499171465239,0), (1315966619,66461674997957,1), (1325394900,98138844690364,1),
  (1325861460,13729978423639,1), (1332403020,88714905465664,1), (1348824960,56312402057389,1), (1355366520,5187843722539,0), (1368148439,53590240572107,1), (1369144620,30737297902789,1),
  (1372451159,63718283146757,1), (1375802939,60687311177732,1), (1394285400,99776630214739,0), (1394751960,15367763948014,1), (1401293520,90352690990039,1), (1402314120,8172252900289,1),
  (1407820619,25517036888582,0), (1417248900,16249568471614,1), (1417715460,57950187581764,1), (1424257020,6825629246914,1), (1447220520,49408052880664,0), (1448241120,93337100167789,1),
  (1469056619,82293601733582,0), (1470184020,91990476514414,0), (1474402500,80195994389989,0), (1476711119,89390672339207,1), (1504884420,72264259754164,1), (1506925620,34012868951539,1),
  (1509637619,111912389682332,0), (1510402259,79525946393132,0), (1516111020,51045838405039,1), (1525541159,79550209882382,0), (1528892939,76519237913357,0), (1529889120,76595292585289,0),
  (1553256119,34251893018582,1), (1555029900,19525139520364,0), (1555496460,61225758630514,0), (1594601759,31484237678132,1), (1602086159,24411430561757,1), (1621743120,120815501743414,0),
  (1642665420,75539830802914,1), (1647350460,105445967788639,1), (1654805819,44333372801957,0), (1658110500,42526927329364,0), (1662727619,1634831041082,0), (1663492259,95357873128757,0),
  (1665628920,118122254436664,0), (1670382119,8731901646707,1), (1671146759,102454943734382,0), (1676335500,16270365748114,1), (1678631159,95382136618007,1), (1681074000,85109350963114,0),
  (1686285659,102479207223632,1), (1693277460,64501329679264,0), (1693940159,109576277829257,1), (1714000619,57180890359832,0), (1722262500,101435213015614,0), (1725470100,41325884611489,1),
  (1734519420,119760039961039,0), (1745226000,17908151272489,0), (1755176159,40243357297382,0), (1755346259,54413235019382,1), (1757482920,36232978217914,0), (1768189500,60490574906239,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 84735490799077, [
  (12598740,10653396638002,1), (14022839,56959796460626,1), (21167039,116320422910751,1), (28904040,122045342678377,0), (35222040,8275574691502,0), (44130539,99942567667001,0),
  (45914159,8298675527201,0), (56643300,71196463797577,0), (60494159,41938270265951,1), (62596800,44021355837577,1), (63798840,104832130161877,0), (67176540,109488986991502,0),
  (79606800,38440753310077,1), (91841159,101652450416576,1), (99508500,26867068937827,0), (100869300,31465000150702,1), (102071340,92275774475002,1), (105876839,117557860862501,1),
  (116082839,40217988878126,0), (119654939,6843559414751,1), (122472000,120220843827202,0), (123261059,13986730649951,0), (137768159,68896739929076,1), (137781000,14310713250952,0),
  (142618439,116575189547876,1), (151803839,84802150375001,1), (157694040,43760927719627,0), (161718120,116809281698227,1), (165581939,100197334304126,1), (179115300,106681816825702,1),
  (183695159,36141029441576,0), (184681620,84053571210727,0), (189648540,18864854642752,1), (200377800,99706063666327,1), (201579840,34407352613752,1), (202078800,73926106338202,0),
  (211659599,48704664175226,1), (217387800,94125461138827,0), (224543340,1651642126252,0), (230900339,84438198036251,0), (234623099,32326808931476,0), (237629700,52173888225577,0),
  (249888240,8469682605502,1), (250802039,78651355850126,1), (252938700,72373243026202,0), (253863839,68060342792501,0), (257202540,112001991235252,0), (257435939,34685913329126,0),
  (260253000,49796066279077,0), (261613800,54393997491952,0), (272851740,101823457494877,0), (273765539,62273500606376,1), (275902200,39617532538702,0), (289157040,87105918158377,0),
  (298525500,37239710592202,1), (301587300,16057684476952,0), (304466040,107305272959002,1), (306458759,31856790482576,0), (306969059,9073374076826,1), (307153620,119538924238852,0),
  (311124240,89267101808002,0), (319692539,29517790118876,0), (329932559,118805004209951,1), (335511839,79888793801876,0), (339859800,3501328790077,1), (342656039,13139934875126,1),
  (350393040,41793851984002,1), (352896059,102427148966201,0), (359019659,81245122850951,1), (361122300,122635061007577,0), (362324340,57336349955002,0), (368681339,112280551950626,0),
  (381983159,64867267607201,0), (395216939,62528267243501,0), (398034000,105480774107827,1), (398374200,75102885566827,0), (406662120,61670502377602,1), (413683200,95302240367452,0),
  (414608339,79524841463126,0), (417947040,8821503199627,0), (420997500,72725063620327,1), (421276259,76076999640701,0), (421786559,53293583234951,0), (426938040,16681140610252,1),
  (441143939,29772556756001,0), (459257159,91825737270326,1), (464107439,13394701512251,1), (465210540,4124784923377,1), (482220659,75447882026576,1), (483498839,30391275731876,1),
  (487070939,123126331645376,0), (487221599,104389372003976,1), (490166759,26943433909451,0), (506462339,14013420488126,1), (520506000,14856641759077,0), (533148599,71633661516476,1),
  (536155200,4678108018702,1), (543469500,108210416648452,0), (544443120,117355210206352,1), (558778500,2300286072202,1), (559118700,98031882908077,1), (565691159,59953911034076,0),
  (571377240,54327677288002,1), (578691540,31750500540877,1), (582715620,104798854519477,1), (588110339,25841871497501,1), (595254539,85202497947626,1), (605494559,48380226661826,1),
  (606066300,67496281686952,1), (628458059,32002371418076,0), (634037339,119195646386876,1), (634581659,10820345302826,1), (635663700,72919171534327,0), (641181539,52446787460126,0),
  (655576740,102369386003002,1), (658627200,40163461046827,0), (664145039,36068932216376,0), (670885740,122568740803627,0), (687108539,19691076972626,0), (690170339,9100063915001,0),
  (693742439,101835119828501,0), (696899700,27607105359952,1), (703472159,87796264948451,0), (705187620,14174722170727,0), (710154540,75095490979627,0), (711855659,37778814965951,1),
  (716705939,85457264584751,0), (716856599,66720304943351,0), (722085840,90637988950627,1), (725891339,53684225411876,0), (742765259,99005996981951,0), (743847300,123180989515702,1),
  (745049340,57882278463127,0), (748427040,62539135292752,0), (757782659,5023104478451,0), (759060839,86075983560626,0), (760857300,117600386988202,1), (766810800,90425279028202,1),
  (782119800,110624633828827,1), (788692259,66250286494451,0), (800672040,9367431707752,0), (804987839,53320273073126,1), (808559939,19945843609751,0), (816321240,125298383344252,1),
  (831674099,110940514101476,0), (838944540,122920561397752,1), (845056800,39532610326327,1), (867521340,93367631491252,0), (870816539,14777720399501,0), (921148187,46430553607406,0),
  (926983559,71309224003076,0), (927555300,113354276369452,1), (932562839,32393013595001,1), (939707039,91753640045126,1), (941490659,109747905326,1), (946340939,47788197524126,0),
  (949947059,54931368759326,0), (954102240,54873605796127,1), (964467000,96199989469702,1), (965440620,105344783027602,0), (969455099,12673382638976,0), (978489839,125746788484376,1),
  (982837800,95217318155077,1), (985634039,58997929557626,1), (988404120,72589072540102,0), (992267939,15032487036626,1), (993371040,7400355972127,0), (995874059,22175658271826,1),
  (1001997659,993632156576,0), (1008680040,27599710772752,0), (1010381159,77085667550951,0), (1011659339,32029061256251,0), (1021110300,82660962468202,1), (1027063800,55485854508202,0),
  (1028265840,116296628832502,1), (1033344659,60707812307201,0), (1041290759,12203364190076,0), (1043574840,10386498256252,0), (1056661200,60908744355577,0), (1061309099,73271447040851,0),
  (1063975500,38331567608452,0), (1064254259,121934994323201,0), (1065336300,42929498821327,1), (1070888159,77969551802201,0), (1084121939,75630551438501,0), (1084272599,56893591797101,0),
  (1086939000,5575857120952,0), (1099197540,87981136877752,1), (1102588200,121506808757452,0), (1108188540,95840774288377,0), (1110181259,89179283835701,0), (1114846740,77802603137377,0),
  (1123415039,86840283472001,0), (1126185120,2164294991977,0), (1130048939,42874840951001,0), (1131152040,63085063800877,0), (1137470040,75424781190877,1), (1153163099,7760026065851,0),
  (1154115540,30329353313377,0), (1162197839,120833431911251,1), (1179071759,40045718104451,0), (1185705659,122189760960326,0), (1186447500,73816920636577,1), (1187808300,78414851849452,1),
  (1201756500,94016275437202,0), (1210384620,50206003706977,1), (1215269039,21328862497001,1), (1217405700,83837741696827,0), (1238232539,4951007253251,1), (1240016159,39416600490326,0),
  (1254596159,73056195229076,1), (1262979659,23038745246576,0), (1266054300,27522183147577,0), (1268933040,118769771629627,1), (1271620620,4893937532602,1), (1277015339,38944155692501,1),
  (1277559659,56678339985326,1), (1288518840,81357204312502,1), (1290944099,35602379980226,0), (1291896540,86014061142127,0), (1307123039,81926926898876,0), (1308906659,116392520135951,0),
  (1313756939,37961484377876,1), (1324228500,3392143088452,1), (1325589300,7990074301327,1), (1336720439,21583629134126,0), (1336827240,55419534304252,0), (1336871099,2846669492726,0),
  (1339877700,119323094724952,0), (1354833659,83636809648451,1), (1359450540,53041712357752,0), (1362501000,116945272778452,1), (1362841200,86567384237452,0), (1376013539,32793361167626,1),
  (1377797159,67258954404701,1), (1378150200,106766739038077,1), (1379075339,22202348110001,1), (1382647439,114937404023501,1), (1382798099,96200444382101,1), (1385743259,18754506287576,0),
  (1386438120,93334355848852,1), (1405761599,79822589138351,1), (1408706759,2376651043826,1), (1414368540,121499414170252,1), (1421940539,37650680126,1), (1447965839,99178267755626,1),
  (1448061300,43475427329452,0), (1481922540,88527065385877,1), (1483686839,17652943875626,1), (1486333800,30919071642577,0), (1490831039,77013570325751,1), (1501071059,40191299039951,1),
  (1507936500,119674915319077,1), (1508910120,2710223500102,0), (1513877040,63630992309002,1), (1520195040,75970709699002,0), (1520428439,16670272561001,0), (1526307300,118692244004452,1),
  (1530158159,2631417680951,0), (1531873620,96063998389477,0), (1543158540,43214999211502,1), (1548771840,46417779792502,0), (1561505159,62345597831576,0), (1562783339,17288991536876,0),
  (1566355439,110024047450376,1), (1570533300,78960780357577,1), (1584468659,45967742587826,1), (1584821700,64184315404327,1), (1587044340,33861424105627,0), (1598504339,61873153033751,0),
  (1599048659,79607337326576,0), (1600130700,84383670204952,0), (1607445000,61806493457827,1), (1608710339,110642766426251,1), (1608805800,66404424670702,1), (1615888559,84411508198076,1),
  (1620043740,113833884673627,0), (1631382120,38195576528227,0), (1631673839,94264911182501,1), (1642667040,111456062727127,1), (1654637339,77887055938751,1), (1658209439,44512626475376,1),
  (1658360099,25775666833976,0), (1661305259,74439214116326,1), (1664088300,48267466456327,0), (1669654620,25639220841352,0), (1676322659,106565806989701,1), (1681323599,9397811590226,1),
  (1700564339,45131345451251,0), (1722602700,119869023233077,1), (1727250599,102751586479601,0), (1729917000,97291846485952,0), (1736285339,89715506948126,0), (1745566200,87113312745577,0),
  (1753159259,8927793141326,1), (1753669559,112253862112451,0), (1757824740,43409107125502,0), (1759793159,91071835997201,1), (1760875200,107312667546202,0), (1766393039,6588792777626,0),
  (1768189500,84735490799077,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 190861065796, [
  (2561220,5020335290371,1), (17738881,83863692928817,1), (21442320,6403354177621,1), (24129900,54544543198546,0), (24259381,47326922033192,1), (25524720,47602758924121,1),
  (30212881,41382367166942,1), (33047881,14530772396942,1), (44405820,48985777811371,1), (45521881,98158932011942,0), (64399860,82618786745896,0), (64443600,20005466251171,1),
  (67369320,91568201445121,1), (70186381,91547131191317,1), (71451720,6658120814746,1), (76139881,85602576325067,1), (85495381,22214210659442,0), (87407100,62587889884921,1),
  (90332820,8041139701996,1), (91448881,16269655793192,0), (93020400,56182328722921,0), (100804381,78990775504442,0), (105340381,86472018023192,1), (110326860,41674148636521,0),
  (115983900,98764752356671,1), (117378720,91822968082246,1), (120649381,17139097491317,1), (120770881,19591443011942,1), (127074420,507326289871,0), (133334100,21643251775546,0),
  (136079881,76368007856942,0), (136259820,93205986969496,1), (140342220,8295906339121,1), (142478881,37378891440692,1), (150037920,43089749923621,1), (152239381,24201505969442,1),
  (152589420,5784635201746,1), (156253860,729510527146,1), (156297600,64225675409296,1), (167548381,80978070814442,1), (179261100,106808099043046,1), (188405881,81599100598817,1),
  (190957381,6988871155067,1), (197315881,51255296483192,0), (198516420,90949482469246,1), (206266381,63765436000067,0), (212624881,108031861328192,0), (219023881,69042744911942,1),
  (225188100,65863460933671,1), (241891920,87309959081746,1), (248107860,44949719685271,0), (253764900,102040323405421,0), (267406920,92587267993621,1), (271071360,87532143319021,0),
  (272888881,63300385789442,1), (284512381,3652641383192,1), (294034860,4005081575896,0), (301086720,54153901021621,1), (303506881,50744030102567,1), (308609881,27633056591942,0),
  (313333920,51642629884246,1), (315130381,117205771073192,1), (316998360,46587505209646,1), (330439381,47872850541317,1), (339227881,15076700905067,0), (339961860,89169928843396,1),
  (345748381,104649415386317,0), (359260920,10697991774871,1), (361057381,35316494854442,1), (369845881,2520345218192,0), (406984381,79536704012567,1), (422293381,10203783480692,0),
  (437602381,66980348325692,0), (442259881,76913936365067,1), (451114920,54918200932996,0), (459270000,95182421479546,0), (463967881,94701384793817,0), (479276881,25368464261942,0),
  (488065381,118681800002567,0), (488186881,121134145523192,1), (489037381,12191078790692,1), (494585881,82145029106942,0), (505197000,54237783370171,1), (519655381,125744208480692,0),
  (527755381,121087929353192,1), (528160500,96820207003921,0), (534113881,39244869304442,1), (534964381,56411287948817,1), (540512881,255752888192,0), (543064381,51755008821317,1),
  (548450881,76402669984442,1), (551124000,13293145260796,0), (573682381,39198653134442,1), (595529820,62088062006371,0), (611859420,100776195615496,1), (615523860,95721070940896,0),
  (642978000,57513354418921,1), (645407881,15622629413192,0), (657786420,59831557506121,1), (660716881,72399194258192,1), (665941500,100095778052671,1), (667237381,35862423362567,0),
  (676025881,3066273726317,0), (685989000,113250055438921,1), (688905000,16568716309546,0), (701161920,56192034118621,1), (713034900,70922398442296,0), (713164381,80082632520692,0),
  (714429720,63980614167871,1), (731916000,72305417329546,1), (733310820,65363633055121,1), (747088920,15247396009246,1), (755122381,86229383130692,1), (756274320,107946056688871,1),
  (758961900,29977760332921,0), (759091381,124302841678817,1), (763627381,5674598820692,1), (763748881,8126944341317,0), (766745881,26581638724442,1), (776312100,78965745128671,0),
  (779237820,24418994945746,1), (780759000,60788925467671,1), (782054881,83358203569442,0), (785456881,25914392770067,0), (794245381,119227728510692,1), (800806500,73943202853921,0),
  (803722500,103371349101421,1), (809554381,49894807978817,1), (812672881,70801847882567,0), (816074881,13358037083192,0), (818626381,64857293016317,1), (824984881,109123718344442,1),
  (825164820,109583842213246,1), (833935381,121633857861317,1), (838942920,59467605167371,1), (846692881,801681396317,1), (846733500,32998564744546,0), (849244381,52300937329442,0),
  (852210720,67256185216621,1), (855602881,96567362657567,1), (856453381,113733781301942,0), (861906420,102050028801121,0), (872613000,105009134625796,0), (875174220,109838608850371,0),
  (877310881,114354811086317,1), (879862381,39744581642567,1), (892660500,118163412012046,0), (894055320,111221627737621,0), (918540000,64064496516421,0), (919706400,75835755015421,0),
  (944064720,111476394374746,0), (951587881,16168557921317,0), (967028220,27949332631621,1), (988726381,93184916715692,0), (1001888881,22563720445067,1), (1007478000,78856559427046,0),
  (1008872820,71914775152621,1), (1011560400,120055964173546,1), (1019344381,80628561028817,1), (1022650920,21798538106746,0), (1028866860,105547784087146,1), (1028910600,42934463592421,1),
  (1030684381,99331667325692,1), (1031836320,114497198786371,0), (1032506881,10007364758192,1), (1034523900,36528902430421,1), (1034653381,11295640496942,0), (1045993381,29998746793817,0),
  (1049962381,68072205341942,0), (1051830360,22020722344021,1), (1053405000,37911921317671,0), (1054498381,75553447860692,0), (1054799820,30970137043246,1), (1057487400,79111326064171,0),
  (1058882220,72169541789746,1), (1061302381,86775311638817,0), (1074793860,64603145977771,1), (1081845720,114751965423496,1), (1085116381,62997092173817,0), (1085237881,65449437694442,0),
  (1088234881,83904132077567,1), (1097801100,44572249116796,1), (1099332000,123076768585171,1), (1106945881,83236886123192,1), (1107229381,4886035420067,1), (1114504920,66018747264871,0),
  (1115855881,52893082007567,0), (1118852881,71347776390692,0), (1120720860,23658507868396,1), (1122254881,13903965591317,0), (1126377900,80749111588546,0), (1131043381,107217301331942,0),
  (1143684360,66240931502146,1), (1146473881,40336726320692,0), (1146653820,75190346201371,1), (1150736220,116389750947871,0), (1155424381,52846865837567,1), (1160431920,25074109155496,0),
  (1161782881,97113291165692,1), (1162983420,113878479810496,0), (1164779881,115567985548817,1), (1173699720,32862689204746,0), (1183490881,114900739594442,0), (1186042381,40290510150692,0),
  (1189655100,88792458274921,1), (1192580820,34245708091996,0), (1206358920,110238956422996,0), (1208910420,72933841701121,1), (1216660381,27734154463817,0), (1218231900,124969320746671,0),
  (1252285920,69294318313621,0), (1262141881,104998925171942,1), (1277450881,35666004640067,0), (1277800920,74571627225496,0), (1281465360,69516502550896,0), (1292759881,92442569485067,0),
  (1300764420,117154050859246,0), (1303694881,60934695587567,1), (1311480720,36138260253496,1), (1319003881,117711260432567,1), (1323377881,79886213798192,1), (1331883000,73891209662671,0),
  (1334312881,48378339900692,0), (1337836381,119496359998817,0), (1338686881,10553293266317,0), (1340833381,11841569005067,1), (1351930500,87045487048921,1), (1353995881,67329858111317,1),
  (1356142381,68618133850067,1), (1369654920,118791836383621,1), (1373319360,113736711709021,0), (1377810000,32946571553296,0), (1386760381,56061778163192,1), (1391296381,63543020681942,1),
  (1402069381,112838343008192,0), (1409723881,15117140053817,1), (1418512381,108430475794442,0), (1419246360,72792073599646,0), (1421914381,50986664995067,1), (1428718381,62208528773192,0),
  (1438545420,120429621907996,0), (1443743881,71226458944442,0), (1445179320,124323911932621,0), (1446700500,34584357077671,0), (1452532381,38430309308192,1), (1461508920,36902560164871,1),
  (1474361881,58670103257567,0), (1479748381,83317764420692,1), (1484472420,79484983798621,1), (1486268881,46780993525067,0), (1492627500,119749204345171,1), (1518152220,41051616826621,0),
  (1520288881,102890312415692,0), (1522840381,28280082971942,0), (1535638500,49376419988296,1), (1538149381,85056647816942,1), (1558602000,91958843622046,0), (1559996820,85017059347621,1),
  (1561518000,121386989869546,1), (1562684400,7048762991671,0), (1567349881,85926089515067,0), (1576326420,123705192956746,0), (1583630881,36211933148192,1), (1589179381,106165883464442,0),
  (1598089381,75822079348817,1), (1598939881,92988497993192,1), (1602998100,98619171421171,0), (1605923820,44072421238246,0), (1607445000,80442351760171,1), (1610006220,85271825984746,0),
  (1613398381,6489158816942,1), (1614248881,23655577461317,0), (1619797381,93609527777567,0), (1622253420,82760554847371,1), (1628707381,63265723661942,1), (1648925100,57674533311796,1),
  (1650456000,10069567403296,0), (1659325381,50709367975067,0), (1665628920,79121031459871,1), (1665724381,11720251558817,1), (1676335500,82080137284546,0), (1678896720,86909611509121,0),
  (1681033381,68496816403817,0), (1694852100,16729895202421,0), (1704280381,75310812968192,0), (1719346500,11707352927671,0), (1719589381,5977892436317,0), (1720741320,4765568653246,1),
  (1724823720,45964973399746,0), (1734898381,62754457281317,0), (1742310000,54289776561421,0), (1743704820,47347992286996,1), (1747787220,88547397033496,1), (1750207381,119531022126317,0),
  (1757482920,123341240617996,1), (1761830881,59883277720067,1), (1768189500,190861065796,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 129614406447233, [
  (604800,14624339004983,0), (2040239,21788346129904,0), (4043639,34804360140904,1), (5103000,141988785964733,1), (5367600,121456482172733,1), (7561559,209872803991204,1),
  (8505000,150238372309733,0), (8919839,151879739687029,1), (12246239,34162725647404,1), (12831840,111677666951558,1), (13128959,147807761326579,1), (15723839,160129326032029,0),
  (18029639,184098957467779,1), (22113000,183236717689733,0), (23334840,84211782255308,1), (25401600,64167688110233,1), (26439840,144676012331558,1), (28437840,96586161772808,0),
  (30504600,76542067627733,1), (30957239,56849088096154,1), (31259639,67802705520904,0), (33470640,177605611158683,1), (34340040,42083239924433,0), (34944840,165299978194058,0),
  (39009600,97166033490233,1), (39443040,54457619441933,1), (40047840,177674357711558,0), (44112600,109540413007733,0), (44640839,195190067998279,1), (46608959,135466118262829,0),
  (47514600,117789999352733,0), (47948040,75081585304433,0), (48309959,137528514849079,1), (48552840,198298323574058,0), (50550840,150208473015308,0), (51444839,203439654343279,1),
  (53051040,87455964821933,1), (53952840,158458059360308,0), (55451639,229471682365279,1), (56774639,98738654314654,0), (60292559,35600292453079,0), (61081920,142925921514083,1),
  (61556040,108079930684433,1), (61650839,215814033860779,0), (63541800,167241686387483,0), (64977239,98097019821154,0), (65859959,211742055500329,0), (66184920,155300301031583,0),
  (66678239,100159416407404,0), (67560959,213804452086579,1), (69586920,163549887376583,1), (70061040,128703896546933,1), (72046800,187865652249983,1), (75302399,113086169021179,0),
  (76545000,77023293497858,1), (77149800,200240031767483,0), (79003559,58286654901829,1), (80361839,293590597654,0), (81912600,68865369223358,1), (81987239,118720985683654,0),
  (82667639,24263222033404,0), (83990639,131736999694654,0), (85050000,97647259360358,1), (85508399,125460548538679,0), (85691639,133799396280904,0), (90153000,110021638877858,1),
  (90417600,89489335085858,1), (95670839,18855159873904,0), (97371839,20917556460154,0), (97881840,79710519864683,0), (98658000,130645604740358,1), (98886359,182969986299454,1),
  (99262800,15655537298108,1), (99879840,31620669305933,0), (101580959,16845578099704,0), (102664800,23905123643108,0), (104219399,148146910987429,1), (106219559,91285000281829,1),
  (107163000,151269570602858,1), (107767800,36279503160608,0), (108182639,55199170827154,1), (109128600,134862059983358,1), (111489840,112708865244683,1), (112530600,143111646328358,1),
  (114381839,41541522322654,1), (114724559,101596983213079,0), (114891840,120958451589683,0), (115554600,44574920540858,0), (115668000,171893536465358,1), (116082839,43603918908904,1),
  (117633600,155486025845858,1), (118050959,222086774885329,0), (119390040,10116092837558,1), (119711639,175047328005904,0), (119994840,133332831107183,0), (120291959,39531940548454,0),
  (120771000,184267915982858,1), (121229399,168770876849929,0), (121992840,85242980548433,1), (124059600,65198886403358,1), (124493040,22490472355058,0), (125192639,75823136689654,1),
  (128256959,234461154402829,1), (128499840,153956796969683,1), (129276000,204891881845358,0), (134607359,226280314610704,1), (135398639,88197516207154,1), (135530640,186886395796808,0),
  (135600840,118241325928433,1), (136419239,184717676443654,0), (137301959,60155906410954,0), (137626920,90334808564708,1), (138239399,189394842712429,0), (138422639,197733690454654,1),
  (139002840,126490912273433,0), (139940399,191457239298679,1), (140633640,199260775314308,0), (144035640,207510361659308,1), (144105840,138865291790933,0), (145266959,16878314553454,0),
  (149138640,219884741176808,1), (151275600,131195577163358,0), (151617359,8697474761329,1), (153318359,10759871347579,0), (153429239,205341642306154,0), (153771959,27190297484704,1),
  (154109639,110883878655904,1), (154636920,131582740289708,1), (155111040,96736749460058,0), (156950399,212081205161179,1), (158950559,155219294455579,0), (160308839,97226230151404,0),
  (161115840,180113223515933,1), (161595000,45056146410983,0), (163616040,117360715322558,1), (167112839,105475816496404,0), (168244920,164581085669708,0), (168285600,172443508888358,1),
  (168813839,107538213082654,0), (170704800,188896850543108,0), (171119639,131507844518404,0), (172140239,228028004754904,0), (173022959,103466234722204,1), (173347920,176955465187208,0),
  (174143639,2837213054029,0), (178605000,86304078135983,0), (179756640,55924212569933,0), (180534359,43758216727579,0), (180570600,69896567516483,1), (183708000,98678457653483,0),
  (187110000,106928043998483,0), (187338359,52007803072579,0), (187714800,230144782268108,1), (188129639,152131810380904,1), (189150239,10445164905529,0), (189830639,154194206967154,0),
  (191153639,23461178916529,1), (192671399,17184727760554,0), (192817800,4312356073733,0), (196029839,140536558462654,1), (197997959,80812608727204,0), (199356239,22819544423029,0),
  (199698959,82875005313454,0), (200238959,136464580102204,1), (200718000,139926389378483,1), (201322800,24936321936233,0), (201359639,35835558434029,0), (201939959,138526976688454,0),
  (202683600,123518878758983,1), (205044840,101365684020308,0), (207042840,53275833461558,0), (208743959,146776563033454,0), (209827800,45560287798733,0), (209864639,46147541365279,1),
  (211188600,144142844621483,0), (211681559,219153588629329,0), (213039839,161160524325154,0), (215547840,73899799324058,1), (216708959,103498971175954,0), (217614600,53855705178983,1),
  (218949959,159150942550954,1), (220580640,154919248709933,1), (222676920,58367661477833,1), (222831000,193548700620983,1), (223059359,95318131383829,1), (223850639,195442138692154,0),
  (224052840,94523765186558,1), (225551639,197504535278404,1), (226553040,31771256993183,1), (227157840,154987995262808,1), (231181920,78991627340333,0), (231656040,44145636510683,1),
  (235077239,66129872734279,0), (237660840,127522110566558,1), (239727600,107478016421483,1), (240765840,187986340642808,1), (241770359,118004493832579,0), (242561639,218128501140904,1),
  (244830600,119852395938983,1), (245402399,81119021934304,0), (247402559,24257111228704,1), (247796640,220915939469933,0), (249103559,26319507814954,0), (251268840,160520455946558,1),
  (252087239,86753838596779,1), (252429959,146809299487204,1), (253788239,88816235183029,0), (256301640,3333099620558,0), (258780359,138628459695079,1), (259773840,181144421809058,0),
  (261799920,153237904445333,0), (264259800,177553669318733,0), (264876959,214835650379704,0), (266902920,165612283962833,0), (267471839,227157215085154,1), (268278840,201768387671558,1),
  (270798239,109440201045529,1), (272801639,122456215056529,0), (274275839,235406801430154,1), (275407920,186236249825333,0), (281123399,124429350245554,0), (281269800,218801601043733,0),
  (283123559,67567439539954,0), (286372800,231175980561233,1), (288150959,190119627798454,1), (290391959,7564793461579,1), (291135600,99801318017108,1), (291329399,136803729763054,1),
  (291475800,5343554366858,0), (294273000,128583208154108,0), (298133399,145053316108054,1), (300597959,19939172979079,1), (301491839,30198341098279,1), (304479000,153331967189108,1),
  (304707359,194313167523829,1), (305160959,210743593660954,1), (306821639,163704146781529,1), (307401959,28188759324079,0), (308485800,46591486091858,0), (308522639,165766543367779,1),
  (309846600,145174042914608,0), (312040559,102628181506204,0), (314205840,74930997617183,1), (317607959,40563138841579,0), (318351600,165798008777108,0), (318844559,110877767851204,1),
  (319238640,155950447003058,0), (323418359,216999529972579,0), (324777600,75510869334608,0), (325230239,175436891805529,0), (325349399,178051661488054,1), (325532639,186390509230279,1),
  (326856600,186421974639608,1), (327050399,180114058074304,0), (329839920,80022825633458,1), (329880600,87885248852108,0), (333854399,188363644419304,1), (336248640,197198378728058,1),
  (336318959,63249501290329,1), (338344920,100646791495958,0), (338385600,108509214714608,1), (338819040,65800800666308,1), (339720840,136802895204683,0), (341351640,209572758245558,0),
  (342240239,196060857668029,0), (342542639,207014475092779,1), (342825840,197267125280933,1), (346849920,121270757358458,1), (346890600,129133180577108,0), (349856640,230196724108058,0),
  (351993600,141507560094608,1), (352446239,208435237185529,1), (355354920,141894723220958,1), (355923839,96195031858279,0), (357438359,20040655985704,0), (358229639,120164663294029,1),
  (359250239,216684823530529,1), (360498600,162131525957108,0), (361070399,221361989799304,0), (362313000,55368129342233,0), (362771399,223424386385554,1), (362917800,178584867611858,0),
  (364771559,166562475679954,0), (366129839,108569411375779,0), (366319800,186834453956858,1), (368097959,48845461640329,1), (368962920,174893068600958,0), (369456239,229059203048029,0),
  (370338959,104497433015329,1), (371422800,199208833474358,0), (372039959,106559829601579,1), (372933839,116818997720779,0), (376149359,42727018434454,0), (378263639,12117997692154,0),
  (379964639,14180394278404,0), (386808959,71531824089079,0), (388167239,13538759784904,1), (388432800,2249959487483,0), (389793600,100832516310233,0), (392931000,129614406447233,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1, [
  (21189719,67666041230288,1), (26270039,2062732253594513,1), (49941479,1560847062236963,1), (55890119,391256065612913,1), (82062839,2036539816949138,1), (108864119,639038284046663,0),
  (111177479,1375231369474463,1), (112680839,1943731970567888,0), (163012487,1711888154140028,1), (213344135,1863306523491368,0), (263675783,772115972307908,0), (314007431,803937685027523,0),
  (364339079,847340220564338,0), (414670727,1491185170338728,1), (465002375,1415778509758568,1), (515334023,342428292086108,0), (565665671,578628682183598,0), (570447479,2126974925162588,0),
  (571270439,839524838289638,0), (571950839,551614274849138,0), (572313719,540986057774663,1), (577394039,392191018732013,1), (601065479,2034167078781338,1), (602931719,448178211393413,0),
  (607694519,576665518716788,0), (629370119,1205166146972288,1), (631683479,1941359232400088,1), (633549719,355370365012163,0), (635228039,1646128143172013,0), (638312519,483857672335538,0),
  (638630039,206575325969513,0), (659988119,1112358300591038,0), (663124439,561101299145888,1), (663804839,273190735705388,1), (665846039,1553320296790763,1), (668250119,678960389394788,0),
  (690606119,1019550454209788,0), (692919479,1755743539637588,1), (693742439,468293452764638,1), (698868119,586152543013538,0), (723537479,1662935693256338,1), (724360439,375485606383388,0),
  (725040839,87575042942888,1), (725403719,76946825868413,0), (727082039,1367704604028263,1), (730484039,2072013038232638,1), (751842119,833934761447288,0), (754155479,1570127846875088,0),
  (804487127,663261627767603,1), (854818775,334554071839943,1), (905150423,1491788278986233,0), (955482071,1238380543827473,0), (1005813719,1971036018489038,1), (1056145367,1939858565583803,0),
  (1106477015,1384325979724643,0), (1156808663,415539268975058,1), (1207140311,366510211194173,1), (1211112119,1585678317135413,0), (1213425479,178010151156338,0), (1214248439,1034421315690263,0),
  (1214928839,746510752249763,0), (1216970039,2026640313335138,0), (1220372039,587087496132638,0), (1241730119,1492870470754163,1), (1244043479,85202304775088,1), (1244866439,941613469309013,0),
  (1245546839,653702905868513,1), (1247588039,1933832466953888,1), (1249992119,1059472559557913,1), (1274661479,2136255709800713,0), (1276164839,560895059487263,1), (1278206039,1841024620572638,1),
  (1311228119,873856866795413,0), (1336720439,663189930165263,0), (1339442039,1655408927810138,1), (1364202119,1121639085229163,0), (1367338439,570382083784013,0), (1368018839,282471520343513,1),
  (1368381719,271843303269038,1), (1372464119,688241174032913,0), (1373144519,400330610592413,0), (1394820119,1028831238847913,0), (1397956439,477574237402763,0), (1448288087,700488868243028,1),
  (1498619735,1501562162263118,1), (1548951383,1644715967950283,1), (1599283031,377227831332398,0), (1649614679,95802904534838,1), (1699946327,1194406301577353,0), (1750277975,1768654565665943,0),
  (1800609623,1929648704864108,1), (1850941271,866539245624098,1), (1854090119,1780574794536038,1), (1857226439,1229317793090888,1), (1857906839,941407229650388,1), (1887021479,280098782175713,1),
  (1890566039,2128728944354513,1), (1917639479,187290935794463,1), (1919142839,755791536887888,0), (1919505719,745163319813413,1), (1923588119,1161561190577288,1), (1924268519,873650627136788,1),
  (1924586039,596368280770763,0), (1945944119,1502151255392288,1), (1949080439,950894253947138,0), (1950123719,652355473432163,0), (1951802039,1943113251592013,0), (1954206119,1068753344196038,1),
  (1980378839,570175844125388,0), (1980741719,559547627050913,1), (1984824119,975945497814788,1), (1985504519,688034934374288,0), (1985822039,410752588008263,1), (2011359719,466739780669663,0),
  (2013038039,1757497558829513,1), (2016122519,595227087993038,1), (2037798119,1223727716248538,0), (2040934439,672470714803388,0), (2041614839,384560151362888,1), (2091946487,1322095199338778,1),
  (2142278135,693927659087618,1), (2192609783,1551701881910408,0), (2242941431,998834162428148,1), (2293273079,1432029652766213,1), (2343604727,1101392215537478,1), (2393936375,246399645354818,1),
  (2444268023,1122014201688608,0), (2494599671,773525159584223,1), (2497068119,1975471271936663,1), (2500204439,1424214270491513,1), (2500884839,1136303707051013,1), (2506010519,1254162797299913,1),
  (2506328039,976880450933888,1), (2531502839,1043495860669763,0), (2535948119,1449265514359163,0), (2560617479,382187413195088,0), (2561440439,1238598577729013,1), (2567246519,1068547104537413,0),
  (2567564039,791264758171388,1), (2592058439,1145790731347763,0), (2593101719,847251950832788,1), (2598182039,698456911790138,0), (2619540119,1604239886411663,0), (2621853479,196571720432588,0),
  (2622676439,1052982884966513,1), (2625398039,2045201882611388,0), (2628800039,605649065408888,1), (2652471479,103763874051338,1), (2653974839,672264475144763,1), (2654337719,661636258070288,1),
  (2656016039,1952394036230138,1), (2659100519,790123565393663,0), (2659418039,512841219027638,0), (2680776119,1418624193649163,1), (2731107767,1863040217852678,1), (2781439415,157064221627268,0),
  (2831771063,326822943277058,1), (2882102711,255318587025548,1), (2932434359,390291530991863,1), (2982766007,1710396321397628,0), (3033097655,1921456546647593,0), (3083429303,2109055601808383,1),
  (3133760951,98068671527873,1), (3140046119,26506497930413,0), (3144225719,1320571967377163,1), (3174480839,1238392338070388,0), (3176522039,374660647748888,0), (3179606519,1356251428319288,0),
  (3201282119,1984752056574788,0), (3204418439,1433495055129638,1), (3207140039,281852801367638,0), (3235036439,1340687208748388,0), (3235716839,1052776645307888,1), (3240162119,1458546298997288,0),
  (3240842519,1170635735556788,0), (3262518119,1799136363812288,1), (3268376039,96237108605138,1), (3270780119,1365738452616038,1), (3293136119,1706328517431038,0), (3295449479,298660351451963,1),
  (3296272439,1155071515985888,0), (3298994039,3429262223888,0), (3301398119,1272930606234788,1), (3302078519,985020042794288,0), (3326890439,1062263669604638,1), (3327570839,774353106164138,0),
  (3377902487,347612812335653,1), (3428234135,2058203000891993,1), (3465351839,356717797448513,0), (3469797119,762487451137913,1), (3470795039,197294541331388,1), (3495289439,551820514507763,1),
  (3498011039,1544039512152638,0), (3501413039,104486694950138,0), (3526587839,171102104686013,1), (3528629039,1451231665771388,1), (3531713519,288961194934913,1), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 74592600792056, [
  (2721600,161625736731806,0), (28055160,1221876323101781,0), (30618000,2125646005817681,1), (42042359,1976431232430328,1), (53327279,1169162068078678,0), (54166439,712121235255103,0),
  (61236000,2032838159436431,0), (63957600,2119871295376181,1), (69135239,1308772567657228,1), (78246000,1504864633356431,0), (89291160,1036260630339281,1), (94915800,1501977278135681,0),
  (97213079,1602884070167053,0), (103278359,1883623386049078,1), (114563279,1076354221697428,1), (139482000,1319248940593931,1), (154172279,1339604414528053,0), (155811600,1841447756232431,0),
  (158449079,1510076223785803,1), (164514359,1790815539667828,1), (186429600,1748639909851181,0), (186769800,1223553738991931,0), (200718000,1133633247831431,0), (217387800,1130745892610681,1),
  (219685079,1417268377404553,0), (237874439,433697696111353,1), (241059359,602875105987828,1), (244325160,1246919710220531,1), (248005800,1037938046229431,0), (252344279,1939467193043053,0),
  (253183439,1482426360219478,0), (274943160,1154111863839281,0), (299110439,340889849730103,0), (305561160,1061304017458031,0), (320967360,1477407260138156,0), (363531359,417259413225328,1),
  (366797160,875688324695531,1), (375655439,1296810667456978,1), (403393079,1138844838260803,1), (424767359,324451566844078,1), (475099007,1740310326442543,0), (482319479,971584475115928,1),
  (498127439,1111194974694478,1), (543224880,407606795480231,0), (543555479,878776628734678,1), (573842880,314798949098981,0), (602410079,1909149963225178,1), (620599439,925579281931978,0),
  (621620039,137950025643103,1), (640074960,2034666817742906,1), (640415160,1509580646883656,0), (645699600,356522214132431,0), (666186239,1475826691143478,1), (671033160,1416772800502406,1),
  (682856039,45142179261853,0), (701651160,1323964954121156,0), (724882079,1723534270462678,0), (737553600,78098674988681,1), (737893800,1696873755536306,0), (742572479,1649081753699053,1),
  (744092039,2096195584287478,1), (768511800,1604065909155056,1), (798789600,2036344233633056,0), (807029039,2119913145029353,1), (813078000,1421337571613306,0), (826067160,1627431880383656,1),
  (843696000,1328529725232056,0), (849894239,1197403151999728,0), (856685160,1534624034002406,1), (860365800,1325642370011306,0), (865044479,1463466060936553,0), (866564039,1910579891524978,0),
  (868265039,2027105298648103,0), (872091360,1950727276682531,1), (872613000,1717291481740181,1), (873695279,1321042845251803,0), (890983800,1232834523630056,1), (902709360,1857919430301281,1),
  (903231000,1624483635358931,0), (911130239,1104595305618478,0), (921601800,1140026677248806,1), (933327360,1765111583920031,1), (934931279,1228234998870553,1), (963945360,1672303737538781,1),
  (964467000,1438867942596431,0), (972366239,1011787459237228,1), (979157160,1163392648477406,1), (987675239,2060516123345353,0), (990737039,1841489605885603,0), (996167279,1135427152489303,1),
  (1004345039,629831611463728,1), (1009775160,1070584802096156,0), (1048752479,1185042521792803,0), (1065581039,537023765082478,0), (1072712279,2091347970216178,1), (1083054359,398697843949078,1),
  (1110147239,1874900430582853,0), (1118639279,949811459726803,1), (1144290359,305889997567828,0), (1171383239,1782092584201603,0), (1188053039,351408072319978,0), (1191198960,364125582880406,0),
  (1205526359,213082151186578,1), (1216811279,1549674238241803,0), (1216820880,509695426499606,0), (1217650439,1092633405418228,1), (1232619239,1689284737820353,1), (1249289039,258600225938728,1),
  (1250990039,375125633061853,0), (1252434960,178509890117906,0), (1252775160,1797284970665531,0), (1278056880,324079733737106,0), (1283052960,85702043736656,1), (1288677600,551418691533056,1),
  (1308674880,231271887355856,0), (1317656279,1720116584691178,1), (1319295600,458610845151806,1), (1339283279,1364058545479303,1), (1349913600,365802998770556,0), (1364202000,1894657588157681,0),
  (1373462039,189509940299353,1), (1380871800,1891770232936931,1), (1394820000,1801849741776431,1), (1401358439,814209866274478,1), (1440128279,1534500891928678,1), (1441767600,87379459626806,0),
  (1456056000,1616234049013931,0), (1461755279,1178442852716803,0), (1469045160,1822328357784281,0), (1472725800,1613346693793181,0), (1486674000,1523426202632681,1), (1515591000,1912187959140806,0),
  (1523830439,628594173511978,0), (1539139439,1677322837620103,0), (1545687360,2052815907701906,0), (1560899160,1543904818640531,1), (1564579800,1334923154649431,1), (1576827000,1726572266378306,0),
  (1600375439,1584514991238853,1), (1606923360,1867200214939406,0), (1647323039,1799210475867478,0), (1652753160,1265481279496781,1), (1660772279,1948747977681178,1), (1668681000,1448148727234556,0),
  (1685691000,920175201154556,0), (1689349079,1333741315661428,0), (1704658079,238608728362678,1), (1708559039,1706402629486228,0), (1710723359,519348044244703,0), (1716309000,827367354773306,1),
  (1722008279,1855940131299928,1), (1772339927,949746574439518,0), (1772940960,744637753043531,1), (1783244279,1763132284918678,0), (1833575927,467145773257018,1), (1834176960,559022060281031,0),
  (1845319439,1213283605713853,1), (1895651087,406703803969318,0), (1926030960,280598521137281,0), (1931655600,746315168933681,0), (1951652880,426168364756481,0), (1952142239,1670723168544103,0),
  (1956989160,1806565755303656,0), (1968812039,240038656662478,0), (1987607160,1713757908922406,1), (1992891600,560699476171181,0), (2013219479,795249566991553,1), (2013378239,1577915322162853,1),
  (2018225160,1620950062541156,0), (2023849800,2086666710337556,1), (2037179279,1701555015414928,1), (2054127600,375083783408681,0), (2085085800,1901051017575056,0), (2089764479,1751170384718428,0),
  (2091284039,54422963899978,0), (2092985039,170948371023103,0), (2096811360,382274672839406,0), (2098415279,1608747169033678,0), (2112023160,2017224835184906,1), (2115363600,189468090646181,0),
  (2115703800,1808243171193806,0), (2120042279,1252689129821803,1), (2146321800,1715435324812556,0), (2158569000,2107084436541431,0), (2186624160,1110506907444281,0), (2197086239,1299491783019103,0),
  (2212236479,1565554691955928,0), (2213756039,2012668522544353,0), (2215457039,2129193929667478,1), (2234495160,1645993449659906,1), (2242523880,1688355075541481,0), (2258322239,1206683936637853,1),
  (2292465359,1781534755029703,0), (2295731160,1460377756897406,1), (2303759880,1502739382778981,1), (2309096160,739275521919281,0), (2319558239,1113876090256603,0), (2334708479,1379938999193428,0),
  (2343359279,1237515783508678,0), (2358668279,142383196209928,0), (2359287000,1022263832173931,1), (2364986279,881457744296803,1), (2389905000,929455985792681,1), (2396103239,2069796907983478,0),
  (2399165039,1850770390523728,1), (2404595279,1144707937127428,1), (2414474039,755637803224978,0), (2414937359,1595919062267203,1), (2430246359,500786474968453,1), (2446536960,846726384062906,1),
  (2451141000,743840293030181,1), (2457339239,1976989061602228,0), (2481140279,2100628754854303,0), (2491482359,407978628587203,0), (2503606439,1287529882818853,0), (2507772960,661110691300406,1),
  (2510154360,1273229998099406,1), (2531344079,1129564053622678,1), (2536946039,570022110462478,0), (2564003279,1651762869261178,0), (2564842439,1194722036437603,1), (2569008960,475494998537906,0),
  (2574633600,941211646334306,0), (2579811239,1791373368839728,1), (2598182039,477214264081228,0), (2603612279,1915013062091803,1), (2605251600,848403799953056,1), (2625239279,1558955022879928,0),
  (2626078439,1101914190056353,0), (2641047239,1698565522458478,1), (2659418039,384406417699978,0), (2664848279,1822205215710553,0), (2686475279,1466147176498678,1), (2720654039,291598571318728,1),
  (2727723600,477172414428056,1), (2728063800,2095947494975681,1), (2755001160,68260061178656,1), (2758681800,2003139648594431,1), (2763029880,110621687060231,1), (2791597079,1807061332205803,1),
  (2793647880,17813840678981,1), (2793978479,683880151334053,1), (2798643960,1923297402085406,0), (2809786439,823490650912603,1), (2816237160,2026505619823031,1), (2819917800,1817523955831931,1),
  (2824265880,2068867245704606,1), (2850535800,1724716109450681,1), (2852833079,1714253485824553,1), (2862783000,2116365221179556,0), (2877473160,1840889927060531,1), (2885501880,1883251552942106,0),
  (2886331439,1779411468639478,0), (2908091160,1748082080679281,1), (2914069079,1621445639443303,1), (2916119880,1790443706560856,1), (2921456160,1026979845701156,1), (2924019000,1930749528417056,1),
  (2941029000,1402776002337056,0), (2946737880,1697635860179606,1), (2952074160,934171999319906,0), (2971647000,1309968155955806,0), (2975305079,1528637793062053,1), (2977845239,1188122367361603,0),
  (2994515039,1901299106886853,0), (3002265000,1217160309574556,1), (3008803439,1593795775876978,0), (3018934800,1214272954353806,1), (3055751039,1808491260505603,0), (3061278360,1746550014643781,0),
  (3063501000,1031544616812056,0), (3091896360,1653742168262531,0), (3115467479,1268569583535928,0), (3122514360,1560934321881281,1), (3172846008,475334559075086,0), (3178223039,1622875567743103,0),
  (3192511439,1315372236733228,1), (3214368360,1282510782737531,1), (3237939479,1082953890773428,0), (3238098239,1865619645944728,0), (3248229600,1043300277353681,1), (3260198160,680791847294906,0),
  (3299175479,990146044392178,0), (3309465600,857684584591181,0), (3323135279,1896451492815553,0), (3333477359,203801366548453,1), (3369062279,754914982326178,0), (3378941039,365844848423728,1),
  (3394713359,110993520167203,1), (3401319600,579261045447431,0), (3406007880,305518164460856,0), (3411003960,67140474460406,1), (3421806239,1587196106800978,1), (3436625880,212710318079606,0),
  (3438476039,156511594919353,0), (3441621960,2118193879486031,0), (3444525000,353016139935806,0), (3455949359,18185673785953,0), (3467243880,119902471698356,1), (3468073439,897736928017603,1),
  (3499712039,63703748538103,0), (3503198160,1407492015864281,1), (3505761000,167400447173306,1), (3506843279,1618027953671803,1), (3536379000,74592600792056,1)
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

private def list_0 : List ℕ := [1069553, 1070925, 1071233, 1078793, 1079633, 1080683, 1088453, 1089083]
private def rows_ok_0 : PLift (checkRows orbitTable list_0 [
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,97,17),(18,72,186),(8,245,147),(16,192,158),(20,236,221),(14,7,125),(4,115,101),(3,124,113),(9,7,255),(10,233,203),(19,103,85),(21,264,252),(12,136,36),(11,126,33),(17,113,95),(22,151,90),(24,1,300),(23,0,189),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,20,5),(18,16,148),(8,222,132),(16,224,194),(20,197,184),(15,26,116),(5,75,72),(6,132,129),(9,185,153),(10,172,142),(19,261,253),(21,237,227),(12,113,20),(11,74,275),(17,146,125),(22,87,33),(24,185,182),(23,0,190),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,69,5),(18,85,217),(8,187,105),(16,136,101),(20,38,26),(14,37,10),(4,31,30),(3,123,122),(9,224,192),(10,108,77),(19,52,36),(21,119,106),(12,275,165),(11,190,89),(17,18,0),(22,227,188),(24,75,64),(23,0,191),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,77,17),(18,155,80),(8,103,39),(16,190,173),(20,55,48),(14,30,13),(4,102,12),(3,36,90),(9,73,59),(10,207,190),(19,209,206),(21,250,243),(12,122,59),(11,174,119),(17,174,167),(22,285,250),(24,268,264),(23,0,192),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,62,68),(18,162,91),(8,214,161),(16,167,145),(20,250,246),(14,45,29),(4,63,125),(3,114,21),(9,188,167),(10,0,259),(19,194,181),(21,43,37),(12,44,284),(11,217,148),(17,122,114),(22,16,295),(24,145,141),(23,0,193),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,48,46),(18,169,109),(8,216,165),(16,128,107),(20,137,130),(14,102,87),(4,122,37),(3,88,6),(9,183,162),(10,231,217),(19,61,55),(21,123,112),(12,13,260),(11,172,121),(17,138,127),(22,67,39),(24,79,73),(23,0,194),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,52,106),(18,244,232),(8,8,280),(16,179,174),(20,122,119),(14,140,132),(4,145,124),(3,66,43),(9,200,196),(10,216,210),(19,126,125),(21,273,270),(12,205,189),(11,101,85),(17,58,54),(22,146,139),(24,8,6),(23,0,195),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,44,116),(18,2,240),(8,234,220),(16,159,154),(20,50,46),(14,116,112),(4,1,134),(3,81,67),(9,140,133),(10,136,131),(19,199,196),(21,46,45),(12,78,62),(11,205,187),(17,245,243),(22,180,174),(24,150,148),(23,0,196),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_1 : List ℕ := [1090035, 1098015, 1099583, 1106889, 1108725, 1116803, 1125075, 1125789]
private def rows_ok_1 : PLift (checkRows orbitTable list_1 [
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,97,17),(18,192,186),(8,162,155),(16,205,203),(20,61,58),(15,44,41),(5,110,98),(6,33,22),(9,271,268),(10,31,26),(19,217,215),(21,261,260),(12,239,232),(11,286,278),(17,156,155),(22,93,86),(24,243,242),(23,0,197),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,98,116),(18,17,63),(8,123,153),(16,242,255),(20,17,22),(15,97,105),(5,36,82),(6,7,55),(9,172,186),(10,171,180),(19,179,187),(21,113,120),(12,182,224),(11,131,155),(17,136,144),(22,182,197),(24,217,218),(23,0,1),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,11,17),(18,101,153),(8,258,14),(16,111,124),(20,13,18),(14,86,99),(4,2,65),(3,30,89),(9,96,105),(10,213,222),(19,80,87),(21,129,135),(12,82,116),(11,142,193),(17,84,90),(22,59,81),(24,85,89),(23,0,2),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,45,1),(18,127,226),(8,199,272),(16,58,79),(20,32,41),(13,0,7),(5,6,125),(6,125,94),(9,179,199),(10,10,35),(19,241,248),(21,155,170),(12,103,171),(11,191,273),(17,240,255),(22,191,221),(24,191,193),(23,0,3),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,53,54),(18,120,231),(8,29,114),(16,198,220),(20,261,271),(15,114,17),(5,136,116),(6,18,147),(9,15,43),(10,135,155),(19,280,292),(21,248,255),(12,250,40),(11,32,102),(17,40,48),(22,70,126),(24,196,202),(23,0,4),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,117,116),(18,9,164),(8,75,186),(16,155,196),(20,101,114),(14,40,75),(4,117,6),(3,125,7),(9,72,111),(10,48,89),(19,153,171),(21,280,293),(12,17,131),(11,66,185),(17,128,154),(22,280,36),(24,18,26),(23,0,5),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,92,12),(18,90,50),(8,231,108),(16,13,61),(20,67,86),(15,62,94),(5,124,69),(6,41,138),(9,135,193),(10,70,123),(19,177,202),(21,224,244),(12,52,210),(11,43,204),(17,39,63),(22,74,172),(24,282,287),(23,0,6),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,9,89),(18,49,10),(8,243,125),(16,41,95),(20,215,239),(13,30,9),(5,38,143),(6,62,27),(9,94,143),(10,266,46),(19,255,269),(21,165,193),(12,160,48),(11,156,44),(17,189,219),(22,183,257),(24,195,208),(23,0,7),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_2 : List ℕ := [1126253, 1267539, 1267793, 1268003, 1268115, 1269683, 1276989, 1277565]
private def rows_ok_2 : PLift (checkRows orbitTable list_2 [
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,96,37),(18,97,67),(8,99,256),(16,148,204),(20,189,207),(14,110,9),(4,59,18),(3,94,57),(9,32,83),(10,176,224),(19,162,190),(21,283,6),(12,50,217),(11,57,227),(17,252,285),(22,134,219),(24,21,33),(23,0,8),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,58,22),(18,112,204),(8,11,264),(16,222,212),(20,105,198),(13,24,11),(5,42,150),(6,67,29),(9,17,9),(10,250,242),(19,58,183),(21,212,11),(12,84,53),(11,281,249),(17,236,83),(22,273,116),(24,239,286),(23,0,18),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,34,46),(18,158,0),(8,253,225),(16,34,30),(20,100,195),(14,31,124),(4,104,68),(3,41,144),(9,68,62),(10,1,271),(19,25,155),(21,5,94),(12,192,159),(11,228,197),(17,238,87),(22,222,49),(24,12,53),(23,0,19),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,31,94),(18,160,5),(8,146,121),(16,31,24),(20,78,164),(14,72,18),(4,62,21),(3,97,61),(9,235,226),(10,160,151),(19,263,51),(21,34,109),(12,252,223),(11,147,127),(17,4,153),(22,230,58),(24,52,106),(23,0,20),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,95,54),(18,95,188),(8,233,207),(16,102,89),(20,178,276),(15,110,68),(5,9,123),(6,64,35),(9,251,242),(10,260,254),(19,294,99),(21,163,267),(12,197,164),(11,202,167),(17,259,102),(22,118,248),(24,270,13),(23,0,21),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,6,81),(18,171,29),(8,92,74),(16,275,269),(20,173,270),(14,103,48),(4,127,95),(3,93,71),(9,171,165),(10,30,21),(19,235,9),(21,181,279),(12,89,71),(11,222,206),(17,207,50),(22,5,156),(24,132,176),(23,0,22),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,41,61),(18,202,98),(8,28,52),(16,215,219),(20,194,291),(13,5,27),(5,134,10),(6,43,60),(9,256,263),(10,105,111),(19,68,197),(21,213,24),(12,108,125),(11,267,284),(17,62,217),(22,128,281),(24,241,289),(23,0,23),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,70,106),(18,181,84),(8,254,278),(16,92,99),(20,269,83),(15,50,15),(5,100,132),(6,42,69),(9,206,214),(10,118,125),(19,1,118),(21,168,276),(12,236,259),(11,183,211),(17,78,232),(22,258,124),(24,272,19),(23,0,24),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_3 : List ℕ := [1279035, 1285725, 1286439, 1287015, 1287533, 1288485, 1288583, 1295175]
private def rows_ok_3 : PLift (checkRows orbitTable list_3 [
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,48,46),(18,198,109),(8,30,61),(16,46,56),(20,103,201),(15,46,9),(5,114,2),(6,36,76),(9,259,272),(10,103,114),(19,35,172),(21,23,107),(12,19,47),(11,30,52),(17,222,75),(22,23,203),(24,292,42),(23,0,25),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,108,33),(18,81,30),(8,43,104),(16,176,195),(20,134,235),(15,23,106),(5,4,97),(6,128,72),(9,264,1),(10,33,50),(19,286,101),(21,265,76),(12,25,85),(11,113,169),(17,37,192),(22,187,50),(24,28,76),(23,0,26),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,24,112),(18,39,242),(8,56,117),(16,209,230),(20,286,96),(13,21,13),(5,71,22),(6,11,105),(9,212,230),(10,230,249),(19,74,211),(21,216,38),(12,139,204),(11,252,21),(17,188,46),(22,268,158),(24,247,298),(23,0,27),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,49,28),(18,22,234),(8,283,59),(16,84,106),(20,71,168),(15,99,77),(5,39,141),(6,9,109),(9,164,189),(10,240,262),(19,4,136),(21,176,284),(12,268,38),(11,168,246),(17,203,64),(22,108,293),(24,274,25),(23,0,28),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,103,68),(18,93,59),(8,136,192),(16,1,22),(20,183,289),(14,33,3),(4,93,51),(3,60,1),(9,93,112),(10,57,81),(19,22,164),(21,85,200),(12,172,251),(11,235,5),(17,139,2),(22,249,145),(24,201,265),(23,0,29),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,31,94),(18,35,5),(8,58,126),(16,38,66),(20,192,295),(15,92,69),(5,52,17),(6,0,115),(9,216,238),(10,229,253),(19,42,191),(21,27,115),(12,51,120),(11,15,79),(17,43,206),(22,189,57),(24,296,45),(23,0,30),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,86,46),(18,105,74),(8,139,202),(16,259,280),(20,65,162),(14,89,58),(4,10,119),(3,32,143),(9,86,108),(10,8,34),(19,246,34),(21,188,295),(12,145,227),(11,194,274),(17,157,19),(22,299,198),(24,138,189),(23,0,31),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,87,74),(18,165,174),(8,66,164),(16,172,202),(20,220,31),(15,73,59),(5,96,109),(6,97,113),(9,218,252),(10,159,194),(19,293,122),(21,271,83),(12,55,149),(11,97,213),(17,161,29),(22,15,226),(24,32,83),(23,0,32),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_4 : List ℕ := [1296143, 1296353, 1296983, 1297725, 1304625, 1305339, 1305593, 1307175]
private def rows_ok_4 : PLift (checkRows orbitTable list_4 [
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,95,54),(18,168,188),(8,40,148),(16,19,47),(20,81,185),(14,78,62),(4,80,94),(3,100,120),(9,222,258),(10,115,146),(19,59,203),(21,14,111),(12,3,106),(11,178,0),(17,14,182),(22,53,265),(24,22,68),(23,0,33),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,91,106),(18,170,191),(8,206,31),(16,11,40),(20,53,154),(14,127,104),(4,32,50),(3,147,25),(9,106,141),(10,270,23),(19,277,102),(21,42,139),(12,54,153),(11,116,239),(17,74,241),(22,63,274),(24,58,124),(23,0,34),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,79,116),(18,176,205),(8,160,262),(16,281,27),(20,275,94),(14,98,77),(4,36,66),(3,24,52),(9,53,85),(10,186,220),(19,33,178),(21,90,208),(12,212,33),(11,219,41),(17,264,131),(22,100,3),(24,203,269),(23,0,35),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,14,94),(18,126,152),(8,185,17),(16,37,75),(20,5,123),(15,115,98),(5,142,26),(6,20,50),(9,5,48),(10,204,238),(19,159,262),(21,2,104),(12,27,140),(11,62,171),(17,103,274),(22,10,225),(24,257,5),(23,0,36),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,60,1),(18,6,77),(8,86,227),(16,161,207),(20,12,135),(15,8,1),(5,37,121),(6,68,2),(9,174,223),(10,13,60),(19,0,139),(21,275,92),(12,94,242),(11,86,247),(17,283,159),(22,178,96),(24,34,90),(23,0,37),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,105,74),(18,220,36),(8,102,246),(16,197,244),(20,165,288),(13,17,16),(5,103,41),(6,99,40),(9,124,176),(10,211,256),(19,96,228),(21,221,51),(12,209,77),(11,223,77),(17,133,11),(22,260,200),(24,252,4),(23,0,38),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,70,106),(18,12,84),(8,62,209),(16,9,55),(20,159,282),(14,2,146),(4,20,105),(3,76,2),(9,180,228),(10,239,14),(19,69,214),(21,17,121),(12,35,181),(11,163,39),(17,135,13),(22,212,142),(24,24,80),(23,0,39),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,115,17),(18,214,47),(8,212,87),(16,32,83),(20,104,217),(15,54,48),(5,81,34),(6,137,92),(9,244,16),(10,56,109),(19,173,271),(21,8,110),(12,61,228),(11,53,215),(17,229,104),(22,170,92),(24,261,15),(23,0,40),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_5 : List ℕ := [1314789, 1315043, 1315253, 1315365, 1315883, 1316933, 1323525, 1324239]
private def rows_ok_5 : PLift (checkRows orbitTable list_5 [
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,83,1),(18,53,178),(8,122,27),(16,186,254),(20,260,92),(13,31,33),(5,43,49),(6,70,78),(9,82,148),(10,67,129),(19,108,236),(21,225,57),(12,248,144),(11,210,107),(17,258,141),(22,112,54),(24,256,14),(23,0,41),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,49,28),(18,100,234),(8,83,281),(16,3,64),(20,253,87),(14,66,73),(4,108,118),(3,42,53),(9,132,198),(10,95,154),(19,75,224),(21,22,133),(12,73,270),(11,151,67),(17,261,145),(22,45,2),(24,29,86),(23,0,42),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,47,68),(18,102,236),(8,251,166),(16,286,57),(20,233,62),(14,111,119),(4,64,75),(3,98,108),(9,25,87),(10,247,38),(19,295,140),(21,48,151),(12,119,28),(11,88,3),(17,24,205),(22,55,12),(24,63,133),(23,0,43),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,114,37),(18,33,166),(8,63,255),(16,65,133),(20,39,157),(15,30,36),(5,12,25),(6,66,85),(9,39,101),(10,76,139),(19,23,185),(21,185,12),(12,75,279),(11,133,51),(17,275,162),(22,247,209),(24,278,39),(23,0,44),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,39,81),(18,108,243),(8,193,116),(16,270,36),(20,152,281),(14,80,92),(4,69,82),(3,115,128),(9,247,31),(10,166,225),(19,54,207),(21,93,217),(12,290,184),(11,188,95),(17,209,93),(22,88,40),(24,211,276),(23,0,45),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,25,54),(18,117,11),(8,200,124),(16,234,14),(20,36,153),(14,143,4),(4,131,0),(3,95,118),(9,240,28),(10,122,184),(19,264,84),(21,201,29),(12,255,156),(11,144,73),(17,224,110),(22,149,102),(24,144,205),(23,0,46),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,26,89),(18,177,118),(8,130,79),(16,143,221),(20,199,23),(15,111,13),(5,63,140),(6,12,87),(9,89,166),(10,267,72),(19,10,170),(21,278,97),(12,146,104),(11,65,19),(17,227,117),(22,171,143),(24,37,98),(23,0,47),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,57,42),(18,145,79),(8,145,101),(16,182,264),(20,60,180),(13,15,19),(5,135,60),(6,44,116),(9,46,117),(10,192,269),(19,121,245),(21,228,66),(12,287,234),(11,195,140),(17,77,271),(22,255,231),(24,260,20),(23,0,48),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_6 : List ℕ := [1465275, 1465989, 1466243, 1466453, 1467083, 1468133, 1474725, 1475439]
private def rows_ok_6 : PLift (checkRows orbitTable list_6 [
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,80,22),(18,245,62),(8,175,219),(16,29,39),(20,88,287),(15,86,19),(5,68,144),(6,14,91),(9,14,30),(10,252,268),(19,156,30),(21,28,222),(12,66,109),(11,158,220),(17,279,287),(22,263,291),(24,66,171),(23,0,58),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,0,100),(18,206,21),(8,184,238),(16,63,74),(20,241,145),(13,6,20),(5,139,64),(6,47,117),(9,248,266),(10,177,195),(19,237,148),(21,263,161),(12,177,240),(11,8,59),(17,130,140),(22,51,77),(24,291,96),(23,0,59),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,90,5),(18,1,70),(8,157,201),(16,175,187),(20,232,143),(14,97,16),(4,53,135),(3,11,92),(9,19,36),(10,206,221),(19,226,123),(21,67,258),(12,10,64),(11,258,13),(17,132,142),(22,298,20),(24,59,162),(23,0,60),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,86,46),(18,3,74),(8,42,93),(16,169,184),(20,208,117),(14,142,53),(4,8,88),(3,73,145),(9,187,201),(10,88,101),(19,142,19),(21,77,282),(12,63,114),(11,176,244),(17,193,202),(22,7,29),(24,114,215),(23,0,61),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,73,54),(18,8,82),(8,267,41),(16,146,166),(20,139,40),(14,117,32),(4,14,97),(3,85,23),(9,123,142),(10,276,19),(19,210,91),(21,131,53),(12,221,289),(11,288,50),(17,80,91),(22,31,65),(24,259,49),(23,0,62),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,55,37),(18,18,99),(8,270,48),(16,105,130),(20,8,216),(14,24,90),(4,74,19),(3,72,8),(9,120,137),(10,228,248),(19,86,291),(21,236,142),(12,186,262),(11,253,22),(17,96,107),(22,84,127),(24,184,288),(23,0,63),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,56,61),(18,83,209),(8,195,7),(16,23,49),(20,170,89),(15,25,82),(5,14,1),(6,131,122),(9,253,2),(10,106,137),(19,166,48),(21,31,232),(12,100,183),(11,143,260),(17,100,115),(22,115,168),(24,69,178),(23,0,64),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,99,22),(18,44,163),(8,210,19),(16,54,82),(20,28,242),(13,22,4),(5,79,78),(6,16,13),(9,202,232),(10,27,61),(19,243,165),(21,266,177),(12,220,24),(11,290,82),(17,253,270),(22,211,254),(24,294,99),(23,0,65),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_7 : List ℕ := [1475693, 1475903, 1476533, 1477275, 1484889, 1485353, 1485983, 1496175]
private def rows_ok_7 : PLift (checkRows orbitTable list_7 [
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,64,46),(18,88,222),(8,173,269),(16,168,199),(20,24,238),(14,20,93),(4,142,144),(3,132,135),(9,257,8),(10,58,93),(19,230,141),(21,69,268),(12,46,133),(11,242,46),(17,257,272),(22,153,207),(24,62,168),(23,0,66),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,59,94),(18,89,227),(8,65,163),(16,160,189),(20,299,209),(14,56,134),(4,92,96),(3,39,45),(9,139,173),(10,214,244),(19,147,31),(21,78,289),(12,98,191),(11,162,280),(17,22,38),(22,165,215),(24,117,221),(23,0,67),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,52,106),(18,96,232),(8,8,109),(16,135,174),(20,225,142),(14,34,113),(4,100,109),(3,62,69),(9,81,115),(10,132,162),(19,218,111),(21,134,61),(12,261,65),(11,272,75),(17,208,225),(22,195,240),(24,262,55),(23,0,68),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,110,81),(18,37,167),(8,46,149),(16,193,225),(20,256,169),(15,65,7),(5,55,65),(6,53,58),(9,41,71),(10,147,183),(19,288,225),(21,60,257),(12,74,168),(11,108,224),(17,47,66),(22,104,163),(24,302,104),(23,0,69),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,76,61),(18,133,66),(8,232,90),(16,45,88),(20,124,37),(13,1,23),(5,20,85),(6,133,54),(9,158,205),(10,156,202),(19,250,180),(21,272,189),(12,258,101),(11,282,120),(17,76,101),(22,42,130),(24,299,103),(23,0,70),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,43,17),(18,172,116),(8,85,221),(16,151,200),(20,97,6),(14,128,64),(4,34,107),(3,0,83),(9,100,145),(10,69,112),(19,157,49),(21,82,1),(12,124,278),(11,150,16),(17,143,170),(22,0,69),(24,119,229),(23,0,71),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,35,28),(18,182,129),(8,25,170),(16,126,181),(20,16,237),(14,100,41),(4,39,121),(3,26,103),(9,45,88),(10,255,25),(19,221,132),(21,138,68),(12,295,135),(11,266,106),(17,34,52),(22,25,114),(24,266,61),(23,0,72),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,64,46),(18,218,222),(8,88,282),(16,180,241),(20,146,73),(15,56,18),(5,83,88),(6,144,148),(9,234,18),(10,130,191),(19,2,239),(21,65,277),(12,129,42),(11,83,291),(17,296,33),(22,95,206),(24,2,118),(23,0,73),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_8 : List ℕ := [1504043, 1504883, 1512525, 1513493, 1513703, 1513815, 1515075, 1515285]
private def rows_ok_8 : PLift (checkRows orbitTable list_8 [
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,8,54),(18,104,154),(8,241,180),(16,141,216),(20,0,226),(14,67,36),(4,114,26),(3,48,104),(9,125,203),(10,167,237),(19,244,189),(21,71,292),(12,134,86),(11,200,135),(17,31,65),(22,290,110),(24,70,186),(23,0,74),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,117,116),(18,111,164),(8,75,18),(16,109,196),(20,204,136),(14,81,49),(4,76,139),(3,117,33),(9,237,33),(10,235,39),(19,234,161),(21,146,75),(12,57,6),(11,238,170),(17,276,21),(22,19,157),(24,271,72),(23,0,75),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,102,1),(18,184,42),(8,5,271),(16,285,76),(20,244,171),(15,113,95),(5,70,46),(6,17,140),(9,77,169),(10,68,149),(19,204,119),(21,44,259),(12,233,211),(11,100,81),(17,295,42),(22,99,238),(24,87,199),(23,0,76),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,109,106),(18,189,51),(8,261,248),(16,131,226),(20,98,25),(14,135,118),(4,55,35),(3,13,141),(9,84,175),(10,17,107),(19,251,201),(21,72,3),(12,167,150),(11,181,166),(17,151,198),(22,140,277),(24,77,192),(23,0,77),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,107,28),(18,190,56),(8,152,144),(16,122,217),(20,76,300),(14,27,11),(4,11,138),(3,74,58),(9,254,65),(10,175,257),(19,192,100),(21,89,33),(12,230,218),(11,117,104),(17,211,263),(22,150,292),(24,126,244),(23,0,78),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,44,116),(18,130,240),(8,242,229),(16,201,6),(20,175,110),(15,78,66),(5,106,87),(6,46,31),(9,273,74),(10,274,92),(19,222,150),(21,240,162),(12,169,155),(11,154,141),(17,169,213),(22,22,185),(24,35,146),(23,0,79),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,29,17),(18,144,7),(8,135,127),(16,163,261),(20,27,259),(15,40,29),(5,119,112),(6,81,73),(9,149,241),(10,110,199),(19,11,259),(21,70,291),(12,200,195),(11,64,60),(17,239,291),(22,83,236),(24,11,128),(23,0,80),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,25,54),(18,147,11),(8,16,15),(16,156,252),(20,1,240),(15,70,60),(5,122,117),(6,38,34),(9,38,126),(10,264,82),(19,249,200),(21,79,21),(12,263,257),(11,296,294),(17,6,51),(22,101,246),(24,50,167),(23,0,81),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_9 : List ℕ := [1521975, 1522943, 1663725, 1664693, 1664903, 1673889, 1674983, 1683339]
private def rows_ok_9 : PLift (checkRows orbitTable list_9 [
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,78,42),(18,24,185),(8,21,57),(16,278,85),(20,33,267),(15,52,47),(5,15,57),(6,134,32),(9,40,138),(10,193,18),(19,208,137),(21,47,269),(12,267,2),(11,87,118),(17,116,172),(22,243,111),(24,92,206),(23,0,82),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,88,28),(18,26,196),(8,1,32),(16,121,235),(20,187,127),(14,50,47),(4,143,44),(3,134,35),(9,49,147),(10,145,246),(19,257,212),(21,73,13),(12,203,243),(11,164,209),(17,273,32),(22,282,155),(24,81,197),(23,0,83),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,16,100),(18,86,132),(8,77,191),(16,165,206),(20,214,230),(15,27,51),(5,19,61),(6,135,37),(9,243,3),(10,178,218),(19,296,5),(21,74,86),(12,162,5),(11,196,37),(17,171,41),(22,38,259),(24,129,285),(23,0,93),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,23,81),(18,92,143),(8,55,176),(16,15,52),(20,75,91),(14,21,51),(4,146,52),(3,138,40),(9,249,10),(10,134,174),(19,67,82),(21,102,114),(12,112,253),(11,285,111),(17,27,196),(22,76,297),(24,122,280),(23,0,94),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,20,5),(18,94,148),(8,217,69),(16,8,44),(20,45,66),(14,57,95),(4,98,9),(3,44,99),(9,129,178),(10,9,51),(19,283,298),(21,124,144),(12,158,11),(11,214,54),(17,85,262),(22,89,8),(24,160,31),(23,0,95),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,32,100),(18,138,235),(8,112,286),(16,191,249),(20,160,186),(13,2,14),(5,30,146),(6,136,106),(9,152,208),(10,226,6),(19,105,133),(21,36,54),(12,31,207),(11,25,198),(17,149,30),(22,287,228),(24,44,209),(23,0,96),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,113,54),(18,187,48),(8,182,80),(16,274,33),(20,70,90),(14,101,5),(4,45,28),(3,29,3),(9,34,92),(10,54,113),(19,47,72),(21,197,214),(12,70,254),(11,1,177),(17,97,281),(22,269,218),(24,10,164),(23,0,97),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,13,22),(18,229,136),(8,133,67),(16,185,260),(20,254,283),(13,18,29),(5,115,5),(6,103,151),(9,107,182),(10,87,150),(19,114,146),(21,40,63),(12,67,0),(11,9,236),(17,269,160),(22,137,98),(24,46,214),(23,0,98),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_10 : List ℕ := [1683803, 1683915, 1685175, 1685385, 1685483, 1692075, 1693043, 1693365]
private def rows_ok_10 : PLift (checkRows orbitTable list_10 [
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,101,94),(18,19,179),(8,263,196),(16,283,62),(20,229,251),(14,42,107),(4,133,27),(3,131,27),(9,52,119),(10,265,64),(19,299,18),(21,130,153),(12,238,154),(11,180,114),(17,36,223),(22,79,44),(24,166,38),(23,0,99),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,40,54),(18,207,119),(8,73,9),(16,60,139),(20,35,68),(15,89,28),(5,80,130),(6,102,1),(9,66,131),(10,94,165),(19,28,62),(21,285,18),(12,175,117),(11,234,153),(17,288,175),(22,270,235),(24,74,240),(23,0,100),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,23,81),(18,223,143),(8,244,181),(16,26,96),(20,188,211),(15,57,100),(5,91,149),(6,146,51),(9,225,21),(10,201,272),(19,188,213),(21,98,126),(12,206,142),(11,122,69),(17,61,250),(22,24,296),(24,51,220),(23,0,101),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,20,5),(18,225,148),(8,137,78),(16,21,86),(20,158,191),(15,85,20),(5,94,0),(6,96,5),(9,110,190),(10,85,153),(19,81,120),(21,117,150),(12,266,201),(11,63,4),(17,123,17),(22,32,6),(24,102,273),(23,0,102),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,71,81),(18,34,213),(8,211,159),(16,229,18),(20,30,64),(14,74,144),(4,46,103),(3,127,37),(9,270,61),(10,138,208),(19,270,289),(21,296,35),(12,76,12),(11,255,184),(17,233,121),(22,175,141),(24,250,109),(23,0,103),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,72,112),(18,103,68),(8,143,115),(16,140,227),(20,196,222),(15,64,2),(5,137,93),(6,49,3),(9,113,197),(10,7,96),(19,14,43),(21,80,101),(12,271,245),(11,146,123),(17,235,134),(22,194,181),(24,136,304),(23,0,104),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,82,94),(18,107,78),(8,118,94),(16,282,71),(20,49,85),(14,68,147),(4,120,85),(3,49,4),(9,116,204),(10,236,47),(19,90,138),(21,108,148),(12,216,185),(11,245,216),(17,92,289),(22,224,217),(24,130,293),(23,0,105),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,21,106),(18,45,14),(8,97,76),(16,53,150),(20,133,151),(15,31,87),(5,24,138),(6,77,45),(9,22,103),(10,219,28),(19,38,76),(21,287,30),(12,219,194),(11,218,192),(17,111,7),(22,121,106),(24,78,249),(23,0,106),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_11 : List ℕ := [1693883, 1694625, 1702703, 1702815, 1704075, 1704285, 1704383, 1712265]
private def rows_ok_11 : PLift (checkRows orbitTable list_11 [
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,66,28),(18,113,87),(8,228,213),(16,257,50),(20,247,279),(14,83,14),(4,78,49),(3,121,86),(9,227,37),(10,36,124),(19,70,109),(21,204,230),(12,126,110),(11,277,261),(17,45,237),(22,261,252),(24,16,175),(23,0,107),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,3,5),(18,57,31),(8,266,249),(16,20,103),(20,280,9),(15,103,49),(5,33,8),(6,111,93),(9,185,276),(10,52,142),(19,195,223),(21,100,137),(12,244,229),(11,112,92),(17,187,81),(22,190,179),(24,54,228),(23,0,108),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,53,54),(18,193,231),(8,20,51),(16,271,72),(20,116,149),(14,28,121),(4,15,48),(3,77,110),(9,246,67),(10,245,73),(19,8,44),(21,136,175),(12,8,29),(11,152,173),(17,282,186),(22,71,85),(24,172,43),(23,0,109),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,2,28),(18,134,156),(8,119,142),(16,43,157),(20,218,252),(15,80,37),(5,111,148),(6,48,86),(9,262,76),(10,75,173),(19,50,93),(21,290,41),(12,256,282),(11,207,232),(17,231,137),(22,264,275),(24,82,255),(23,0,110),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,104,46),(18,149,175),(8,6,33),(16,12,112),(20,80,112),(15,43,107),(5,126,21),(6,84,124),(9,136,245),(10,182,3),(19,205,233),(21,103,147),(12,280,14),(11,96,128),(17,10,215),(22,17,30),(24,56,233),(23,0,111),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,101,94),(18,150,179),(8,174,205),(16,5,104),(20,51,93),(15,72,32),(5,127,29),(6,39,89),(9,29,128),(10,63,163),(19,104,152),(21,125,158),(12,34,68),(11,42,70),(17,70,280),(22,26,41),(24,110,279),(23,0,112),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,34,46),(18,216,0),(8,253,3),(16,211,30),(20,213,249),(14,59,6),(4,79,128),(3,75,119),(9,183,4),(10,120,217),(19,276,6),(21,5,50),(12,132,159),(11,228,265),(17,184,87),(22,169,186),(24,258,121),(23,0,113),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,103,68),(18,224,59),(8,140,203),(16,35,164),(20,11,59),(15,16,93),(5,50,7),(6,19,118),(9,217,54),(10,200,40),(19,60,113),(21,294,49),(12,294,58),(11,186,268),(17,53,268),(22,117,152),(24,84,263),(23,0,114),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_12 : List ℕ := [1712783, 1713735, 1720425, 1721393, 1721603, 1862175, 1863143, 1863353]
private def rows_ok_12 : PLift (checkRows orbitTable list_12 [
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,30,116),(18,40,137),(8,277,64),(16,239,67),(20,138,172),(14,70,25),(4,106,71),(3,63,17),(9,140,265),(10,15,131),(19,88,144),(21,209,246),(12,198,273),(11,251,31),(17,290,201),(22,256,294),(24,23,188),(23,0,115),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,77,17),(18,233,80),(8,194,273),(16,0,115),(20,144,182),(15,6,88),(5,62,35),(6,8,121),(9,271,102),(10,189,26),(19,112,168),(21,128,174),(12,72,138),(11,34,94),(17,194,109),(22,192,223),(24,113,283),(23,0,116),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,15,1),(18,115,4),(8,204,23),(16,113,251),(20,167,212),(15,101,75),(5,108,129),(6,104,119),(9,274,114),(10,121,241),(19,37,97),(21,87,127),(12,81,176),(11,115,233),(17,9,228),(22,18,75),(24,142,17),(23,0,117),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,21,106),(18,121,14),(8,179,10),(16,262,97),(20,21,74),(14,123,85),(4,89,116),(3,106,129),(9,277,121),(10,74,198),(19,128,186),(21,116,164),(12,23,127),(11,201,26),(17,168,79),(22,56,125),(24,137,9),(23,0,118),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,19,28),(18,123,15),(8,71,178),(16,253,87),(20,294,44),(14,15,131),(4,40,70),(3,10,38),(9,157,11),(10,223,79),(19,20,77),(21,145,196),(12,79,180),(11,129,257),(17,226,150),(22,66,136),(24,180,48),(23,0,119),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,67,51),(18,173,195),(8,252,169),(16,7,69),(20,57,176),(15,74,83),(5,113,133),(6,107,123),(9,191,260),(10,102,170),(19,193,284),(21,118,251),(12,288,187),(11,225,132),(17,57,94),(22,133,232),(24,179,95),(23,0,129),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,75,37),(18,180,210),(8,226,156),(16,147,213),(20,205,29),(14,82,94),(4,91,123),(3,111,137),(9,195,269),(10,55,126),(19,242,46),(21,154,288),(12,222,137),(11,14,226),(17,214,249),(22,173,272),(24,170,88),(23,0,130),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,71,81),(18,183,213),(8,120,44),(16,137,208),(20,179,3),(14,129,136),(4,43,77),(3,14,46),(9,80,151),(10,209,277),(19,174,274),(21,184,15),(12,283,193),(11,243,149),(17,277,16),(22,184,284),(24,223,134),(23,0,131),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_13 : List ℕ := [1864935, 1865033, 1872803, 1874175, 1881789, 1882043, 1883835, 1883933]
private def rows_ok_13 : PLift (checkRows orbitTable list_13 [
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,117,116),(18,141,164),(8,268,197),(16,171,238),(20,118,243),(15,35,45),(5,11,48),(6,127,25),(9,146,219),(10,22,98),(19,240,45),(21,172,4),(12,9,235),(11,110,49),(17,68,106),(22,135,242),(24,153,60),(23,0,132),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,47,68),(18,203,236),(8,68,285),(16,78,162),(20,285,111),(14,12,23),(4,110,4),(3,9,59),(9,20,90),(10,84,148),(19,127,247),(21,56,160),(12,107,45),(11,10,237),(17,179,218),(22,253,61),(24,297,207),(23,0,133),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,50,5),(18,23,106),(8,141,111),(16,129,214),(20,272,107),(14,44,65),(4,136,86),(3,136,84),(9,44,122),(10,66,144),(19,182,285),(21,190,26),(12,18,281),(11,230,189),(17,99,148),(22,14,160),(24,227,139),(23,0,134),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,98,116),(18,228,63),(8,123,95),(16,170,255),(20,231,69),(15,58,71),(5,99,54),(6,149,100),(9,220,24),(10,273,86),(19,7,169),(21,152,286),(12,293,264),(11,157,137),(17,129,178),(22,267,103),(24,111,30),(23,0,135),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,63,100),(18,64,199),(8,22,38),(16,25,120),(20,99,228),(13,32,8),(5,59,74),(6,79,95),(9,60,156),(10,4,100),(19,273,110),(21,81,215),(12,163,173),(11,38,48),(17,163,210),(22,220,64),(24,105,27),(23,0,136),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,36,5),(18,110,246),(8,275,0),(16,127,231),(20,95,223),(14,69,106),(4,126,140),(3,51,70),(9,109,207),(10,37,133),(19,256,79),(21,159,9),(12,1,7),(11,287,293),(17,164,212),(22,166,9),(24,173,97),(23,0,137),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,71,81),(18,61,213),(8,26,53),(16,152,256),(20,297,140),(15,22,53),(5,40,67),(6,65,98),(9,64,159),(10,2,104),(19,254,78),(21,179,25),(12,80,97),(11,84,105),(17,20,69),(22,129,283),(24,156,71),(23,0,138),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,10,37),(18,131,25),(8,113,129),(16,68,177),(20,163,2),(14,145,35),(4,141,23),(3,101,133),(9,215,35),(10,62,158),(19,143,268),(21,62,186),(12,170,196),(11,283,2),(17,124,180),(22,245,107),(24,303,219),(23,0,139),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_14 : List ℕ := [1891493, 1891815, 1893383, 1899975, 1900689, 1900943, 1901783, 1902833]
private def rows_ok_14 : PLift (checkRows orbitTable list_14 [
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,18,46),(18,197,151),(8,13,70),(16,119,237),(20,181,20),(14,137,38),(4,67,3),(3,16,105),(9,68,181),(10,164,271),(19,260,98),(21,167,19),(12,26,88),(11,270,35),(17,286,44),(22,1,193),(24,181,100),(23,0,140),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,73,54),(18,139,82),(8,276,50),(16,188,17),(20,262,108),(15,81,0),(5,118,53),(6,52,139),(9,251,79),(10,143,254),(19,231,39),(21,55,182),(12,30,93),(11,248,12),(17,1,59),(22,208,72),(24,135,47),(23,0,141),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,110,81),(18,221,167),(8,134,189),(16,59,183),(20,258,106),(14,60,115),(4,83,33),(3,78,22),(9,171,6),(10,188,21),(19,154,275),(21,64,198),(12,208,285),(11,269,40),(17,246,12),(22,91,276),(24,0,225),(23,0,142),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,111,112),(18,27,28),(8,60,158),(16,268,98),(20,125,263),(15,55,96),(5,27,28),(6,142,143),(9,23,144),(10,65,185),(19,219,26),(21,132,281),(12,115,213),(11,161,276),(17,251,23),(22,119,11),(24,190,116),(23,0,143),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,27,61),(18,238,241),(8,72,167),(16,10,138),(20,278,128),(13,28,10),(5,86,95),(6,24,28),(9,256,99),(10,258,111),(19,278,145),(21,84,231),(12,241,49),(11,11,103),(17,105,173),(22,214,113),(24,112,36),(23,0,144),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,118,94),(18,32,43),(8,34,138),(16,110,245),(20,273,121),(14,52,120),(4,7,16),(3,139,142),(9,26,154),(10,16,140),(19,267,117),(21,169,32),(12,60,151),(11,263,61),(17,108,176),(22,159,46),(24,183,107),(23,0,145),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,107,28),(18,46,56),(8,152,250),(16,81,217),(20,174,19),(14,71,133),(4,112,130),(3,65,79),(9,130,267),(10,90,212),(19,252,89),(21,254,95),(12,277,91),(11,289,90),(17,55,126),(22,199,94),(24,65,295),(23,0,146),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,90,5),(18,54,70),(8,157,259),(16,51,187),(20,56,200),(14,130,43),(4,22,41),(3,47,68),(9,127,261),(10,44,168),(19,163,287),(21,67,207),(12,247,64),(11,258,68),(17,71,142),(22,241,154),(24,3,231),(23,0,147),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_15 : List ℕ := [1910139, 1910603, 1910715, 1911233, 1912185, 1912283, 1918875, 2060625]
private def rows_ok_15 : PLift (checkRows orbitTable list_15 [
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,7,112),(18,76,142),(8,96,235),(16,4,149),(20,77,219),(13,12,26),(5,32,105),(6,145,59),(9,212,70),(10,117,249),(19,290,160),(21,88,238),(12,272,123),(11,292,136),(17,230,5),(22,48,279),(24,115,40),(23,0,148),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,95,54),(18,128,188),(8,224,89),(16,94,247),(20,42,193),(14,17,91),(4,47,129),(3,15,91),(9,150,12),(10,20,161),(19,216,27),(21,203,58),(12,141,4),(11,165,36),(17,294,67),(22,4,233),(24,235,157),(23,0,149),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,35,28),(18,60,129),(8,35,177),(16,178,28),(20,148,296),(15,67,12),(5,147,77),(6,141,61),(9,164,27),(10,127,262),(19,238,73),(21,59,205),(12,99,249),(11,221,72),(17,244,26),(22,202,123),(24,140,57),(23,0,150),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,84,68),(18,135,200),(8,171,36),(16,73,228),(20,266,120),(14,139,63),(4,54,137),(3,31,116),(9,93,233),(10,215,81),(19,258,107),(21,256,99),(12,15,152),(11,279,125),(17,185,260),(22,28,266),(24,67,301),(23,0,151),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,14,94),(18,71,152),(8,100,247),(16,123,279),(20,277,131),(15,63,4),(5,13,102),(6,130,71),(9,216,75),(10,116,253),(19,272,135),(21,192,52),(12,166,39),(11,55,212),(17,86,166),(22,262,201),(24,159,93),(23,0,152),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,64,46),(18,146,222),(8,173,47),(16,42,199),(20,147,293),(14,46,126),(4,113,56),(3,12,102),(9,86,229),(10,169,34),(19,175,297),(21,69,211),(12,286,133),(11,242,91),(17,195,272),(22,82,13),(24,7,234),(23,0,153),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,65,74),(18,208,73),(8,106,2),(16,250,114),(20,4,155),(15,39,104),(5,51,44),(6,80,63),(9,218,91),(10,45,194),(19,229,63),(21,140,0),(12,174,83),(11,139,45),(17,200,284),(22,109,47),(24,194,125),(23,0,154),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,4,12),(18,20,13),(8,154,150),(16,134,232),(20,190,126),(15,11,109),(5,56,47),(6,82,75),(9,135,231),(10,24,123),(19,17,265),(21,180,105),(12,95,90),(11,256,250),(17,248,152),(22,216,213),(24,237,200),(23,0,164),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_16 : List ℕ := [2061915, 2071253, 2071883, 2072835, 2079525, 2080493, 2081333, 2089943]
private def rows_ok_16 : PLift (checkRows orbitTable list_16 [
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,69,5),(18,215,217),(8,107,110),(16,48,153),(20,129,63),(15,90,79),(5,89,92),(6,108,114),(9,51,134),(10,234,53),(19,40,279),(21,91,39),(12,41,43),(11,18,20),(17,119,25),(22,147,148),(24,177,147),(23,0,165),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,110,81),(18,114,167),(8,37,82),(16,267,77),(20,113,52),(14,114,109),(4,81,5),(3,107,28),(9,275,97),(10,263,97),(19,13,266),(21,242,178),(12,121,157),(11,262,7),(17,292,199),(22,105,132),(24,281,253),(23,0,166),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,101,94),(18,122,179),(8,263,24),(16,243,62),(20,34,274),(14,84,79),(4,87,17),(3,126,54),(9,211,42),(10,181,11),(19,83,12),(21,7,241),(12,291,37),(11,58,99),(17,181,88),(22,138,167),(24,120,91),(23,0,167),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,30,116),(18,65,137),(8,183,239),(16,2,108),(20,43,284),(15,24,21),(5,45,131),(6,74,6),(9,56,161),(10,80,187),(19,106,29),(21,234,166),(12,143,202),(11,124,175),(17,82,293),(22,52,78),(24,210,174),(23,0,168),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,85,100),(18,194,58),(8,190,284),(16,116,246),(20,84,14),(15,117,5),(5,84,66),(6,26,4),(9,57,177),(10,5,128),(19,32,281),(21,187,122),(12,147,246),(11,229,23),(17,197,112),(22,210,244),(24,245,213),(23,0,169),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,93,81),(18,201,69),(8,168,257),(16,266,91),(20,224,166),(14,138,0),(4,72,61),(3,18,5),(9,63,184),(10,232,83),(19,124,41),(21,226,157),(12,102,188),(11,17,93),(17,49,266),(22,239,288),(24,236,204),(23,0,170),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,77,17),(18,211,80),(8,4,98),(16,236,70),(20,132,79),(14,8,19),(4,29,25),(3,96,87),(9,168,13),(10,32,152),(19,92,21),(21,10,249),(12,22,111),(11,47,134),(17,3,221),(22,278,21),(24,123,94),(23,0,171),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,69,5),(18,38,217),(8,187,45),(16,258,101),(20,15,265),(14,54,76),(4,13,73),(3,140,55),(9,19,155),(10,91,221),(19,134,65),(21,229,173),(12,128,274),(11,295,130),(17,177,98),(22,80,162),(24,238,212),(23,0,172),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_17 : List ℕ := [2090153, 2091525, 2091735, 2098425, 2100233, 2100975, 2107875, 2108589]
private def rows_ok_17 : PLift (checkRows orbitTable list_17 [
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,64,46),(18,41,222),(8,81,215),(16,248,93),(20,290,245),(14,96,122),(4,111,24),(3,50,112),(9,187,47),(10,243,101),(19,24,282),(21,247,202),(12,179,32),(11,231,71),(17,234,165),(22,97,177),(24,284,267),(23,0,173),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,114,37),(18,237,166),(8,63,198),(16,284,133),(20,248,202),(15,91,108),(5,73,145),(6,56,126),(9,78,221),(10,179,43),(19,220,167),(21,218,156),(12,148,16),(11,160,27),(17,267,191),(22,34,120),(24,163,143),(23,0,174),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,110,81),(18,239,167),(8,230,91),(16,277,125),(20,227,177),(15,10,33),(5,76,151),(6,15,90),(9,250,104),(10,59,197),(19,131,64),(21,239,191),(12,215,69),(11,98,259),(17,35,256),(22,43,131),(24,216,187),(23,0,175),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,41,61),(18,124,98),(8,237,128),(16,100,265),(20,255,210),(15,102,14),(5,120,90),(6,110,88),(9,253,118),(10,261,137),(19,53,3),(21,194,143),(12,225,105),(11,199,78),(17,147,73),(22,204,289),(24,251,226),(23,0,176),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,38,106),(18,140,125),(8,49,223),(16,218,80),(20,10,264),(14,141,26),(4,60,42),(3,34,19),(9,81,236),(10,12,162),(19,116,56),(21,16,262),(12,92,276),(11,24,208),(17,247,183),(22,271,62),(24,127,101),(23,0,177),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,93,81),(18,75,69),(8,84,265),(16,276,142),(20,47,298),(15,34,61),(5,16,3),(6,30,23),(9,41,194),(10,29,183),(19,227,184),(21,220,171),(12,190,96),(11,145,56),(17,89,28),(22,196,286),(24,165,151),(23,0,178),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,24,112),(18,212,242),(8,260,188),(16,90,273),(20,54,7),(15,42,76),(5,58,101),(6,83,120),(9,209,95),(10,119,275),(19,66,15),(21,199,149),(12,265,178),(11,179,109),(17,265,204),(22,35,164),(24,254,232),(23,0,179),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,56,61),(18,161,209),(8,274,208),(16,132,16),(20,206,161),(13,25,3),(5,128,31),(6,112,10),(9,158,50),(10,42,202),(19,176,130),(21,141,96),(12,87,21),(11,28,254),(17,118,56),(22,144,251),(24,161,149),(23,0,180),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_18 : List ℕ := [2108843, 2109683, 2110425, 2110635, 2118293, 2118503]
private def rows_ok_18 : PLift (checkRows orbitTable list_18 [
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,31,94),(18,219,5),(8,236,172),(16,240,117),(20,203,156),(14,39,88),(4,38,90),(3,82,130),(9,213,98),(10,71,227),(19,151,95),(21,233,195),(12,199,130),(11,271,203),(17,120,60),(22,73,205),(24,246,224),(23,0,181),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,19,28),(18,230,15),(8,71,12),(16,210,87),(20,109,72),(14,55,105),(4,147,58),(3,146,64),(9,45,210),(10,141,25),(19,129,71),(21,20,274),(12,118,56),(11,6,241),(17,72,15),(22,122,237),(24,131,108),(23,0,182),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,69,5),(18,157,217),(8,107,54),(16,272,153),(20,141,102),(15,84,3),(5,104,18),(6,150,57),(9,0,163),(10,157,49),(19,232,198),(21,223,183),(12,231,161),(11,138,80),(17,216,158),(22,27,161),(24,169,154),(23,0,183),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,64,46),(18,159,222),(8,279,218),(16,263,144),(20,115,82),(15,112,38),(5,107,23),(6,101,21),(9,160,55),(10,41,205),(19,149,94),(21,245,210),(12,292,226),(11,76,29),(17,278,220),(22,37,176),(24,222,198),(23,0,184),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,11,17),(18,52,153),(8,258,240),(16,233,124),(20,292,257),(14,108,22),(4,132,99),(3,56,20),(9,170,69),(10,196,99),(19,158,115),(21,235,206),(12,237,214),(11,264,240),(17,242,190),(22,229,60),(24,248,230),(23,0,185),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,8,54),(18,55,154),(8,151,131),(16,223,118),(20,268,234),(14,1,61),(4,84,57),(3,109,80),(9,58,239),(10,78,251),(19,57,16),(21,253,219),(12,296,269),(11,182,159),(17,8,254),(22,234,68),(24,290,277),(23,0,186),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rows_ok_0.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_1.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_2.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_3.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_4.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_5.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_6.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_7.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_8.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_9.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_10.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_11.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_12.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_13.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_14.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_15.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_16.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_17.down) (checkRows_sound orbitTable_ok rows_ok_18.down))))))))))))))))))

end A249609CertH1

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 :=
  A249609CertH1.all_rows
