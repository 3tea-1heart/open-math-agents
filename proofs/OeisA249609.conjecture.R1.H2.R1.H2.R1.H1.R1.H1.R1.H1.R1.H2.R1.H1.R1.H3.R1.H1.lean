import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib.Tactic

/-!
# Shared-orbit binary long-division parity certificate for `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1`

Verifies all 101 column-22 residue rows in `H1` via folded `2^22`-bit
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
  (119,5693519773,0), (1080,3117543311,0), (7560,498627011,1), (7679,7526761183,1), (8640,6784026131,0), (15239,9360002593,1),
  (16200,367681196,0), (22680,7831592651,1), (22799,1110416248,0), (23760,4034164016,1), (30240,1415247716,0), (30359,2943657658,1),
  (31320,7700646836,0), (37919,4776899068,1), (38880,1284301901,0), (45479,6610140478,0), (46440,4950784721,1), (52920,2331868421,1),
  (53039,8443381888,1), (54000,8617267541,1), (60480,5998351241,1), (60599,193795543,1), (61560,2200922606,0), (68159,2027036953,0),
  (69120,5867405426,0), (75600,3248489126,0), (75719,3860278363,0), (76680,9533888246,0), (83160,6914971946,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 56959693484, [
  (82861,303836019643,1), (3383100,114715093109,1), (4580100,349918859984,1), (4920300,299525459234,0), (5084100,222034372484,1), (6030061,351671730643,1),
  (6237000,91177434734,1), (6520500,288707122859,1), (9620100,148932834359,0), (10345561,17962345018,0), (11100600,222380006234,0), (11440800,171986605484,0),
  (11479561,161054717518,1), (11763061,196827810643,1), (12342661,238027353643,1), (12474000,125395175984,0), (12613561,304147090018,0), (12626161,273800446768,1),
  (12757500,322924864109,0), (13123861,152966887768,0), (14257861,296059260268,1), (15391861,79865349643,1), (16140600,21393980609,1), (16260300,296414755484,0),
  (17337600,256597747484,0), (17577000,88066730984,0), (17937061,57710226268,1), (19071061,200802598768,0), (20205061,343894971268,1), (20488561,20381781268,1),
  (22377600,55611721859,0), (22497300,330632496734,0), (22661100,253141409984,0), (22780800,168875901734,1), (23115661,160259759893,1), (23386561,226379496268,0),
  (24097500,319814160359,0), (24249661,303352132393,1), (24520561,10185585643,0), (25030861,218291666518,0), (25667161,122931314893,0), (27298861,145190128393,0),
  (28898100,287359151234,0), (29017800,203093642984,1), (30334500,354031901609,0), (30978061,266127377518,1), (32395561,85706560018,1), (33246061,193025839393,1),
  (33837300,327521792984,0), (34914600,287704784984,1), (35154000,119173768484,1), (36571500,28963359734,0), (36711061,111283457518,1), (37845061,254375830018,1),
  (38071861,67422534643,1), (38708161,331348466143,1), (39734100,52846651859,0), (39842161,115154555518,1), (39954600,86718759359,0), (40074300,2453251109,0),
  (40357800,199982939234,0), (41151600,321922526234,1), (41435100,160165931234,1), (45057600,49390314359,0), (45153061,258350618143,1), (45971100,87064393109,0),
  (47628000,187609250984,0), (47911500,25852655984,1), (51112861,275839685893,0), (51749161,180479334268,1), (52020061,246599070643,1), (52208100,121282134359,1),
  (52246861,59645775268,0), (52883161,323571706768,1), (53115300,106661826734,1), (53380861,202738147768,1), (57343561,162206893,1), (57815100,315355484984,1),
  (58728600,353029563734,0), (59611561,286346951893,1), (61659061,25739104393,0), (62522161,102711740518,1), (63656161,245804113018,0), (63927061,311923849393,1),
  (64052100,349573226234,0), (64455300,103551122984,0), (64790161,29610202393,1), (65249100,225490709984,0), (65287861,268062926518,1), (65488500,56959693484,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 46941719056, [
  (81900,356836939306,1), (441000,167913531556,0), (1196039,150500029103,1), (2142000,275232810931,1), (2268000,309796185931,0), (2613539,344919013478,0),
  (2835000,106045090306,0), (3175200,343080716056,1), (3193139,41176073978,0), (3590039,239327902853,1), (4536000,213364369681,1), (7711200,150217083556,1),
  (7729139,304030540853,1), (8126039,142896086603,1), (8151239,98447586353,0), (8303400,97093176181,1), (9146639,139163242103,1), (9568739,292866570728,1),
  (9701039,239155085978,1), (10571400,661359931,0), (12662039,46464270353,1), (12687239,2015770103,1), (12839400,263515826806,1), (13198500,74592419056,1),
  (13682639,42731425853,0), (17860500,275578444681,0), (18200700,153327787306,1), (18218639,305585892728,0), (18640739,100002938228,1), (18767700,308862974806,0),
  (18773039,46291453478,0), (21734039,212886920978,0), (23309039,309145920353,1), (25956000,340557589681,0), (26082000,15834681556,1), (26163900,325729901806,0),
  (27687539,310874089103,1), (28350000,278689148431,0), (28431900,229298085556,0), (29257200,311973678556,1), (29842139,103390148978,1), (30806039,20023288478,0),
  (32960639,171825631478,0), (33357539,10691177228,0), (34378139,6958332728,1), (36917039,19850471603,0), (37012500,139917197806,0), (37138500,174480572806,1),
  (38921400,232408789306,0), (39280500,43485381556,1), (39336239,64229845103,0), (39468539,10518360353,1), (39488400,28657693681,0), (41548500,306339848431,1),
  (41674500,340903223431,0), (42115500,102588752806,1), (42429539,177113827853,1), (43847039,12246529103,0), (43872239,327084311978,1), (44004539,273372827228,1),
  (44849700,277755937306,1), (47117700,181324121056,0), (47986139,76949167103,1), (48383039,275100995978,1), (48408239,230652495728,1), (49385700,84892304806,1),
  (49825739,65785196978,1), (50337000,202131272806,1), (52245900,294622864306,1), (52522139,339803633978,1), (52731000,140262831556,1), (52944239,134220679478,1),
  (53076539,80509194728,0), (54494039,274928179103,1), (54513900,198191048056,0), (54873000,9267640306,1), (54999000,43831015306,1), (55339200,280866641056,1),
  (57480239,37788863228,0), (57607200,184434824806,1), (58897739,232207847603,0), (59030039,178496362853,1), (59609639,234039706478,0), (59875200,88003008556,1),
  (60467400,34879101181,1), (61991039,345091830353,1), (62016239,300643330103,1), (62735400,297733568056,0), (63094500,108810160306,1), (65488500,46941719056,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 308180924206, [
  (875459,274561478153,0), (1113480,301556606506,0), (1701000,56213920456,0), (2176319,284631270578,1), (2268000,211749107956,1), (3125700,316999522456,1),
  (3732419,114821409203,1), (3993959,342996960653,0), (5562900,85627352581,1), (6129900,241162540081,1), (6447719,295622423828,1), (6712319,188199454328,0),
  (6804000,18885475456,1), (7522200,324943081,1), (7830900,348481819456,1), (8397900,144730723831,0), (9790200,263179409956,0), (10665900,48298907581,0),
  (11347200,57255759331,0), (12757500,214859811706,0), (12764819,333982832453,0), (12804419,281244059828,0), (13615200,320110226206,0), (14182319,169115533703,1),
  (14437980,4484398381,1), (14483459,344552312528,1), (15784319,354622104953,1), (16705980,267338865256,1), (17293500,21996179206,0), (17300819,237551016203,0),
  (17340419,184812243578,0), (18011700,3435646831,1), (18071219,93426680078,0), (18887400,147841427581,0), (18973980,170907049006,0), (19019459,248120496278,0),
  (19561500,284850646081,1), (20279700,266290113706,0), (20320319,258190288703,0), (21155400,51409611331,1), (21241980,74475232756,1), (21836819,141119199953,0),
  (21876419,88380427328,1), (22547700,169858297456,0), (22871819,248858177453,1), (23254319,335538184328,0), (23555459,151688680028,1), (24427919,79048316078,1),
  (25691400,217832261956,0), (26372700,226789113706,0), (26939700,23038018081,0), (27407819,152426361203,1), (29207700,285892484956,0), (31943819,55994544953,0),
  (32211900,210055502581,1), (33096719,357836498828,1), (33499919,245470966703,0), (34479900,113623686331,1), (34877819,133342440578,0), (34917419,80603667953,1),
  (36747900,17191870081,1), (37897319,153981713078,1), (38035919,149039150453,1), (39453419,343458134828,1), (39697200,289003188706,1), (39714959,212347403153,0),
  (41015819,222417195578,1), (41132459,47480104403,1), (42433319,57549896828,0), (42571919,52607334203,0), (42787980,236231827756,1), (43302719,320508053828,1),
  (43949819,299765091203,0), (43989419,247026318578,1), (44093700,331614892456,1), (44250959,115915586903,0), (44969400,116734390081,0), (45055980,139800011506,0),
  (46361700,235183076206,1), (46704719,68541050078,0), (46928700,31431980581,0), (47237400,20302573831,1), (47804400,175837761331,1), (47838719,224076237578,0),
  (48485819,203333274953,1), (48525419,150594502328,0), (48629700,138751259956,1), (48786959,19483770653,1), (49256219,59208938828,0), (49505400,283157040706,0),
  (50204459,213902755028,1), (53061419,54162686078,0), (53277480,239342531506,0), (54195419,209697873578,1), (55289700,254785447456,1), (55545480,142910715256,1),
  (56112480,298445902756,1), (56910719,31212605078,0), (57557819,10469642453,1), (57597419,317017152953,1), (58293900,178948465081,0), (58380480,202014086506,0),
  (58968000,315957683581,0), (59276459,21039122528,0), (59686200,297397151206,0), (60148919,307685041703,1), (61954200,200965334956,0), (62829900,345371115706,0),
  (63128819,21776803703,1), (63511200,354327967456,1), (64684919,211253225453,0), (65488500,308180924206,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 288923075443, [
  (1105319,107701032209,0), (2268000,215821537318,1), (2349900,258092544943,1), (3541799,222414898784,1), (3544200,238845682693,0), (3827700,274618775818,0),
  (4617900,184991006818,0), (4961700,58424865193,0), (5395619,150836124209,0), (5528819,93085662209,1), (5751900,328083379318,1), (5924819,232129182209,1),
  (6167700,45216718318,1), (6391019,30002565209,1), (7301700,188309090818,1), (7625819,339448461584,0), (8361299,346843048784,1), (8644799,185086453784,0),
  (9931619,77734586084,1), (10631819,55757217209,1), (11210519,154430715209,0), (11632619,185053865459,0), (11907000,354247854193,1), (12049319,324833091584,1),
  (12445319,104590328459,1), (12911519,261749994584,0), (13041000,138053943568,1), (13324500,173827036693,1), (14175000,281146316068,1), (14881799,219304195034,1),
  (15165299,57547600034,0), (15686820,72022096918,1), (16735619,147725420459,1), (16820820,215114469418,0), (17104320,250887562543,0), (17731019,26891861459,1),
  (18002700,266842016443,0), (18074700,110541497068,1), (18238320,34693651918,0), (18682319,138808069709,1), (19208700,253633869568,1), (20342700,37439958943,1),
  (22689119,343699756709,1), (23968019,61109602709,0), (24251519,258639290834,0), (24919319,173025810959,1), (24948000,203378722318,1), (25202819,11269215959,1),
  (25231500,239151815443,0), (26082000,346471094818,0), (26365500,22957904818,0), (27499500,166050277318,1), (27639299,125983082534,1), (28715400,351413657443,1),
  (28775700,189074422693,1), (29011320,316212341293,1), (29493119,54404307959,1), (29565900,99446653693,0), (29849400,135219746818,1), (29909700,332166795193,1),
  (30145320,100018430668,1), (30488519,292857032084,1), (30772019,131100437084,1), (31115700,318958648318,1), (31279320,243110803168,1), (32117400,62118208693,0),
  (32249700,102764737693,0), (32413320,26916892543,0), (32458799,250411232534,0), (32533200,138537830818,1), (33383700,245857110193,0), (34029119,340589052959,0),
  (34445819,121081995959,1), (35308019,57998898959,0), (38272500,88282683568,1), (38695799,284628973784,1), (38979299,122872378784,1), (39406500,231375056068,0),
  (40540500,15181145443,0), (40682819,155299737209,1), (40966319,352829425334,1), (41545019,92216640209,1), (41828519,289746328334,1), (42496319,204132848459,1),
  (42779819,42376253459,0), (42950700,181297663318,1), (43186320,308435581918,0), (44320320,92241671293,1), (45574200,346954982068,0), (46708200,130761071443,0),
  (47070119,85511345459,0), (47203319,27760883459,0), (48065519,323964069584,0), (49016819,76593994709,0), (50035799,281518270034,0), (51313500,296699834818,1),
  (52885019,89105936459,1), (53581500,223598296693,0), (53836319,201022144709,0), (54302519,358181810834,1), (54586019,196425215834,0), (54857700,246622442068,0),
  (55093320,14474077543,0), (56556299,153979416284,1), (57409200,209293997068,1), (58199400,119666228068,0), (58543319,24650179709,1), (59122019,123323677709,1),
  (59405519,320853365834,1), (64354500,145830702943,1), (64780319,58867920959,0), (65488500,288923075443,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 959572719449, [
  (22680,244608569549,0), (51840,837793111499,0), (68040,932074098299,0), (90720,217109948399,0), (97319,623794211212,0), (113400,560842712774,1),
  (119880,810294490349,0), (158760,189611327249,1), (165240,439063104824,1), (188039,252562825687,0), (204120,877076855999,0), (226800,162112706099,0),
  (249480,505845470474,1), (256079,238813515112,1), (272160,849578234849,0), (294840,134614084949,0), (317520,478346849324,0), (346799,926279043862,0),
  (362880,107115463799,0), (369360,356567241374,1), (385560,450848228174,0), (408240,794580992549,0), (414720,1044032770124,0), (414839,912529733287,1),
  (430920,79616842649,0), (453600,423349607024,0), (460080,672801384599,0), (498960,52118221499,1), (505440,301569999074,1), (505559,541298347762,0),
  (521640,395850985874,1), (567000,24619600349,0), (573599,527549037187,0), (612360,712085129099,1), (635040,1055817893474,0), (657720,340853743574,0),
  (664200,590305521149,1), (680400,684586507949,0), (709560,219074135624,1), (725760,313355122424,0), (732359,142568341087,1), (748440,657087886799,0),
  (793800,285856501274,1), (816480,629589265649,0), (822960,879041043224,1), (823079,830033869837,0), (839160,973322030024,1), (845640,164076893324,0),
  (861840,258357880124,0), (884520,602090644499,0), (891119,816284559262,0), (907200,945823408874,1), (929880,230859258974,0), (959040,824043800924,1),
  (981839,445053173737,0), (1020600,547093402199,0), (1043280,890826166574,1), (1049760,81581029874,1), (1049879,431303863162,0), (1065960,175862016674,0),
  (1072440,425313794249,0), (1088640,519594781049,0), (1111320,863327545424,1), (1156680,492096159899,0), (1179360,835828924274,0), (1208520,370316551949,1),
  (1208639,46323167062,0), (1224720,464597538749,1), (1247400,808330303124,1), (1270080,93366153224,0), (1315440,780831681974,1), (1321920,1030283459549,0),
  (1338120,65867532074,1), (1360800,409600296449,0), (1367399,720039385237,0), (1406160,38368910924,0), (1412640,287820688499,1), (1428840,382101675299,0),
  (1451520,725834439674,1), (1458119,348807999712,1), (1474200,10870289774,0), (1496880,354603054149,0), (1503360,604054831724,0), (1519560,698335818524,1),
  (1526159,335058689137,1), (1542240,1042068582899,1), (1594080,920288974949,1), (1610280,1014569961749,1), (1616879,1022524217887,0), (1632960,299605811849,0),
  (1655640,643338576224,0), (1662120,892790353799,0), (1684919,1008774907312,0), (1701000,272107190699,0), (1723680,615839955074,1), (1746360,959572719449,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 577345963037, [
  (242881,556476238774,0), (979981,948113840899,0), (3572100,655735697537,1), (3644881,705790018774,1), (4082400,666934231037,0), (5103000,689331298037,0),
  (5987520,277598549687,1), (6590160,44455747487,1), (7897381,892432243774,1), (8634481,206210996524,1), (8675100,767721032537,0), (8869381,627133652524,0),
  (9049320,344789750687,0), (10448881,1004417578774,1), (11090520,389583884687,1), (13122000,403368746162,0), (14288400,890904901037,1), (17724420,535164820187,0),
  (17860500,969294635537,0), (17989981,616823891524,1), (23092981,840794561524,1), (23848020,669547222187,0), (23943481,878123006524,1), (24178381,221186813149,0),
  (26494981,990108341524,0), (26608381,635799184399,0), (26909820,736738423187,1), (27930420,759135490187,0), (30860881,822441409399,1), (30982500,795317418662,1),
  (33193681,616868330149,1), (34262881,971755189399,0), (36605520,949510559687,0), (37115820,960709093187,1), (38401981,434847722149,1), (39252481,472176167149,0),
  (41066881,192523900024,1), (41188500,1019288088662,1), (41708520,1061495894687,0), (42218820,1072694428187,1), (43504981,658818392149,1), (44396100,473759528162,0),
  (45927000,507355128662,1), (46056481,770803727149,1), (46906981,808132172149,0), (48502681,210921490774,0), (48607981,882789062149,0), (48721381,528479905024,0),
  (49571881,565808350024,0), (50009400,596943396662,1), (51030000,619340463662,1), (52517160,1052323762487,0), (54466020,263600382812,1), (54561481,66229327774,0),
  (54602100,697730198162,0), (54796381,487151983774,0), (54976320,274798916312,0), (55112400,708928731662,1), (57112981,178214662774,0), (58813981,252871552774,0),
  (59049000,333377911787,1), (59777881,1013749690024,0), (60215400,820914066662,1), (63651420,465173985812,1), (63787500,899303801162,0), (63811681,882833500774,1),
  (63916981,476842222774,0), (64672020,487571052812,1), (64880881,159861510649,1), (66581881,234518400649,1), (69870481,738141337774,0), (70377660,366413585612,0),
  (71466181,140930656399,1), (71684881,458489070649,1), (72421981,850126672774,0), (72462600,11820021287,0), (72972900,23018554787,0), (74017681,252915991399,0),
  (75086881,607802850649,0), (77565600,123805356287,1), (78075900,135003889787,0), (79225981,70895383399,1), (80076481,108223828399,1), (80311381,529146484399,0),
  (81648000,213393624287,1), (81777481,182880718399,1), (81890881,906430410649,0), (82532520,879519725312,1), (83042820,890718258812,1), (85179481,332194498399,0),
  (86614920,969107993312,1), (86880481,406851388399,0), (87115500,949297254287,1), (88238160,758362258112,0), (90395881,201856011274,1), (90697320,1058696261312,1),
  (90833400,414967227287,0), (91717920,3234478937,1), (94534981,742807393399,0), (94648381,388498236274,0), (95936400,526952562287,0), (97199881,500483571274,0),
  (98050381,537812016274,0), (98444160,982332928112,1), (100393020,193609548437,1), (100903320,204808081937,0), (104475420,283197816437,1), (104635681,518881162024,1),
  (104740981,112889884024,0), (105704881,873768021274,0), (109578420,395183151437,0), (109714500,829312966787,1), (110599020,417580218437,0), (110694481,374188999024,1),
  (110929381,795111655024,1), (112395481,448845889024,0), (115702020,529565553437,0), (116304660,296422751237,1), (117498481,672816559024,0), (117733500,543350414912,0),
  (118348981,710145004024,1), (118763820,596756754437,1), (121013881,467821181899,1), (122836500,655335749912,0), (123356520,697543555937,0), (124002900,65013055412,0),
  (127575000,143402789912,0), (127817881,766448741899,0), (128459520,809528890937,0), (128554981,80227494649,1), (128668381,803777186899,1), (129062160,576386088737,1),
  (132807481,266869719649,1), (133042500,879306419912,1), (135253681,784846332649,1), (136322881,61874342524,1), (136760400,344976392912,1), (137644920,1011102493937,0),
  (137781000,367373459912,0), (141217020,11633379062,0), (141353100,445763194412,0), (141863400,456961727912,1), (142908181,42943488274,1), (143126881,360501902524,0),
  (143863981,752139504649,0), (143977381,397830347524,0), (146456100,557748529412,1), (146830320,134817247562,0), (148966981,976110174649,0), (149201881,319173981274,1),
  (150402420,213206982062,0), (150538500,647336797412,1), (150903000,193396243037,0), (151423020,235604049062,1), (151518481,10236660274,1), (153219481,84893550274,1),
  (153332881,808443242524,0), (154620900,736925065412,1), (158217181,714855498274,1), (158322481,308864220274,0), (159286381,1069742357524,1), (160608420,437177652062,1),
  (160873981,420849555274,1), (162231660,226431916862,1), (164275981,570163335274,0), (164510881,991085991274,0), (164826900,960895735412,1), (166827481,682148670274,0),
  (168528481,756805560274,0), (168641881,402496403149,0), (169283520,627552721562,1), (169492381,439824848149,1), (169929900,1072881070412,0), (173526181,308908658899,1),
  (173631481,980776230274,0), (174386520,739538056562,0), (174481981,1018104675274,0), (174716881,361168481899,0), (176296381,738452408149,0), (178468920,829126324562,0),
  (179489520,851523391562,1), (179819881,585139151899,0), (180092160,618380589362,0), (181399381,962423078149,1), (182551320,918714592562,0), (182687400,274985558537,0),
  (183732181,756849998899,0), (183837481,350858720899,1), (184801381,33878008774,0), (185195160,730365924362,1), (187790400,386970893537,1), (191605381,332505568774,0),
  (192247020,53627879687,0), (192757320,64826413187,1), (192849660,898343926862,1), (196465500,577345963037,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 1223973980776, [
  (89759,3192025453313,1), (1507259,316179836438,1), (2963520,707763062476,1), (4154220,1308751026976,0), (5192759,1246280257688,1), (5386619,1510775991113,0),
  (5929859,1432300341938,1), (11032859,2720131694438,0), (11713259,2891842541438,1), (13812239,2990413336838,1), (16135859,774386498813,0), (18915239,1044668141213,1),
  (20824020,21852885601,1), (24018239,2332499493713,0), (28050419,763229441363,0), (29121239,386754298088,1), (30164400,2436837372901,0), (33153419,2051060793863,1),
  (34303500,214550613901,0), (38256419,105315598238,1), (48024900,1750927196026,0), (51977819,334574464613,0), (58968119,2098698999863,1), (62101620,2532501882226,1),
  (64071119,152953804238,1), (65294759,246189002063,0), (65673720,1101889227601,0), (72042059,1948988234813,0), (74820359,2650140860063,1), (77599739,2920422502463,1),
  (82702739,974677306838,0), (83534220,415979050726,0), (86734919,2638983802613,1), (91837919,693238606988,0), (95353319,1580411316488,1), (96940919,1981069959488,1),
  (101606400,2926773213526,0), (104781600,2373690086776,0), (105559319,922497473363,1), (110126520,3059455097476,1), (110662319,2210328825863,1), (111857760,2064983846626,0),
  (115683120,474771351601,0), (119466900,2240863036651,0), (122755619,2028708165488,0), (123298859,1950232516313,1), (128401859,4487320688,1), (129718260,1379073669751,0),
  (130726559,591166047938,0), (131181239,274768963088,0), (133543620,3022437722851,0), (135829559,1878997400438,0), (137115720,1591825068226,0), (137327400,1554952859776,0),
  (140932559,3166828752938,0), (141466500,2566242648901,0), (145419419,1281161615738,0), (151404120,2336527545976,0), (155625419,623247772613,1), (160744500,1517935485151,0),
  (164898720,1602712531351,0), (171234119,1328799821738,0), (176337119,2616631174238,0), (178605000,832025308276,1), (181568520,315814389976,0), (184308059,1179089056688,0),
  (194514059,521175213563,0), (199429020,2863480761226,0), (200619720,230892177601,1), (204103919,3156915976988,1), (208769400,2044888700401,1), (209206919,1211170781363,0),
  (211531619,1797849508613,1), (211944600,1491805573651,0), (212908500,3056178489526,1), (217825319,152598295238,0), (219412919,553256938238,0), (222846120,2826463386601,0),
  (226629900,1358978523526,0), (235021619,1258808987363,0), (236881260,497189156626,0), (242482259,2926060282688,1), (242992559,3054843417938,0), (244278720,709940555101,0),
  (247665600,119985219901,1), (248550239,792701137463,1), (248629500,1684358135776,0), (249002759,1338046018313,0), (250047000,1321961148901,1), (253653239,2080532489963,0),
  (254741760,3044855527876,1), (262350900,3220734717901,0), (262788419,1799093790113,0), (265526100,2667651591151,0), (267891419,3086925142613,1), (267907500,636050972026,0),
  (270216119,440027321738,0), (270871020,119840053726,1), (272061720,720828018226,0), (272994419,1141179946988,0), (275319119,1727858674238,0), (279999720,2571696749476,0),
  (285768000,3183717343276,1), (288603119,1846731996113,0), (288731520,2667506424976,1), (301677059,1697021231063,0), (302584259,1925969027063,1), (306780059,2984852583563,0),
  (308323260,987124997251,1), (311883059,1039107387938,0), (315720720,1199876395726,0), (321472919,441271603238,1), (326183760,301214820376,1), (326575919,1729102955738,1),
  (333581220,513966218851,0), (333792900,477094010401,0), (337932000,1488383799526,0), (339349500,1125986812651,0), (343503720,1210763858851,1), (344044260,2848881191626,1),
  (351441720,3061632590101,0), (351653400,3024760381651,0), (352390619,1776741161738,1), (354748259,2156161104563,0), (355792500,802473622651,1), (357210000,440076635776,0),
  (359851259,210415908938,1), (361364220,524853681976,1), (361904760,2162971014751,0), (365464559,1627030396688,0), (365730120,572758519726,0), (369513900,2338850204776,0),
  (370794359,2972098698188,1), (375070500,2987743007026,0), (378034020,2471532088726,0), (379224720,3072520053226,1), (387585119,957959496113,1), (390549600,1099856901151,1),
  (392688119,2245790848613,0), (395894520,1785621911851,1), (413755020,1099711734976,0), (414850259,1156069848938,0), (415486260,105240484126,0), (419311620,1748604537226,0),
  (422883720,317991882601,1), (423095400,281119674151,1), (423638759,140425074563,0), (425056259,498156005813,0), (427234500,1292409463276,1), (429478859,1614276511313,0),
  (432806220,1014789522601,0), (433346760,2652906855376,0), (437172120,1062694360351,0), (440744220,2865658253851,1), (440955900,2828786045401,0), (441166619,1545882504863,1),
  (446269619,2833713857363,1), (451372619,887968661738,0), (455032620,376784183476,1), (458816400,2142875868526,0), (467014259,1386261926438,1), (467336520,2275557752476,1),
  (468527220,2876545716976,1), (476465220,1493837900101,0), (477220259,728348083313,0), (478637759,1086079014563,1), (479852100,903882564901,0), (486387720,2190635540101,1),
  (488163359,256454324438,0), (493266359,1544285676938,1), (497712600,217972388026,0), (499851119,188060317988,0), (500094000,1419948317026,0), (504954119,1475891670488,1),
  (508696319,2420301328988,0), (510057119,2763723022988,1), (512397900,85145337901,1), (513799319,474556133363,1), (524005319,3050218838363,0), (526474620,866720024101,1),
  (530801759,1316271092063,0), (532219259,1674002023313,0), (533433600,2079728582401,0), (534397500,410524950151,1), (535904759,2604102444563,0), (537322259,2961833375813,1),
  (539969220,132905009476,1), (540509760,1771022342251,0), (541007759,658357248938,1), (542425259,1016088180188,0), (546847859,2132208685688,1), (548118900,1946901532276,0),
  (549627239,2402490328088,1), (551950859,186463490063,0), (552258000,2958191321401,0), (554730239,456745132463,0), (562195620,2728476218476,0), (563865419,175306432613,0),
  (571536000,1909884157651,1), (574499520,1393673239351,1), (583839900,575081178526,1), (589396500,1223973980776,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 1031137330624, [
  (2222759,955918727387,1), (4106160,2948151473899,0), (4336740,1220010374599,0), (4577699,1702218033062,1), (5103000,793168493749,0), (7098840,1260582839224,1),
  (9209160,2710182637024,0), (11721899,1858997502062,0), (14220479,1301331271787,1), (17278499,1621650805937,1), (20083259,1347867399887,0), (25485840,1634978254849,0),
  (27356940,1871080669474,0), (29961360,2389158010024,1), (30588840,1397009417974,1), (35138999,2013599478437,1), (37520399,988000452062,0), (42609240,1052032372099,1),
  (43375500,625190491249,0), (46687860,1070219620024,0), (47712240,814063535224,0), (48478500,387221654374,0), (50474340,854635999849,0), (52584660,2304235797649,0),
  (60579360,961344988774,1), (60963959,2604280644512,1), (68861340,1229031415474,1), (76019699,36436174937,0), (78099660,1114391613274,0), (78824459,2996229317012,0),
  (85344959,1496870109512,1), (88720499,3189445495937,1), (91087740,408116695849,1), (91525259,2915662089887,1), (91854000,3214851363124,0), (96684959,154601441387,1),
  (99479340,3034794942349,1), (101024399,585164316437,1), (103205459,1888818782012,1), (104351760,1291390656649,1), (106580999,347817620312,0), (109004940,1297155827599,1),
  (109385759,74034214262,0), (109454760,1053421819774,1), (109782659,2597748166637,0), (118884899,977112988937,1), (121383479,419446758662,1), (121475160,708444773899,1),
  (124441499,739766292812,1), (127246259,465982886762,1), (136745399,1369061661437,0), (139243979,811395431162,0), (144683399,106115938937,0), (145106759,857931559262,0),
  (147330360,149451310024,1), (147727260,885443817274,0), (154605899,1761010333937,0), (159978240,2045902220224,1), (160744500,1619060339374,0), (162543899,498064611437,1),
  (162740340,2086474684849,0), (164056860,2064089468149,1), (164850660,302497934524,0), (165322199,1996179537437,0), (174647459,223036923887,0), (182998440,2696972515099,0),
  (185987459,2114344803887,1), (186230340,2222901263599,0), (190705860,2977081018774,0), (192507959,614985596387,0), (192825479,1987241448662,1), (195883499,2307560982812,0),
  (198264899,1281961956437,0), (199085159,1323914981012,0), (201043199,2780076882437,1), (202329360,1896111465649,1), (210685979,2379190121162,1), (213743999,2699509655312,0),
  (216548759,2425726249262,1), (216945659,1715863653512,0), (221720760,2285260504774,1), (226047899,95228475812,0), (228546479,2771138793662,0), (234409259,2817674921762,1),
  (239568959,56614273262,1), (241626240,1471977378349,0), (246406979,3163087466162,1), (246729240,1234008541474,1), (247495500,807166660624,0), (251846399,2457807973937,1),
  (252269759,3209623594262,1), (254624699,722346351812,0), (257429459,448562945762,0), (259596360,1381289995024,0), (264646440,2123047673224,1), (270527159,2891709671012,0),
  (275289959,840511618262,1), (276322860,62351605024,0), (277116660,1534336619524,0), (281810459,2574728958887,1), (285185999,1033727797187,1), (290345699,1506243696812,1),
  (299670959,2966677631387,1), (299988479,1105356935537,0), (302971860,975343155649,1), (305427899,400077443312,0), (305851259,1151893063637,1), (306248159,442030467887,1),
  (308074860,737374318774,0), (308471760,1473366826024,0), (314595360,3127950150649,0), (315619740,2871794065849,0), (316386000,2444952184999,1), (317848979,1497305608037,0),
  (320722740,2633825228974,1), (323288399,792026115812,0), (341871840,3048793109224,1), (343927199,2682089714312,0), (346974840,2810824272349,1), (351071399,2838869183312,1),
  (357970860,2722003311274,1), (358995240,2465847226474,0), (359009399,1575923460812,1), (361787699,3074038386812,0), (363073860,2484034474399,1), (364098240,2227878389599,0),
  (364592459,2800254980762,1), (366860340,2268450854224,1), (377362260,3111152350399,1), (382465260,2873183513524,1), (387118440,2878948684474,1), (388588860,1294190290024,0),
  (389290979,3065100298037,0), (392348999,151843284062,1), (394485660,2528206467649,1), (395153759,3111636426137,0), (400313459,350575777637,0), (402370740,2059900387099,0),
  (404652899,781138652687,1), (407473740,1821931550224,1), (410209499,543791956562,0), (410235840,1862504014849,0), (415865340,1215033248599,1), (420340860,1969213003774,0),
  (425011979,615421094912,1), (425840760,2467236674149,0), (428069999,935740629062,1), (430451399,3143718150812,1), (430874759,661957223012,0), (431964360,888243450649,1),
  (432988740,632087365849,1), (433755000,205245484999,0), (435750840,672659830474,0), (437861160,2122259628274,0), (442964160,1884290791399,1), (449132159,344043299762,0),
  (451090199,1800205201187,0), (459240840,809086409224,0), (466595759,1445854568012,1), (471755459,1918370467637,1), (472027500,37267482499,1), (475339860,482296611274,0),
  (476364240,226140526474,0), (477130500,3032875193749,1), (478275959,419011260137,1), (479126340,266712991099,1), (481236660,1716312788899,0), (484229340,28744154224,0),
  (484853159,1127940644762,1), (486339660,1478343952024,0), (486811199,2584102546187,1), (489231360,373421980024,1), (494281440,1115179658224,0), (494731260,871445650399,1),
  (501893399,1477936292687,1), (502316759,2229751913012,0), (502616340,403139569849,0), (511815899,3132830687687,0), (518715360,76349771899,0), (519739740,3053770235224,0),
  (519753899,1869884965187,0), (520177259,2621700585512,0), (527604840,2856373862974,0), (533003760,703467647899,1), (537656940,709232818849,0), (537709860,2963082851899,0),
  (538037759,3013649258012,0), (538434659,2303786662262,0), (543197459,252588609512,0), (547536899,683151484562,1), (549717959,1986805950137,1), (563115240,2647823395849,1),
  (567578459,2378754622637,1), (571506840,2040925094224,0), (573758759,563970054887,1), (576113699,1310269360562,1), (581085360,2557136012524,0), (581482260,59551971649,1),
  (583257899,1467048829562,1), (586135440,65317142599,0), (588814499,1229702133437,0), (589396500,1031137330624,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 13856953331464, [
  (313621,11323734089153,1), (1164121,9018702610403,1), (1332421,3891853007528,1), (3033421,13293955091903,1), (4566240,3932647039564,1), (7662960,8766332070739,0),
  (7941121,4663791424778,0), (8343360,7844319479239,1), (8756640,2924941966189,0), (9669121,13992717906653,1), (10687921,6560836825028,1), (11538421,4255805346278,1),
  (12595860,2081740782364,0), (12757500,10581382282714,0), (12801240,2114811019564,1), (13859640,10022012571814,0), (14277960,9143764125739,0), (16446121,9637806721028,1),
  (17018460,10100823979489,1), (17323621,7259599639778,0), (17698860,9178811387989,0), (18757260,3073847898364,1), (18962640,3106918135564,0), (19380960,2228669689489,1),
  (19665421,10254279077528,0), (20043421,9229820642528,0), (21832621,9051439064153,1), (22121460,3185729543239,1), (22683121,6746407585403,1), (23215140,11356504480564,0),
  (26469421,5826192289403,1), (26679240,1991567899564,0), (27035460,5868193076989,0), (27697921,2496702375653,0), (28170421,1216129331903,0), (28548421,191670896903,1),
  (29020921,12923262895028,1), (29811240,7088826315814,0), (34708860,140661642364,0), (34914240,173731879564,1), (35824921,8495176106903,0), (35972640,8080933431814,1),
  (36675421,6190144628153,1), (37053421,5165686193153,0), (37525921,3885113149403,0), (39811860,7237732247989,0), (39973500,1725208706464,1), (40738921,9189381493778,0),
  (43022340,3198580206064,0), (43613521,6069340694903,0), (44226000,9974795051464,0), (44234460,1244650403239,0), (45180421,11164159924403,0), (45328140,9415425340564,1),
  (45558421,10139701489403,1), (45973260,8229839363989,0), (46408921,7834670010653,0), (49329000,3059700615214,0), (50094421,11858365311278,0), (51924240,5147747175814,0),
  (54913921,12808685306903,1), (57748921,5125247044403,0), (58503960,5261605845739,0), (60623521,2005206245528,1), (61339921,9405056953778,1), (61474021,13712339808653,0),
  (62190421,7100025475028,1), (63040921,4794993996278,0), (63606960,12358676451364,0), (63891421,2489962517528,1), (65208121,3592153982903,0), (66253921,10099262340653,0),
  (67441140,7474346200564,0), (67954921,5489199383153,1), (68086260,6288760223989,1), (69844921,366907208153,1), (69979021,4674190063028,1), (70905240,12121574661439,1),
  (71450460,6400641868864,0), (71545921,9769009292528,0), (72396421,7463977813778,1), (72544140,559251764314,1), (74563621,6261137800403,1), (75341340,1439477235439,0),
  (75414121,3956106321653,0), (75609421,12768246158153,1), (77633521,11953236838028,1), (78484021,9648205359278,1), (79140240,10303738641439,0), (79200421,3035891025653,0),
  (82312621,13284069966653,0), (84114421,3730096412528,1), (85719960,10417597311364,1), (87705421,8009906321903,1), (87839521,12317189176778,1), (88452000,6092636771464,1),
  (88495740,11638230550189,1), (89140860,10452644573614,1), (89406421,3399843364403,1), (89554140,5533267060564,1), (90199260,4347681083989,1), (90256921,1094811885653,1),
  (90817621,4245920221028,0), (90822960,3502502875114,0), (92351340,6413492531689,0), (92424121,13904136914153,1), (93469921,6399080230028,1), (93563460,4459562728864,0),
  (94657140,12630337666189,0), (96210421,12983921618153,1), (96344521,3279039431153,1), (97060921,10678890139403,1), (98121240,3265401085189,0), (99322621,9219935517278,1),
  (100173121,6914904038528,1), (100929121,4865987168528,1), (101124421,13678127005028,1), (103999021,10558086206153,0), (104849521,8253054727403,0), (106150860,1414494827989,0),
  (107827621,181785771653,1), (108678121,11888919334778,1), (110479921,2334945780653,0), (110573460,9433578025114,1), (110608740,9697151410189,1), (111667140,3592187920564,0),
  (112312260,2406601943989,1), (112935960,1561423735114,1), (114070921,6614755690028,1), (115668000,11248628237089,1), (115676460,2518483588864,0), (116332621,5155801067903,1),
  (116770140,10689258526189,0), (117183121,2850769589153,0), (118984921,7308961076903,0), (120234240,1324321945189,0), (121667760,3741093852739,0), (122710021,1883888799278,0),
  (124670340,4654389561064,1), (124837621,10129816364153,1), (128263860,13485580729864,0), (129589740,2658813853939,1), (133366860,6570486293614,1), (133780140,1651108780564,1),
  (134193121,12798800181653,0), (134425260,465522803989,1), (135043621,10493768702903,1), (137781000,9307549097089,0), (137824740,840977833939,1), (139528260,7562593409614,1),
  (142347240,13395407847064,1), (142698121,3760650436028,1), (142892460,7674475054489,0), (143548621,1455618957278,0), (143986140,1833084949939,0), (144021121,175045913528,0),
  (146783340,2713310421064,1), (151203121,8734665732278,0), (151675621,7454092688528,0), (152053621,6429634253528,1), (152058960,4594359891364,1), (152526121,5149061209778,0),
  (155479860,4629407153614,0), (156538260,12536608705864,0), (156805740,7814805319564,0), (157161960,11691430496989,0), (159894000,7366469957089,0), (159902460,12648490350739,0),
  (159937740,12912063735814,1), (160180621,12428107984778,0), (160996140,6807100246189,0), (161641260,5621514269614,0), (161908621,7744869424778,1), (164997000,451375520839,0),
  (165893760,13871100614614,1), (169063621,2365499804153,1), (169536121,1084926760403,1), (170996760,6956006178364,1), (171264121,10413853242278,1), (173148840,9021817626064,1),
  (173815740,12788820615814,1), (178041121,6058942056653,0), (178251840,2106723189814,1), (178891621,3753910577903,0), (178918621,3680734975403,0), (180787921,7955987456903,0),
  (182050740,10970984595814,1), (183109140,4866021106189,1), (186546121,11032957352903,1), (186924121,10008498917903,1), (186948360,4022819922364,1), (187110000,12522461422714,1),
  (187118460,3792316774489,0), (187153740,4055890159564,1), (188212140,11963091711814,0), (188274121,6349718792903,0), (188630460,11084843265739,0), (189124621,4044687314153,1),
  (191009340,12843317182939,1), (192783121,8141558217278,0), (195901621,13701941170403,0), (196465500,13856953331464,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 11819463508249, [
  (1062119,4573180500587,0), (1544400,3054181732999,1), (1701119,1916071671212,0), (1723619,6460340775587,1), (1912619,11003005151837,0), (3680100,9501530015374,0),
  (3991619,4923653123087,0), (5440619,11726416590587,1), (6165119,1115633282462,1), (7519619,5647064561837,0), (7829280,8238300873199,0), (8370119,12076889213087,1),
  (9688140,2427606008224,0), (11174580,3705072298324,0), (12384180,6736660482949,1), (12487500,2237310928249,1), (12852119,3702134074337,0), (14301900,13790775726124,0),
  (16277580,10802142903949,1), (16437600,6225958966624,0), (16636680,974081786074,1), (19018080,11759202757699,0), (20586780,4962729824449,0), (20623619,12337497060587,1),
  (21285119,212492293712,1), (21739680,8071152391699,1), (22113000,9878384368249,1), (24435119,5862740021837,1), (24876119,2450125191212,1), (25689780,12059800430074,1),
  (25793100,7560450875374,1), (27081119,13411381121837,1), (27310619,911832810587,0), (27931619,5829040731212,0), (28161119,7341657461837,0), (31468500,11212876276999,1),
  (31801140,486526868224,0), (35082119,9547195796837,0), (36028080,2721053012074,0), (37161119,3467843768087,0), (38011619,9897668419337,0), (38390580,8861063763949,0),
  (38749680,13045167687949,0), (39703500,7393302393874,1), (39996119,1546984202462,0), (40846619,7976808853712,0), (41131080,9818123617699,1), (41539619,10621079858087,0),
  (42699780,3021650684449,1), (43713119,6813060017462,1), (43852680,6130073251699,1), (44226000,7937305228249,0), (46872119,8676149370587,1), (47722619,1093808979962,0),
  (47802780,10118721290074,1), (47906100,5619371735374,0), (52055280,4356142593199,0), (53009100,12716442340999,0), (53793119,10881687705587,0), (53914140,12557612770099,0),
  (54643619,3299347314962,1), (57158280,11453213198824,0), (58171619,4022758753712,1), (58684500,2356702700749,0), (59017140,5642518333849,1), (59557619,9311300762462,1),
  (60250619,11955571766837,1), (61101119,4373231376212,1), (61816500,5452223253874,1), (62780400,4146038749249,0), (63274619,565211535587,1), (68347080,961950041449,0),
  (68890619,5434277612462,1), (70019100,3678292595374,1), (75122100,10775363200999,1), (75694500,7330717996999,1), (77513580,11893999920199,1), (77607119,8758632396212,1),
  (77733119,11787075313712,1), (79812119,5707723284962,1), (81130140,3701439193849,0), (82616580,4978905483949,1), (83929500,3511144113874,0), (85144619,3762792797462,1),
  (85357080,5935965337699,0), (87601619,6768769521212,0), (88452119,13198594172462,1), (89032500,10608214719499,1), (90485640,5035931102599,1), (90742619,2194010582462,1),
  (92065619,5968331132462,1), (92132100,1737213455374,0), (92727119,7855491407462,0), (92916119,12398155783712,0), (93181680,9344985577324,0), (94270619,2917422021212,1),
  (95099400,2386935778624,1), (95877119,13505739135587,0), (96318119,10093124304962,1), (96444119,13121567222462,1), (97168619,2510783914337,0), (97235100,8834284060999,0),
  (98523119,7042215193712,1), (99373619,13472039844962,0), (99603119,972491533712,1), (101384280,7571054918824,1), (102910500,12486709462624,0), (103243140,1760360053849,0),
  (107163119,520921039337,1), (108036119,11495014794962,1), (109453619,3528502491212,0), (109485119,4285613220587,0), (110191680,306835831699,1), (110304119,9958327142462,1),
  (110776619,7302823041212,0), (111145500,8667135579499,1), (112109400,7360951074874,1), (112573080,11091956803324,1), (112981619,4251913929962,1), (113832119,10681738581212,1),
  (114085080,4372318252699,0), (114245100,13808299357249,1), (114588119,828066002462,0), (115155119,443894089337,1), (116005619,6873718740587,1), (118314119,2306983442462,0),
  (119164619,8736808093712,1), (124451100,13990275526624,1), (125023500,10545630322624,0), (126936119,3360006038087,1), (128155500,13641150875749,0), (128164619,4862994399962,1),
  (128600280,12727046384449,0), (129015119,11292819051212,0), (129487619,8637314949962,0), (129583080,2053807057699,1), (129897119,4467589389962,0), (130459140,6916351519474,1),
  (132304680,12377921733574,0), (133258500,6726056439499,1), (134711640,1153772822599,0), (136198080,2431239112699,0), (137407680,5462827297324,1), (138938580,3388298966449,0),
  (139814640,8250843428224,1), (141183119,5494936335587,0), (141301080,9528309718324,0), (141461100,4952125780999,1), (143473619,8502517787462,1), (144041580,10485369572074,1),
  (144428400,5601848104249,0), (144796619,12276838337462,0), (146308619,6581658221837,0), (147757619,13384421689337,0), (148955580,13167833105824,0), (149049119,2389466468087,0),
  (150268500,11700071735749,1), (150713280,10785967244449,0), (151254119,13350722398712,1), (152334119,7280998738712,1), (159520680,3521748157324,0), (159894119,6829428244337,1),
  (163035119,2254669305587,0), (163574100,3011046640999,1), (164358119,6028989855587,0), (165019619,7916150130587,0), (165712619,10560421134962,1), (166154580,8544290432074,0),
  (166541400,3660768964249,1), (167886119,6752401294337,1), (168169619,13566397858712,1), (168610619,10153783028087,0), (168677100,10108117246624,0), (168736619,13182225945587,1),
  (169249500,6663472042624,0), (170815619,7102873916837,1), (171895619,1033150256837,0), (172826280,8844888104449,1), (177484500,2843898159499,0), (178605119,8163920153087,0),
  (178816619,3238688591837,1), (178937640,11283779584474,1), (179478119,5125848866837,0), (180424080,12561245874574,1), (181746119,3589161214337,0), (181777619,4346271943712,0),
  (183069119,7363481764337,0), (184581119,1668301648712,1), (185274119,4312572653087,0), (185527080,5646151438324,0), (185687100,1069967500999,0), (186840000,4178390068249,0),
  (187447619,504552812462,0), (190790100,8167038106624,0), (190989180,2915160926074,0), (192906900,9969276169249,0), (193370580,13700281897699,0), (193914119,11803443540587,0),
  (194939280,6903808964449,0), (195893100,1251943670374,1), (196204619,798859950587,1), (196465500,11819463508249,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 4718735341436, [
  (26025300,14108705681186,1), (29087100,4827921043061,0), (46505221,2526504395647,0), (48036121,18467616832897,0), (49567021,9186832194772,1), (51097921,25127944632022,0),
  (52050600,23498676020936,0), (55112400,14217891382811,0), (81715921,16065531397147,0), (116926621,4382661323272,1), (118457521,20323773760522,1), (122472000,11815805947061,0),
  (125533800,2535021308936,1), (148497300,21205776286811,1), (198828948,14386943482391,1), (207249721,11698103332147,1), (208780621,2417318694022,0), (218918700,9522906212936,0),
  (242460421,15233258272,0), (243991321,15956345695522,1), (260253000,22952747512811,1), (310584648,18426814442516,0), (312303600,16510791116936,1), (353637900,4718735341436,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 24067653259882, [
  (1530900,14786868621757,1), (1911719,4261149042266,0), (7048739,740516752091,1), (7246260,18812181488332,1), (10308060,250612212082,1), (32148900,5724455386882,0),
  (33679800,21665567824132,1), (35210700,12384783186007,1), (35897699,9698596983191,1), (40245660,917858166457,0), (42361499,18130159497566,0), (43246019,17690990342141,1),
  (58861199,3147454885691,0), (59841180,18322059005482,1), (60732299,12889245819566,0), (67359600,19263482388382,1), (68890500,9982697750257,0), (69271319,1859063606516,1),
  (72333119,17800176043766,0), (73925460,23737669806082,0), (75456360,14456885167957,0), (77470139,14279543753591,1), (83695799,6338103722066,0), (93520980,15919973569732,1),
  (96582780,22580301368857,1), (97569360,905726421832,1), (107605260,21335584370332,1), (109721099,15728074061816,0), (110667060,2774015094082,0), (113667419,6008120268266,0),
  (128731680,4237103495857,1), (129282599,16686481887191,1), (130262580,20178215933107,0), (131249160,23725538061457,1), (131793480,10897431294982,1), (134310960,5163968785207,0),
  (138808199,15837259763441,1), (144346860,371929658332,0), (144829739,11877458317841,1), (145877760,16313042095582,1), (159213600,17298139759132,1), (165718019,24788060947766,1),
  (166459860,12042667987582,0), (167990760,2761883349457,1), (169521660,18702995786707,1), (170855039,21267428657591,1), (180142499,4045203987941,0), (194424300,5615269685257,1),
  (195955200,21556382122507,0), (196880339,5435501921966,1), (199703999,5003611813316,0), (203201460,16300910350957,0), (210114119,3715220534141,0), (212189339,9475372882091,0),
  (225729299,14393582153066,0), (229635000,19154296686757,0), (233077619,22385975512016,0), (236139419,13105190873891,1), (238214639,18865343221841,0), (241276439,9584558583716,1),
  (247502099,1643118552191,0), (250563899,17584230989441,0), (251754599,23783552492816,1), (254265480,25091572506232,0), (255796380,15810787868107,1), (257327280,6530003229982,1),
  (258313860,10077325358332,0), (271411560,11945614030582,0), (276589199,1752304253816,1), (277779899,7951625757191,0), (287945280,22689487070482,1), (293088899,11991496717316,1),
  (296150699,2710712079191,1), (303499019,10703105438141,0), (303560460,18824313232957,1), (305091360,9543528594832,0), (305574239,16463257786091,1), (306622260,262743956707,0),
  (308636039,7182473147966,1), (317923499,15182145553691,1), (318427200,10528626258382,1), (322175999,12100682418941,1), (324686880,1725832358482,1), (327204360,21214266924082,1),
  (331599539,631331050466,0), (332586119,10812291139766,1), (334661339,16572443487716,1), (343948799,24572115893441,1), (345139499,5549540321441,1), (353637900,24067653259882,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 10531158177656, [
  (3061800,1250373539531,0), (5137020,7010525887481,1), (8198820,22951638324731,1), (13073400,24550255645031,0), (14395201,22570434216562,0), (15926101,13289649578437,0),
  (18987901,19949977377562,0), (25821180,23902767103331,1), (36780361,15216170624887,0), (39842161,21876498424012,0), (41373061,12595713785887,1), (42087481,9946140759787,0),
  (43618381,665356121662,0), (49605901,10887564142687,1), (51136801,1606779504562,1), (54407700,12758199869531,0), (57187620,568569491606,1), (73521961,19474412988262,1),
  (74139181,3802278660412,0), (74809980,1519698270206,1), (75670081,19743391097662,0), (77298181,23485167761287,1), (78829081,14204383123162,1), (80433000,22148170209281,1),
  (83494800,12867385571156,1), (96446700,8238258443531,0), (98521920,13998410791481,1), (107818981,1400193224662,0), (109349881,17341305661912,1), (109520100,22257355910906,0),
  (110977981,21083082325537,0), (112508881,11802297687412,1), (114039781,2521513049287,0), (119206080,5668754931956,1), (124547220,23388381131231,1), (124829100,1075329795656,1),
  (127609020,14107596493106,0), (138398101,2261893714312,0), (139929001,18203006151562,1), (141459901,8922221513437,0), (143029681,14939220226162,1), (148497300,1796302047656,1),
  (150572520,7556454395606,1), (150854400,10465300135406,0), (160783261,20129527198012,1), (162314161,10848742559887,0), (165375961,17509070359012,1), (166868100,21777285445031,0),
  (168194880,8507583174206,0), (168943320,2315540717606,1), (173608801,15800920715812,0), (176670601,22461248514937,0), (186565680,3266669496206,0), (189831600,15226143347531,0),
  (192893400,5945358709406,0), (194968620,11705511057356,0), (200586661,5826200285137,1), (201301081,3176627259037,1), (208819501,4118050641937,1), (210350401,20059163079187,1),
  (211881301,10778378441062,1), (215652780,3375855197831,1), (218918700,15335329049156,1), (220993920,21095481397106,0), (234883681,12973877596912,0), (241678080,12765825537581,0),
  (247019220,5263554661481,0), (260253000,3543273273656,0), (262328220,9303425621606,1), (265390020,22640983481,0), (270094381,1291007523037,0), (270191581,14313568824787,0),
  (271722481,5032784186662,0), (273253381,20973896623912,0), (273326400,17562370741031,1), (286278300,12933243613406,0), (288353520,18693395961356,1), (291415320,9412611323231,0),
  (299142601,11433492650812,1), (303774181,24110819162662,0), (305975880,19644524739956,0), (312303600,22323213953156,0), (314378820,2861469225731,0), (317440620,18802581662981,0),
  (332822401,9031407215062,1), (334353301,24972519652312,1), (335884201,15691735014187,1), (338984881,12427949088787,0), (340686000,15160285305281,0), (353637900,10531158177656,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 14478571661933, [
  (3424680,22715217479333,1), (3858840,6817548241883,0), (5295780,21647623952333,1), (7654500,40683140051933,0), (7873319,38695096830079,1), (11513340,33022116631883,1),
  (15309000,24851213316308,1), (15867900,22894536218933,1), (21092400,10086880107683,1), (23182319,22863170094454,1), (26822340,1358263160633,0), (30618000,35223854970683,0),
  (31055519,25530420805579,0), (36401400,20459521762058,1), (38272500,19391928235058,0), (42131340,11730904815008,1), (45927000,3560001499433,1), (46364519,9698494069954,0),
  (46534619,24935965318954,0), (51710400,30832163416433,0), (54019019,22800778264954,1), (54189119,38038249513954,0), (59364900,15000236680808,1), (61236000,13932643153808,0),
  (61843619,9104038583329,0), (74673900,25372878335183,1), (76545000,24305284808183,0), (76982519,20071135724329,0), (77152619,35308606973329,0), (87358619,24753989149579,0),
  (88058340,812334652508,0), (94065300,10487227680308,0), (102667619,8922062413954,1), (107770619,3644753502079,1), (110322119,22024346608954,1), (112118580,33306230536958,1),
  (117028800,5027942599058,1), (119773080,17474303801333,1), (125631119,6192419873329,0), (133285619,19294704068329,0), (138388619,14017395156454,1), (139992300,41605152643433,0),
  (142736580,12015018720083,0), (153697619,40221963546454,1), (155350019,8086705141204,1), (156249119,16565061527704,0), (163903619,29667345722704,0), (165700080,6555733638833,0),
  (169006619,24390036810829,0), (171388019,27532158668704,1), (171653580,22266342928208,0), (176661119,37492321005829,1), (179212619,13835418987079,1), (181009080,16928375293208,0),
  (184315619,8558110075204,1), (185968019,18459346795579,0), (186697019,11700231933079,1), (194521619,40039987377079,1), (199454519,19525207216204,0), (201277019,2627420059954,0),
  (202006019,37904800323079,0), (202176119,11105776446454,1), (204312780,30382480082333,1), (207230400,5424823958933,0), (207279119,5828467534579,0), (209660519,8970589392454,0),
  (209830619,24208060641454,0), (214763519,3693280480579,1), (217315019,22072873587454,1), (217580580,11347772765708,0), (217750680,41822715263708,1), (219621780,40755121736708,1),
  (222418019,16795564675579,1), (222539400,15797465613308,0), (222588119,32033035924579,1), (225139619,8376133905829,1), (225405180,25990788528083,1), (229853819,40332882354454,0),
  (231895019,13000061714329,1), (232624019,6240946851829,1), (232889580,21720414420083,0), (237727019,963637939954,0), (237848400,26170107267683,0), (240278519,19343231046829,0),
  (240448619,34580702295829,0), (240714180,36363430182458,0), (247933019,32445515241829,0), (253036019,27168206329954,0), (255587519,3511304311204,1), (257894280,3631983184208,1),
  (263507580,429202603208,1), (267907500,6835572548183,0), (270896519,29715872701204,1), (275780819,34873597273204,1), (276120900,31083463840808,0), (281345400,18275807729558,0),
  (283216500,17208214202558,0), (283654019,37540847984329,1), (286641180,25444860019958,1), (288512280,24377266492958,0), (291089819,19041670537579,0), (291308519,8606637053704,1),
  (294729840,35751759172508,0), (296654400,28648449383933,1), (298525500,27580855856933,0), (301950180,35817501674333,1), (306180000,11748929121308,0), (306398819,3209743801954,0),
  (306738900,9792252023933,1), (310038840,4087905701258,1), (314053319,16312027996954,1), (314272019,5876994513079,1), (325347840,14460547355633,1), (327272400,7357237567058,1),
  (329143500,6289644040058,1), (329751119,5282539026454,0), (333002340,40665115745633,1), (337235519,3147351972454,1), (342581400,17729879221433,0), (344452500,16662285694433,1),
  (345060119,31487107416454,0), (354318300,18676155302183,0), (357890400,28102520875808,1), (359761500,27034927348808,0), (363620340,19373903928758,0), (368023619,28757464875829,1),
  (372371580,41495158158833,1), (377281800,13216870220933,0), (378229619,18202847052079,0), (384936300,39421438610933,0), (390987119,26027822335204,0), (394238340,40119187237508,1),
  (398641619,39130106530204,1), (400245300,7757585139683,1), (402989580,20203946341958,0), (408847619,28575488706454,1), (424156619,12743561970829,0), (431811119,25845846165829,1),
  (433607580,40949229650708,1), (439561080,14623343814458,1), (444568619,33670821448954,0), (448916580,9285376179458,1), (453826800,23043583367183,0), (453875519,14637847238704,0),
  (456571080,35489944569458,1), (459877619,17838894713329,1), (462429119,36218487820204,0), (464225580,19658017833833,1), (470083619,7284276889579,1), (477568019,5149089835579,0),
  (479874780,6907554232958,0), (484493519,25010488893079,0), (485488080,3704773651958,1), (492877019,31353658225579,1), (495183780,17280195887333,1), (500701619,17656918543954,1),
  (505634519,39178633508704,1), (505804619,12379609632079,1), (508186019,15521731489954,0), (508451580,40281983696333,1), (510492780,27652837541708,0), (513070319,20679456061954,1),
  (516010619,1824991808329,1), (516106080,24450056960708,1), (520943519,23346706773079,1), (521113619,38584178022079,0), (522766019,6448919616829,1), (523930680,39093072723083,0),
  (525801780,38025479196083,0), (528719400,13067823072683,1), (528768119,9649967091454,0), (531149519,12792088949329,1), (531415080,34822698615083,1), (536252519,7514780037454,0),
  (538075019,32653488006829,0), (538804019,25894373144329,1), (539069580,18990771879458,0), (539239680,7429219251833,0), (541110780,6361625724833,0), (543688319,31052097716329,0),
  (553384019,16821561271204,0), (554113019,10062446408704,1), (554378580,29363413533833,1), (556419780,16734267379208,1), (559337400,33813106381433,1), (562203180,1969934170583,1),
  (564074280,902340643583,1), (566433000,19937856743183,0), (566870519,17887421691829,1), (569422019,36267014798704,0), (569857680,28174502560583,1), (574306319,41424739370704,0),
  (574646400,2149252910183,0), (577512180,12342575824958,1), (579870900,31378091924558,0), (581742000,30310498397558,1), (581960819,12490528440079,0), (582179519,2055494956204,1),
  (589396500,14478571661933,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 23024186220016, [
  (5351519,46505211841733,0), (10206000,7556211823141,1), (12231119,41088336021608,0), (29079119,22213252245983,0), (37308600,3738134040391,1), (45760680,49238128197316,0),
  (58290840,36925645759291,0), (64585080,10935721853191,1), (74525519,27679232746733,0), (74791080,50438548774441,1), (83597519,51343911524858,1), (91347480,9465603260941,0),
  (101893680,46620470991691,0), (118438319,43672753135733,1), (124629840,18840014156791,0), (127332119,28687515522233,1), (130924080,47820891568816,0), (137274480,22315920452191,1),
  (158026680,44002813786066,0), (160218119,25144423950983,0), (163296000,50390602460641,1), (170556840,31690331348041,1), (176851080,5700407441941,0), (177066119,6269340175358,1),
  (185166119,48994189602233,1), (190398600,46572524677891,1), (191139480,17027724077191,1), (200086319,36771656866358,1), (200604600,31104550281016,0), (205189319,19161962937608,1),
  (207203519,9593601144233,0), (214083119,4176725324108,0), (219429000,47772945255016,0), (219677519,21518483969858,1), (226557119,16101608149733,1), (227615519,49096428065483,0),
  (231584519,35399999454233,1), (236687519,17790305525483,1), (240521400,12141078080266,1), (256737600,28486893075391,0), (263817119,36729351295358,0), (266425319,27728841065108,0),
  (272322000,25634288859391,0), (273542519,550785342983,1), (275319119,12743603451608,1), (275562000,45155288049391,1), (277020119,6873705475358,1), (280422119,50104710840983,1),
  (284014080,35684480888191,0), (288851519,2692504874858,1), (306428519,51978495089858,1), (308205119,9200511880358,0), (311116680,31866403105441,1), (313308119,46561619269733,1),
  (318335519,10889209256108,0), (333852840,4085946270541,1), (347684400,42125151526516,0), (353176319,3218050866983,1), (356703480,47064679487191,1), (360293519,31010796462983,0),
  (367249680,29248745899816,1), (372767519,42935679288608,1), (374544119,157696079108,0), (389985840,1468289064916,1), (409827600,16350482394766,0), (410568480,41776483112191,0),
  (411804119,20785439224733,0), (412836480,44447022281566,0), (419515319,49146036383858,0), (421529519,39577674590483,0), (423382680,26631088694191,0), (425412000,13497878178766,1),
  (426632519,21967980661733,0), (428409119,34160798770358,1), (428652000,33018877368766,1), (449744400,52357811512141,1), (451013519,47774378971733,1), (454415519,36034583019233,0),
  (461295119,30617707199108,1), (480751319,2742113193233,1), (481545000,10880220973141,0), (484785000,30401220163141,1), (486243119,54467472850358,1), (487868519,30534858789233,0),
  (494991000,14933245766266,1), (501163319,42244940114483,1), (508280519,15066884392358,0), (511887600,26583142380391,1), (520754519,26991767217983,1), (522093600,11115167983516,0),
  (522531119,39184585326608,1), (527634119,21574891397858,1), (532661519,40873282702358,1), (549370080,18312755796316,1), (552582119,45424657049108,0), (553281840,28834705305541,1),
  (565926480,32310611600941,0), (567502319,33202124313233,0), (576396119,18216886699733,0), (589928519,8165788122983,0), (599208840,41685022496791,1), (605503080,15695098590691,1),
  (607505519,2480977019858,0), (609282119,14673795128483,0), (622059480,29692954395316,1), (623246400,9285452037766,1), (626130119,50769512670983,0), (629997480,11554440829066,1),
  (634635000,53714611610641,0), (642811680,51379847729191,0), (644841000,38246637213766,0), (648081000,2796835085641,1), (656267519,54093773639858,0), (668741519,11047855147358,0),
  (675183600,53949558621016,0), (675924480,24404758020316,1), (680648519,24929370631733,0), (685389600,38481584224141,0), (685751519,7319676702983,1), (686130480,8936783623441,1),
  (688398480,11607322792816,0), (692469119,41726696869733,1), (694008000,15647152276891,0), (700569119,29480744978483,0), (700974000,35628980008141,0), (722606519,45050957838608,0),
  (731316600,51331901415391,1), (732057480,21787100814691,1), (735080519,2005039346108,1), (736857119,14197857454733,1), (741522600,35863927018516,0), (742263480,6319126417816,1),
  (755492519,41507866267358,1), (762504840,14080637419291,1), (768799080,43061514831316,1), (774117119,34825600600358,1), (781828319,8215396441358,1), (785355480,2088569317816,0),
  (788945519,36008142037358,1), (790722119,48200960145983,1), (795825119,30591266217233,0), (804254519,38149861569233,0), (814726080,941030704441,0), (818637840,11462980213666,0),
  (822263400,9999358548391,1), (823608119,44657868574733,0), (824932080,40443857625691,1), (828711119,27048174645983,1), (833738519,46346565950483,1), (841488480,54441713430316,1),
  (852034680,36625779842941,0), (854064000,23492569327516,1), (875696519,11497351839233,0), (877473119,23690169947858,0), (878396400,7381701342766,1), (888170519,23422234664858,1),
  (888602400,46884528264016,0), (889947119,35615052773483,1), (894612600,23727516337891,0), (894974519,54913444077983,0), (910197000,20874912121891,1), (913437000,40395911311891,0),
  (935307119,43996844027858,0), (940539600,36577833529141,1), (941280480,7033032928441,0), (950745600,21109859132266,1), (951486480,46535859849691,0), (952241519,22205949498608,0),
  (957344519,4596255569858,1), (966330000,18257254916266,0), (971727840,54297370851166,0), (976698119,11104262575358,0), (993546119,47199980117858,0), (1015330680,9021394765441,0),
  (1018580519,13163133697358,1), (1023683519,50524241086733,1), (1036157519,7478322594233,0), (1043037119,2061446774108,0), (1048064519,21359838078608,1), (1060917480,24219671147191,1),
  (1061257680,21871711956691,0), (1082905319,13688679689483,1), (1083993840,49062056439916,0), (1088397119,10443238028483,1), (1090022519,41481425285483,1), (1090288080,23072132533816,1),
  (1091799119,53674243394108,0), (1103835600,8973448451641,1), (1104576480,34399449169066,1), (1117050480,21602013941566,0), (1117390680,19254054751066,0), (1124685119,50131151822858,0),
  (1127596680,3786080354191,1), (1141533119,31256068047233,0), (1143752400,44980777569016,1), (1154736119,1400422227233,0), (1158138119,44631427592858,0), (1159968600,6355791246016,1),
  (1160709480,31781791963441,1), (1166567519,52190022944858,0), (1170174600,45858618167266,0), (1178793000,23024186220016,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 34266299456702, [
  (3402000,10548738714827,1), (5103000,38391092629202,0), (6560881,11375730845104,1), (8262000,22039233981077,1), (8505000,14673531887327,1), (8770561,23518336270054,1),
  (10206000,42515885801702,0), (10471561,79203044098804,1), (11907000,70358239716077,1), (12172561,55485483356929,1), (12852961,30118005346054,0), (13193161,57135400625929,1),
  (13365000,26164027153577,0), (13608000,18798325059827,0), (14553961,6400444604179,0), (15309000,46640678974202,0), (16232281,76164446461729,1), (16254961,62085152432929,1),
  (16766881,27874903535104,1), (17010000,74483032888577,1), (17275561,63735069701929,0), (18711000,22923118232327,0), (18976561,40017508960054,0), (19656961,14650030949179,0),
  (19997161,41667426229054,1), (20412000,50765472146702,1), (20677561,16299948218179,1), (21357961,70334738777929,0), (21675481,32029159515979,1), (21698161,17949865487179,1),
  (23058961,46617178036054,0), (23376481,8311598774104,1), (23814000,27047911404827,1), (26438281,13261350581104,1), (26460961,78584325122929,1), (27216000,3330350662952,1),
  (28161961,54866764381054,0), (28479481,16561185119104,1), (28917000,31172704577327,0), (29159881,70595975678854,1), (29762521,59470819236454,0), (30375000,66380760585452,0),
  (30618000,59015058491702,0), (30860881,46878414936979,0), (31881481,48528332205979,1), (32319000,7455143835452,1), (34020000,35297497749827,0), (35478000,70505553757952,1),
  (35721000,63139851664202,0), (35963881,55128001281979,1), (36984481,56777918550979,0), (37422000,11579937007952,0), (38267521,20285284097704,1), (39123000,39422290922327,1),
  (39968521,75969991926454,1), (40824000,67264644836702,0), (43983000,50912786188577,1), (44226000,43547084094827,1), (45927000,71389438009202,1), (49086000,55037579361077,0),
  (50787000,3477664704827,0), (51030000,75514231181702,0), (52731000,23954316525452,0), (53676961,16712427535429,0), (54188881,61904447208229,0), (54432000,51796670439827,0),
  (54697561,18362344804429,0), (55718161,20012262073429,1), (57419161,75696969902179,1), (57834000,28079109697952,1), (59120161,51979409160304,0), (59535000,55921463612327,1),
  (60480961,1244453138554,1), (60992881,46436472811354,1), (61236000,4361548956077,0), (62693881,22718912069479,0), (63202561,58579078236304,1), (63882961,33211600225429,0),
  (65924161,36511434763429,1), (66339000,8486342128577,0), (66581881,25223250781354,1), (67284961,65178747312304,0), (67602481,26873168050354,1), (68040000,36328696042952,1),
  (68282881,1505690039479,0), (68885521,69782802167704,1), (69303481,3155607308479,0), (69498000,71536752051077,0), (69741000,64171049957327,0), (69983881,57190397868229,0),
  (70586521,46065241425829,1), (71004481,58840315137229,0), (71199000,19976837394827,1), (71442000,12611135301077,0), (73143000,40453489215452,0), (74406481,11405193653479,0),
  (74844000,68295843129827,1), (76107481,67089901482229,1), (76545000,16735928473577,0), (77390521,30597267028954,0), (77808481,43372340740354,0), (79091521,6879706287079,1),
  (81405000,28226423739827,0), (81648000,20860721646077,0), (84807000,4508862997952,1), (85050000,76545429474827,0), (86751000,24985514818577,0), (88209000,60193570826702,0),
  (88452000,52827868732952,1), (90153000,1267954076702,1), (91611000,36476010084827,1), (93311881,72216430139479,1), (93555000,56952661905452,0), (94841161,30324245004679,1),
  (95256000,5392747249202,0), (95521561,4956766993804,1), (96542161,6606684262804,1), (96957000,33235101163577,0), (97902961,35273996811679,1), (98414881,1063747913854,1),
  (100115881,56748455742604,0), (100359000,9517540421702,1), (100624561,13206353338804,0), (101304961,67241143898554,1), (101817000,44725596429827,0), (103761000,65202248250452,0),
  (104026561,45173500425679,0), (104706961,19806022414804,0), (105047161,46823417694679,1), (105219000,21008035687952,1), (106385281,10167755701729,0), (106407961,75490730243554,0),
  (106748161,23105856952804,1), (107163000,41484687508577,0), (108108961,51773169501679,0), (108620881,17562920603854,0), (108864000,69327041422952,0), (109787281,42134902788604,1),
  (110322000,25132828860452,1), (110565000,17767126766702,0), (111488281,18417342046729,1), (111851161,31355443297804,1), (112266000,45609480681077,1), (112508881,20067259315729,0),
  (113189281,74102049875479,1), (113529481,21717176584729,0), (114209881,75751967144479,0), (114890281,50384489133604,0), (114912961,36305195104804,1), (115230481,77401884413479,1),
  (115668000,21891919939202,1), (115910881,52034406402604,1), (117369000,49734273853577,0), (118292281,2949367649854,1), (118632481,29966762929729,0), (119070000,77576627767952,1),
  (120015961,44554781449804,0), (120333481,6249202187854,0), (120771000,26016713111702,0), (121013881,60283992747604,1), (121616521,49158836305204,1), (122034481,61933910016604,1),
  (122229000,61224769119827,1), (122472000,53859067026077,1), (122714881,36566432005729,1), (123317521,25441275563329,1), (123735481,38216349274729,0), (123930000,9664854463577,1),
  (125018521,1723714821454,0), (125631000,37507208377952,0), (125874000,30141506284202,0), (126719521,57408422650204,0), (127332000,65349562292327,1), (127575000,57983860198577,1),
  (129276000,6423945542327,0), (130977000,34266299456702,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 24679946509457, [
  (10376100,6276089913332,0), (11578140,64373397356507,1), (13267800,121054525810457,0), (18030600,13373160518957,0), (19232640,71470467962132,1), (26268181,45802498378114,0),
  (33786601,121397825485414,1), (56750101,37870763742289,0), (58791301,125728858316539,1), (61247340,40364674743632,0), (65449620,108183091384607,1), (67456681,62128360430614,1),
  (72195181,4857860268739,0), (73104120,115280161990232,1), (86921100,77246795969582,0), (88123140,9234618035882,1), (89812800,65915746489832,0), (94575600,84343866575207,1),
  (95777640,16331688641507,1), (102677101,123035611009789,0), (118122181,90022707536239,0), (141994620,53044312063982,1), (148604101,82090972900414,1), (159310681,106348569588739,0),
  (171120600,29205087254582,0), (172322640,87302394697757,0), (174012300,17874037774832,1), (194531101,41146334791039,1), (208445281,5294603075239,0), (209976181,8133431317489,0),
  (218539620,124015018120232,0), (226194120,5002603348982,0), (240458101,201696681664,1), (242902800,81747673225457,1), (247665600,100175793310832,1), (250557300,88844743831082,0),
  (255903181,93298278584989,1), (274128181,67041717003739,1), (277335781,6932388599614,1), (286385101,85366543949164,1), (298632301,108077169887164,1), (320055181,26097078894364,0),
  (327102300,33705964510457,1), (344559301,67132531777789,0), (346226281,8570174123989,0), (359494081,75209847349114,0), (365982181,111261926161864,0), (367522801,109714955411539,1),
  (379284120,20834530084607,0), (383586840,30962572659257,1), (405421081,34265209239739,1), (411301800,111773741172332,0), (413449801,68770317302164,0), (436413301,111352740935914,0),
  (451348081,119430056507239,1), (458356201,110006117282539,0), (474311581,35902994764114,1), (480192300,49537891246082,0), (487846800,56634961851707,0), (497275081,78485418397864,1),
  (504283201,69061479173164,1), (505303801,112990526460289,1), (527246701,111643902806914,0), (536676840,46794499394882,0), (543202081,37540780288489,0), (543668641,79241399398639,1),
  (544331340,53891570000507,1), (550210201,28116841063789,0), (556737300,120508597302332,0), (566165581,80123203922239,1), (589129081,122705627555989,0), (612092581,39178565812864,0),
  (619100701,29754626588164,0), (620876340,124862276056757,0), (632878801,55304080768414,1), (635522641,123461608556764,1), (643084801,116266097509039,0), (658019581,124343413080364,1),
  (665027701,114919473855664,1), (678805801,14359442659039,1), (697421340,69723496736132,1), (727376641,41572332338014,1), (747696301,15997228183414,1), (750340141,84154755971764,1),
  (758827440,14560453926257,1), (781620840,21681788021132,1), (796267141,43210117862389,1), (816586801,17635013707789,0), (826686000,34506659655707,1), (835372440,85531159982507,1),
  (839550301,60217437341539,0), (842194141,2265479753014,1), (843026940,92628230588132,0), (850511340,85555423471757,0), (858165840,92652494077382,0), (860472601,14941766401039,0),
  (875917681,108038348304364,0), (903231000,105477365711957,1), (919571940,37489451267507,1), (921844681,67093710194989,0), (940069681,40837148613739,0), (944808181,109676133828739,0),
  (952326601,59161975559164,1), (990735181,68731495719364,0), (996116940,108460157323757,0), (1003601340,101387350207382,1), (1003771440,115557227929382,0), (1031923681,85057357771864,0),
  (1035131281,24948029367739,0), (1036662181,27786857609989,1), (1056321000,121309292447582,0), (1063975500,2296877676332,1), (1067144101,19855122974164,1), (1072661940,53321378003132,1),
  (1074351600,110002506457082,1), (1077850681,44112719662489,1), (1079551800,92804891897957,0), (1087800840,53345641492382,1), (1113071101,105019970241664,1), (1125222840,17981605910507,0),
  (1128516181,72007066768114,1), (1148175000,80364654338207,1), (1148442300,30569041971707,1), (1149206940,124292084059382,1), (1156861440,5279669288132,1), (1169704681,88332928820614,1),
  (1171245301,86785958070289,1), (1172000340,5303932777382,1), (1195875781,70806024050239,0), (1201767840,88952311966757,1), (1224987300,101539748027957,1), (1225751940,69153304738757,0),
  (1232641800,108636818633582,1), (1235096100,6822018421457,0), (1241060940,83347445950007,1), (1241802781,29861385940864,0), (1263099301,4896681851539,1), (1264766281,72443809574614,0),
  (1278034081,12973997422864,0), (1285967340,40910603251757,1), (1301532300,46400968707332,1), (1305188640,2683475938382,0), (1309026301,90061529119039,1), (1309186800,53498039312957,0),
  (1312843140,9780546544007,0), (1323961081,98138844690364,0), (1330969201,88714905465664,0), (1333656781,74081595098989,1), (1354857840,104784238702382,0), (1369888081,57194206580989,1),
  (1376896201,47770267356289,1), (1388186100,22653945157082,1), (1393386300,5456330597957,0), (1394150940,99179372685632,1), (1395840600,29751015762707,1), (1435605120,117463876022732,0),
  (1438778581,58831992105364,1), (1439057340,56742529987382,0), (1446807301,93337100167789,0), (1461742081,101414415739114,0), (1462208641,17005549472389,0), (1462276800,69329966048582,0),
  (1464731100,93624651213332,0), (1465933140,25612473279632,0), (1472385600,100721721818957,0), (1473587640,32709543885257,1), (1507669081,60469777629739,1), (1514677201,51045838405039,0),
  (1515602340,1603750666757,0), (1530900000,56889728488832,0), (1538554500,63986799094457,0), (1541276100,38485871892707,1), (1542478140,96583179335882,0), (1546476300,21288257333582,0),
  (1548930600,45582942498332,0), (1550132640,103680249941507,1), (1551418801,119177716219039,1), (1553596081,19525139520364,1), (1560604201,10101200295664,0), (1574382301,35650654475914,0),
  (1583567701,52683623929414,1), (1584492840,65477386117382,1), (1596349620,14283387987107,0), (1597345801,78233078109664,1), (1599801840,79671527328632,0), (1599989641,20281120521139,1),
  (1604004120,21380458592732,0), (1633130100,123650719160207,1), (1643272801,37288440000289,1), (1645916641,105445967788639,0), (1672894620,85254094043357,1), (1676346840,24532748008007,1),
  (1691843641,64501329679264,1), (1702020600,61414869233957,0), (1704912300,50083819754207,1), (1709675100,68511939839582,0), (1710122101,77177616327289,0), (1714807141,107083753313014,0),
  (1735126801,81508649158414,1), (1745237340,88406383458632,1), (1749439620,30115314722732,0), (1768189500,24679946509457,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 54357602258077, [
  (8103359,95876006868701,1), (20826839,116320422910751,0), (22623300,51979780311577,1), (35222040,104007171527377,1), (37190459,58316125509701,0), (42536340,81429994780252,1),
  (45573959,8298675527201,1), (46560420,28368863381977,0), (63957600,18241398509452,1), (74490840,56533921703377,1), (76993859,46742441137451,0), (114464459,85274595172826,0),
  (142428899,97838229906476,1), (145095300,87465133339702,0), (157694040,13383039178627,0), (161669639,7462278390626,1), (165241739,100197334304126,0), (168337559,4014436568201,1),
  (169032420,63854216410102,0), (180317340,11005217232127,1), (188355899,65082519418976,1), (191301059,113746066701326,0), (191995920,31098505922602,1), (212271840,112218629532127,0),
  (214264559,97368211457576,1), (227498339,95029211093876,0), (245964600,34194642691327,1), (260253000,19418177738077,1), (266281139,2912874156251,1), (273425339,62273500606376,0),
  (296388839,45895645362626,1), (302789340,46490570260252,1), (305839800,110394130680952,0), (306628859,9073374076826,0), (312208139,96266649045626,1), (312752459,114000833338451,0),
  (318438540,36312036519877,0), (329592359,118805004209951,0), (334743840,21594497183377,1), (346675140,37136995154377,0), (352555859,102427148966201,1), (358679459,81245122850951,0),
  (367062959,31227672868451,0), (368341139,112280551950626,1), (391400100,36924285231952,0), (395027399,43791307602101,0), (412989959,124581447757826,0), (414268139,79524841463126,1),
  (428311800,19769998332202,0), (437231639,63146986219376,0), (440570340,102175278089002,1), (440803739,29772556756001,1), (440910540,71797389548002,0), (452248920,122268566779477,0),
  (456219540,91996744348627,1), (460195139,46769130975626,1), (463917899,120767227247726,1), (466863059,43321289153201,0), (469646100,112141101906952,1), (483158639,30391275731876,0),
  (484955100,6230971330702,0), (489826559,26943433909451,1), (495488340,44523494524627,0), (512790059,10565578665701,0), (526023839,8226578302001,0), (529181100,92608993060702,0),
  (535753559,120297208798826,0), (543469500,77832528107452,1), (555728040,34128322487377,1), (564806639,42219726741251,1), (566092800,75454706160952,1), (586005840,104904920629627,0),
  (633697139,119195646386876,0), (652855140,62795635036252,0), (657204959,120551975435951,0), (665588459,70534525453451,1), (666962100,22184215512577,0), (670438739,118212975072251,1),
  (680168459,104174120192201,1), (681250500,7407750559327,0), (688564800,110940059189077,0), (689830139,9100063915001,1), (693402239,101835119828501,1), (693552899,83098160187101,0),
  (704214000,100761525448702,1), (712501920,87329142259477,1), (716472540,57057319828627,1), (716516399,66720304943351,1), (723786840,34480143081502,1), (734478959,21400959722201,1),
  (735757139,102453838804376,0), (739329239,69079409341001,0), (742425059,99005996981951,1), (745208100,97401032187577,0), (755741340,9584070004627,0), (781684139,69698128316876,1),
  (790636140,118480342865002,1), (801585839,63911286130751,1), (803722500,42893103587452,0), (812397600,24913858053202,1), (826345800,40515281640952,0), (834279059,33494576006951,1),
  (838944540,92542672856752,0), (847512839,31155575643251,0), (849309300,7759571153452,0), (861908040,59786962369252,1), (867680100,6776899838827,0), (873246420,110258139600727,0),
  (878213340,45069423032752,0), (886295639,65148724082501,1), (886839959,82882908375326,0), (890643600,100130674728202,0), (893522340,65268777833377,1), (909259139,48770868838751,0),
  (913108140,27856210516252,1), (916403339,108131495288876,1), (932766959,50127197887826,1), (948817800,76000634669077,0), (950178600,80598565881952,1), (964467000,65822100928702,1),
  (971781300,43244924181577,1), (972754920,52389717739477,0), (984039840,125650203938377,0), (987077459,93463522794701,1), (991927739,15032487036626,0), (995718420,19634007251977,1),
  (999689040,115471670198002,0), (1014891239,124764117169751,0), (1015041899,106027157528351,0), (1028424600,29705897180077,0), (1033004459,60707812307201,1), (1034282639,15651206012501,1),
  (1040950559,12203364190076,1), (1057246139,125382836145626,0), (1063914059,121934994323201,1), (1083932399,56893591797101,1), (1086939000,101307453956827,1), (1109841059,89179283835701,1),
  (1122161040,24847537849252,1), (1144784340,22469715902752,1), (1150896600,65191250208202,1), (1156278359,33640156942451,1), (1161857639,120833431911251,0), (1169001839,54084572984501,1),
  (1176738840,123683128202752,1), (1179241859,17262301698701,1), (1184821139,104455576667501,0), (1185365459,122189760960326,1), (1195122600,25459786561327,0), (1202205359,884446454951,1),
  (1207784639,88077721423751,1), (1224720000,30882676408702,1), (1231292459,89434050472826,0), (1239675959,39416600490326,1), (1254255959,73056195229076,0), (1255971420,110804068108852,1),
  (1259942040,80532245678002,0), (1267489739,70717194865376,0), (1288677600,120875958036952,0), (1290603899,35602379980226,1), (1311142140,48601493825002,0), (1311641100,88120247549452,0),
  (1332903600,81144494390077,0), (1362439559,35132361531326,0), (1382414040,116017598706127,1), (1385464500,53811673749952,1), (1392778800,31234497002827,1), (1405037340,113639776759627,1),
  (1405377540,83261888218627,0), (1408366559,2376651043826,0), (1414456139,66786509606876,0), (1421600339,37650680126,0), (1433614140,84086846853127,0), (1467527339,93391425569501,1),
  (1470684600,10719716841952,0), (1493648100,104073491731327,0), (1506310139,1275088631876,1), (1520195040,45592821158002,1), (1543158540,12837110670502,0), (1548930600,85936533516952,1),
  (1552781459,112363047814076,1), (1554496920,63308287901977,0), (1559463840,124229056710877,1), (1566015239,110024047450376,0), (1571395140,13662069305002,0), (1589129399,74909232565226,1),
  (1611942239,77268336962876,0), (1612092899,58531377321476,0), (1630408500,124782379806202,0), (1634905739,60890481719126,1), (1645717500,18872249229952,0), (1660965059,74439214116326,0),
  (1665290340,78700352239627,0), (1665630540,48322463698627,0), (1676968920,98793640930102,1), (1683928559,58061358872576,0), (1688253840,45944641752127,1), (1720125839,39344503265126,1),
  (1729855559,25305648385076,0), (1732139640,36591066646252,0), (1753901100,69134067211327,0), (1768189500,54357602258077,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 96872200195171, [
  (1394820,89930415920746,1), (25474381,12994084744442,0), (27045900,54544543198546,1), (66581881,1974416710067,0), (72972900,13599905089171,0), (74367720,6658120814746,0),
  (81890881,58750981555067,1), (90323100,62587889884921,0), (91854000,14982923976421,1), (97199881,115527546400067,0), (127817881,102971190713192,0), (134338381,66434419817567,0),
  (137781000,100147771243921,1), (139175820,93205986969496,0), (141863400,15237690613546,0), (159213600,64225675409296,0), (164826900,57820114247296,0), (164956381,53878064130692,1),
  (166221720,50878329972871,1), (175917420,85672173557371,1), (180265381,110654628975692,0), (184801381,118135871494442,0), (185102820,52261348860121,0), (198880920,2145111814246,1),
  (208066320,94843772493871,1), (210753900,16875476137921,0), (215419381,105579515807567,0), (221844420,44727535447996,0), (228104100,65863460933671,0), (230728381,36246595275692,1),
  (246037381,93023160120692,0), (252557881,56486389225067,0), (256680900,102040323405421,1), (267771420,3782897338621,1), (267866881,113262954070067,0), (270418381,38652724626317,1),
  (273987360,87532143319021,1), (281039220,11571477387871,0), (283175881,43930033538192,1), (298484881,100706598383192,1), (301036381,26096368939442,1), (313793881,31373677851317,0),
  (316345381,82872933784442,1), (326966220,96736324655371,1), (329102881,88150242696317,0), (359625420,48003106496746,1), (362272381,983657565692,0), (365841360,5642867100271,1),
  (385140420,53280415408621,1), (435472068,109997738314501,0), (451479420,92223315654871,1), (457695360,49863076258396,1), (476994420,97500624566746,1), (480658860,92445499892146,1),
  (486445381,111200557483817,1), (506290381,49348879470692,1), (522921420,56555986457371,0), (526585860,51500861782771,1), (528403381,117347308093817,0), (572512860,10556223673396,1),
  (574330381,35458031875067,0), (589355881,44475962046317,1), (591907381,95975217979442,1), (601262881,32586852313817,1), (604664881,101252526891317,1), (607216381,26642297447567,1),
  (622930500,14930930785171,0), (637834381,14085941760692,0), (660702420,59831557506121,0), (683761381,58306150918817,0), (714784500,59151139943296,0), (744551881,66238001095067,1),
  (757795500,114887840963296,0), (775169881,53681645408192,1), (803722500,73943202853921,1), (803965381,4340106911942,1), (805787881,41125289721317,1), (826686000,116525626487671,1),
  (829602000,19844287358296,0), (830768400,31615545857296,1), (851044320,26056780470121,1), (872613000,75580988378296,0), (875529000,105009134625796,1), (876695400,116780393124796,1),
  (876824881,45689136508817,0), (880510381,36003960383192,1), (892133881,102465701353817,0), (896971320,111221627737621,1), (917009100,82241316177421,1), (918540000,34636350268921,1),
  (919934820,27694565994496,0), (921456000,64064496516421,1), (922622400,75835755015421,1), (924017220,68893970740996,0), (938060881,20576425135067,0), (942898320,70276989628246,1),
  (945585900,118418178649171,1), (968549400,34891116906046,1), (1010394000,78856559427046,1), (1011788820,71914775152621,0), (1014476400,120055964173546,0), (1015871220,113114179899121,0),
  (1025566920,21798538106746,1), (1037439900,36528902430421,0), (1038834720,29587118155996,0), (1050731881,66783929603192,0), (1057715820,30970137043246,0), (1060403400,79111326064171,1),
  (1065190381,106394075803817,1), (1071493920,106963385374246,1), (1077753600,1989825483046,0), (1083366900,121693749697921,0), (1084761720,114751965423496,0), (1095808381,93837720116942,1),
  (1096658881,111004138761317,1), (1111967881,41671218229442,0), (1123680600,87154672750546,0), (1127276881,98447783074442,0), (1129293900,80749111588546,1), (1130688720,73807327314121,0),
  (1140384420,108601170898621,0), (1140763381,118439165110067,0), (1146644100,3627611007421,1), (1176615720,32862689204746,1), (1183004881,46235065016942,1), (1192527360,25296293392771,0),
  (1198313881,103011629861942,0), (1209274920,110238956422996,1), (1213622881,33678709330067,1), (1215534600,5265396531796,0), (1222411381,882559693817,0), (1222542720,118027536472246,0),
  (1232238420,26711894679871,1), (1237720381,57659124538817,0), (1244240881,21122353643192,1), (1268469720,77082898362871,1), (1274858881,8565997956317,0), (1280716920,74571627225496,1),
  (1290167881,65342562801317,0), (1305476881,122119127646317,0), (1320785881,52786207114442,0), (1325321881,60267449633192,0), (1326643920,33626989116121,1), (1330308360,28571864441521,1),
  (1340630881,117044014478192,1), (1349607420,76209412749871,1), (1355939881,47711093946317,0), (1356061381,50163439466942,0), (1371248881,104487658791317,0), (1376235360,113736711709021,1),
  (1386557881,35154738259442,1), (1386679381,37607083780067,0), (1393078381,124727452740692,0), (1395534420,35264774640496,1), (1401866881,91931303104442,1), (1401988381,94383648625067,0),
  (1402838881,111550067269442,0), (1418147881,42217146737567,1), (1418497920,77847198274246,1), (1422162360,72792073599646,1), (1423696381,112171097053817,0), (1432606381,81827292938192,0),
  (1433456881,98993711582567,0), (1445125860,115374497233396,0), (1446943381,118985093618192,1), (1462252381,49652173086317,0), (1487388420,79484983798621,0), (1492870381,37095817399442,1),
  (1495543500,119749204345171,0), (1504493881,103557558370067,0), (1528591381,1428488201942,1), (1535111881,91001202683192,1), (1543900381,58205053046942,1), (1559209381,114981617891942,1),
  (1581038881,9111926464442,0), (1587397500,37859928126421,0), (1589827381,102425262205067,1), (1596347881,65888491309442,1), (1605136381,33092341673192,1), (1625169420,82760554847371,0),
  (1631501881,60813378141317,0), (1633324500,123024775393921,0), (1642274881,110108700467567,1), (1646810881,117589942986317,0), (1657583881,40775779935692,0), (1662119881,48257022454442,0),
  (1676335500,52651991037046,1), (1692737881,35700666767567,0), (1699258381,125273381248817,0), (1708046881,92477231612567,1), (1722262500,11707352927671,1), (1723355881,23144311080692,1),
  (1723477381,25596656601317,0), (1723657320,4765568653246,0), (1724327881,42763075245692,1), (1725178500,41135499175171,0), (1729876381,112717025561942,1), (1738786381,82373221446317,0),
  (1747736881,94883360963192,0), (1749308400,95489181307921,1), (1754095381,13040300914442,1), (1763045881,25550440431317,1), (1768189500,96872200195171,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 197794182186308, [
  (361919,79781410434079,0), (3496799,145692549928279,0), (4628880,6807746821583,1), (7503599,171724577950279,1), (8524199,30037932474904,1), (10344359,34715098743679,1),
  (10527599,43053946485904,0), (11037600,123983299916183,0), (16140600,136357679433683,0), (20849519,226371976681204,1), (21638880,48055678546583,1), (22207799,168378912377029,1),
  (24098760,72371443419983,1), (24645600,156981645296183,1), (25534199,50661898337404,0), (29055359,57401461192429,0), (36082919,123091738745329,0), (37101960,220359856242233,1),
  (38323919,178743710120329,1), (42433319,114910898953204,0), (43224599,215034906261529,1), (44547599,84301878210904,0), (45606960,2777016392858,0), (46065359,78025427054929,1),
  (46211760,125993754662483,0), (47572560,224576311485233,1), (49766519,23225912935579,0), (50709960,15151395910358,1), (52639319,127285278470704,0), (54451199,85722640303654,0),
  (54716760,146617720524983,0), (59214960,35775361772858,0), (59443319,135534864815704,1), (60234599,235658872124029,1), (63541800,235421462126558,1), (64582560,27617437498358,1),
  (66776519,43849878798079,0), (67719960,56399327635358,1), (68134799,224063620205779,1), (71461199,106346606166154,1), (74044800,207955577430308,0), (76545000,145203069236933,1),
  (78190560,60615782878358,1), (80268599,127612206522154,0), (80551800,38462588139683,1), (81786359,121335755366179,0), (82549800,228579543292808,1), (84616560,208535449147733,1),
  (85050000,165827035099433,0), (85144799,6480780356404,0), (85487519,66536241246829,0), (86695560,81239748740858,0), (87582600,71392186966808,0), (88813919,187026032919079,0),
  (89678880,213047405446583,0), (90172199,129032968614904,1), (91054919,4471198582204,1), (93555000,186451000961933,1), (98183880,233671371309083,0), (98224560,3326988815858,0),
  (98796359,141959721228679,1), (102060000,207074966824433,0), (103855799,29167142805154,1), (106688880,16088531459708,1), (106729560,23950954678358,0), (107182199,149656934477404,1),
  (108064919,25095164444704,0), (109185599,162672948488404,1), (111791880,28462910977208,0), (112965599,61386360585904,0), (120296880,49086876839708,0), (120865799,49791108667654,1),
  (122756760,73402641713108,1), (124081319,213905935093204,1), (124534919,230336361230329,0), (126775919,47781526893454,0), (131676599,84072723034654,1), (134517359,185270049539929,0),
  (138218519,130470535420579,0), (139766760,114650573438108,0), (141127560,213233130260858,0), (141544919,12753521380954,1), (144723359,197644429057429,0), (148424519,142844914938079,1),
  (153374760,147648918818108,1), (155228519,151094501283079,0), (156586799,93101436978904,1), (161916599,226607242662154,0), (163434359,220330791506179,1), (165601800,6495441052808,0),
  (166377960,57430525928483,1), (167599800,196612396205933,1), (170100000,133859888012558,1), (170461919,47814263347204,0), (171745560,49272601653983,0), (173596799,113725402841404,0),
  (174769560,188942681578358,1), (176104800,217236362068433,0), (177603599,139757430863404,1), (178605000,154483853875058,1), (178624199,236277591099904,1), (179209800,39493786432808,1),
  (179506919,111715821067204,0), (180444359,2747951656804,0), (181207800,229610741585933,1), (184145519,186155243249329,1), (186240600,72423385259933,0), (187110000,175107819737558,0),
  (187714800,60117752295308,0), (189712800,12027901736558,0), (190949519,194404829594329,0), (191779560,230190613303358,0), (192213000,187482199255058,0), (195634199,18694751250529,1),
  (196219800,80741718157808,0), (196841880,234702569602208,0), (197637599,31710765261529,1), (200284560,12607773453983,1), (200718000,208106165117558,1), (205346880,17119729752833,0),
  (209223000,228730130980058,1), (213324599,183067759174654,1), (216311760,62059460488733,0), (219866519,229465571560579,1), (223192919,111748557520954,0), (224816760,82683426351233,0),
  (225363600,167293628227433,1), (227459880,70742040995333,1), (231355199,62005079561779,1), (233175359,66682245830554,0), (233358599,75021093572779,1), (236876519,11882731711204,1),
  (238424760,115681771731233,0), (242922960,4839412979108,1), (251427960,25463378841608,1), (255244799,212720438981404,1), (256795560,17305454567108,1), (258913919,155058885832204,0),
  (259932960,46087344704108,0), (264259800,7526639345933,0), (268324560,177599500353983,0), (268896359,109992574141804,0), (271290600,40456238173058,1), (272597519,55193060022454,1),
  (272764800,28150605208433,0), (275470319,159252425557579,0), (275923919,175682851694704,1), (276829560,198223466216483,0), (277263000,155515052168183,0), (278164919,231334823069704,0),
  (279285599,130705801401529,0), (281269800,48774571070933,0), (281932560,210597845733983,0), (283267800,684720512183,0), (286089599,138955387746529,1), (289607519,75817025884954,0),
  (290965799,17823961580779,0), (291772800,21308686374683,1), (294273000,196762983893183,1), (294634919,198369214143454,0), (307447560,34262937609608,0), (308318519,98503388333704,0),
  (310413600,135326481140558,0), (311191319,202562753868829,1), (311982599,64479955465279,0), (312509880,38774893908458,1), (313003199,161000115701779,1), (313885919,36438345669079,0),
  (315006599,174016129712779,0), (316386000,12178489423808,1), (317995319,210812340213829,1), (318786599,72729541810279,0), (323474760,83714624644358,1), (325328519,119127354196204,1),
  (328201319,223186719731329,1), (330013199,181624081564279,1), (330895919,57062311531579,1), (340484760,124962556369358,0), (343696799,81758255754529,1), (344982960,14120197617233,1),
  (346948560,235919492709608,0), (347703599,107790283776529,1), (353487960,34744163479733,0), (355453560,18336652860233,1), (361049519,162437682507454,0), (362313000,123547905081308,0),
  (362407799,104444618203279,1), (363958560,38960618722733,1), (364375919,44720668467829,1), (364713599,128414249639029,0), (366319800,16807423984058,1), (366616919,100372639842829,0),
  (367095960,67742508859733,1), (367737599,237950423886529,0), (370818000,144171870943808,0), (372463560,59584584585233,1), (378059519,183061648369954,1), (379323000,164795836806308,1),
  (381925800,1715918805308,1), (383992560,219878630372108,1), (388432800,70429735226558,0), (392931000,197794182186308,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1, [
  (50331648,336306354311656,1), (100663296,78660889983586,0), (113043719,1933103753493413,0), (114722039,1080000280246388,0), (117806519,2061591060816788,1), (139482119,546230437665413,0),
  (141795479,1282423523093213,0), (142618439,2138834687627138,0), (143298839,1850924124186638,1), (147744119,112832526469163,0), (148424519,1968783214435538,1), (148742039,1691500868069513,1),
  (173236439,2046026841245888,1), (175958039,894384587483888,1), (178362119,20024680087913,0), (179042519,1875975368054288,0), (179360039,1598693021688263,1), (200718119,360614744902913,1),
  (204534839,1665308431424138,0), (206576039,801576741102638,1), (208980119,2071078085113538,0), (231336119,267806898521663,0), (233649479,1003999983949463,0), (240278519,1690359675291788,1),
  (264267479,911192137568213,1), (265090439,1767603302102138,0), (266133719,1469064521587163,1), (270216119,1885462392351038,0), (270896519,1597551828910538,0), (271214039,1320269482544513,1),
  (292572119,82191205759163,1), (294885479,818384291186963,0), (295708439,1674795455720888,0), (298430039,523153201958888,0), (300834119,1792654545969788,0), (301514519,1504743982529288,0),
  (351846167,1095327820025303,0), (402177815,94691456297393,1), (452509463,1359582765245933,0), (502841111,1408728609290048,1), (553172759,884765843949488,1), (603504407,1351038447647753,1),
  (653836055,123577053988343,0), (704167703,1406308696447883,1), (754499351,1659833217869873,1), (757700039,1274896757647013,0), (760104119,400536850251038,1), (760784519,112626286810538,1),
  (761102039,1979205191851388,1), (785596439,189869913620888,1), (786276839,2045820601587263,1), (786639719,2035192384512788,1), (788318039,1182088911265763,1), (790722119,307729003869788,0),
  (791720039,1886397345470138,1), (816894839,1953012755206013,0), (821340119,214921157488538,0), (822020519,2070871845454913,0), (822338039,1793589499088888,1), (846009479,1291704307731338,1),
  (846832439,4254220858388,0), (847512839,1860204908824763,1), (849554039,996473218503263,1), (852638519,1978063999073663,0), (874314119,462703375922288,1), (876627479,1198896461350088,1),
  (877450439,2055307625884013,0), (878130839,1767397062443513,1), (882576119,29305464726038,0), (883256519,1885256152692413,0), (883574039,1607973806326388,0), (904932119,369895529541038,1),
  (907245479,1106088614968838,1), (908748839,1674589216062263,1), (935550119,277087683159788,1), (939366839,1581781369681013,1), (941408039,718049679359513,1), (944810039,1422358113563888,0),
  (995141687,1840169221804778,1), (1045473335,1082070696619868,1), (1095804983,835431547505783,0), (1146136631,542425797891023,0), (1196468279,1040586780695963,1), (1246799927,190225403732228,1),
  (1297131575,1349163100022693,0), (1347463223,1120364284419608,1), (1397794871,1031737212182723,1), (1398999719,179035456887788,0), (1403762519,307522764211163,1), (1404080039,30240417845138,1),
  (1429617719,86227610506538,1), (1459872839,4047981199763,0), (1465316039,1988485976489513,0), (1488987479,1486600785131963,1), (1489810439,199150698259013,0), (1490490839,2055101386225388,0),
  (1490853719,2044473169150913,0), (1541185367,1310229544312553,1), (1591517015,764351627852768,0), (1641848663,535036610063183,1), (1692180311,1818526810977923,1), (1742511959,2139115447706738,1),
  (1792843607,136699337663753,1), (1843175255,1507857642679343,1), (1893506903,1296382958400758,0), (1943838551,640390585286498,0), (1994170199,1816912399865063,0), (2044501847,1889577218117453,1),
  (2094833495,2014218202084043,0), (2145165143,1402677174628958,0), (2195496791,6594389578823,0), (2245828439,1019357090889638,1), (2296160087,605334909343028,0), (2346491735,682850734353743,1),
  (2396823383,795412324011533,1), (2447155031,385193701744898,0), (2497486679,289728200474213,0), (2547818327,513187979417978,0), (2598149975,125671968785318,0), (2648481623,17867086242233,1),
  (2698813271,1717681587048473,1), (2749144919,96081206508788,0), (2799476567,12553856629178,0), (2849808215,284174970642518,1), (2900139863,1681958190617933,0), (2950471511,259614222369548,1),
  (3000803159,379909174257113,0), (3041825519,1773886737034913,1), (3065814479,994719199311338,0), (3067317839,1563219800404763,1), (3069359039,699488110083263,1), (3071763119,1968989454094163,0),
  (3072443519,1681078890653663,1), (3094119119,165718267502288,0), (3097255439,1758322517464013,1), (3098298719,1459783736949038,1), (3099977039,606680263702013,0), (3102381119,1876181607712913,0),
  (3103061519,1588271044272413,1), (3127050479,809103506548838,1), (3127873439,1665514671082763,0), (3128553839,1377604107642263,0), (3133679519,1495463197891163,0), (3133997039,1218180851525138,0),
  (3155355119,2123963826146663,0), (3158491439,1572706824701513,1), (3161213039,421064570939513,1), (3164297519,1402655351509913,0), (3188286479,623487813786338,0), (3190152719,1181360197805288,0),
  (3194915519,1309847505128663,1), (3245247167,510638387823428,1), (3295578815,484484411098643,1), (3345910463,385100378242808,1), (3396242111,629142699687548,1), (3446573759,689869366548863,1),
  (3496905407,766349015445878,0), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 476491443182428, [
  (11323681,1746962493961031,0), (37434960,260043903549103,1), (54104760,973220643074353,0), (61236000,383683596801178,1), (72559681,1561346801198531,1), (98670960,167236057167853,0),
  (103177681,1468538954817281,1), (117041760,996938203816228,1), (128799601,1614108798436481,1), (133795681,1375731108436031,1), (183708000,198067904038678,1), (193586760,1952859021543103,0),
  (200656321,1655832063469931,1), (220644000,890738528934928,1), (261892321,1470216370707431,1), (281880000,797930682553678,1), (292850521,852322353466931,1), (316058760,1767243328780603,1),
  (331831080,1512392000524078,0), (335194081,1384599413756906,0), (343116000,705122836172428,0), (343955160,248082003348853,1), (354086521,666706660704431,1), (365812081,1291791567375656,0),
  (384704521,573898814323181,1), (393067080,1419584154142828,0), (427048081,1106175874613156,1), (454303080,1326776307761578,0), (465588000,519507143409928,1), (466427160,62466310586353,0),
  (472877881,504456939170531,1), (503495881,411649092789281,0), (509473800,953229145498303,0), (519423721,594316540527056,0), (534113881,318841246408031,0), (584445529,996590564845586,0),
  (634777177,352122388732916,0), (654301681,1941858971361656,0), (704633329,1960672580492336,0), (754964977,462372217672166,1), (772108200,507545243209678,1), (773627760,954659073798103,1),
  (823959408,148079272053568,1), (834863760,861851227416853,1), (843634321,1850728540870556,1), (874252321,1757920694489306,1), (894580200,321929550447178,0), (904870321,1665112848108056,0),
  (935488321,1572305001726806,1), (955816200,229121704065928,0), (957335760,676235534654353,1), (966106321,1479497155345556,1), (996724321,1386689308964306,0), (997064521,861603138105056,1),
  (1017052200,136313857684678,1), (1067383848,2088601969366768,1), (1070547721,1067636557071431,0), (1078446960,826171766474728,1), (1101165721,974828710690181,1), (1151497369,729449317122236,1),
  (1193019721,696405171546431,0), (1200918960,640556073712228,1), (1219289760,1470258220360603,1), (1235062080,1215406892104078,0), (1240647721,75623799085181,0), (1262154960,547748227330978,0),
  (1271265721,2126677204110806,1), (1280525760,1377450373979353,0), (1307583000,315329881371178,1), (1332501721,1941061511348306,1), (1347192000,578580074201803,1), (1357534080,1029791199341578,1),
  (1368819000,222522034989928,0), (1408428000,485772227820553,1), (1458759648,1148031274803268,0), (1464233760,1099026834835603,1), (1469664000,392964381439303,1), (1480006080,844175506579078,1),
  (1517230321,1952817171889931,1), (1547848321,1860009325508681,0), (1596412800,377820497934553,1), (1617787080,1707288477924703,1), (1629911160,442978480749478,1), (1680242808,1975156407812443,0),
  (1682907721,1355340880853306,1), (1691147160,350170634368228,1), (1705626601,1122227212615856,1), (1713525721,1262533034472056,0), (1734193800,1240933469280178,0), (1744143721,1169725188090806,0),
  (1752383160,257362787986978,0), (1766862601,936611519853356,1), (1772198881,173147658993656,0), (1780120800,99396958790803,1), (1795429800,1148125622898928,1), (1797811200,24944442027178,0),
  (1802816881,80339812612406,1), (1805379721,984109495328306,1), (1813619160,164554941605728,1), (1822389721,456135969248306,1), (1828098601,750995827090856,0), (1859047200,2075997847052803,0),
  (1866615721,798493802565806,0), (1874855160,71747095224478,0), (1883625721,270520276485806,1), (1914243721,177712430104556,0), (1917901800,962509930136428,0), (1920283200,1983190000671553,1),
  (1936091160,2122800500250103,1), (1937111760,1335171243961228,0), (1981519200,1890382154290303,1), (2006097721,2043150142367681,1), (2034493081,521486442411281,0), (2042755200,1797574307909053,1),
  (2058064200,702441720610303,1), (2059583760,1149555551198728,0), (2103991200,1704766461527803,1), (2120819760,1056747704817478,1), (2126347081,243062903267531,1), (2165385960,250763118910978,0),
  (2215717608,2042803015841443,0), (2226621960,157955272529728,1), (2250423000,281594965781803,1), (2287857960,65147426148478,0), (2292364681,1264361692778531,1), (2304527760,778324165673728,0),
  (2317986601,1409931536397731,0), (2322982681,1171553846397281,0), (2325885721,1550237358253931,1), (2353600681,1078746000016031,0), (2372895000,95979273019303,1), (2384218681,985938153634781,0),
  (2384558881,460851982775531,1), (2387121721,1364621665491431,0), (2409840601,1131507997253981,0), (2414836681,893130307253531,0), (2415176881,368044136394281,1), (2440458601,1038700150872731,0),
  (2444009760,1757962544142478,1), (2445454681,800322460872281,0), (2445794881,275236290013031,0), (2459782080,1503111215885953,0), (2465367721,651032446648931,0), (2471076601,945892304491481,1),
  (2486874960,835452551112853,1), (2495985721,558224600267681,1), (2505245760,1665154697761228,1), (2507030881,89620597250531,1), (2532303000,603034205153053,1), (2537648881,2140674002276156,1),
  (2557221721,372608907505181,0), (2566481760,1572346851379978,1), (2585617081,994806458955656,0), (2593539000,510226358771803,0), (2604509521,276913705903181,1), (2635127521,184105859521931,1),
  (2643490080,1224687676742203,1), (2649075721,94185368361431,1), (2654775000,417418512390553,0), (2655614160,2104238930973853,1), (2665745521,91298013140681,1), (2688953760,1386731158617478,1),
  (2692682881,207471830750531,1), (2698660800,851140514478928,0), (2704726080,1131879830360953,0), (2738707081,530767227049406,0), (2753918881,21856137988031,1), (2765962080,1039071983979703,0),
  (2777247000,231802819628053,0), (2778086160,1918623238211353,1), (2811425760,1201115465854978,1), (2838483000,138994973246803,1), (2888814648,597076758190768,0), (2904724681,1552066016560406,0),
  (2935342681,1459258170179156,1), (2965960681,1366450323797906,1), (2977103160,545067111768853,0), (2996918881,748556306557406,0), (3004840800,387101282572678,0), (3022200601,1419212321035856,1),
  (3022531200,312648765809053,0), (3027196681,1180834631035406,1), (3027536881,655748460176156,0), (3038339160,452259265387603,0), (3052818601,1326404474654606,1), (3057814681,1088026784654156,0),
  (3058154881,562940613794906,1), (3083436601,1233596628273356,0), (3083767200,219840919427803,1), (3088432681,995218938272906,1), (3119390881,377324921032406,1), (3124675321,1368127739688056,1),
  (3145003200,127033073046553,0), (3185911321,1182512046925556,1), (3186251521,657425876066306,0), (3216869521,564618029685056,1), (3223067760,1530067721361853,1), (3259213081,1096895089975031,1),
  (3267475200,2085278631690928,1), (3274424881,587984000913656,0), (3284303760,1437259874980603,1), (3308723521,286194490541306,1), (3328711200,1992470785309678,0), (3328869960,631275289074103,0),
  (3335660881,402368308151156,0), (3339341521,193386644160056,0), (3366278881,309560461769906,0), (3389947200,1899662938928428,1), (3390105960,538467442692853,0), (3406775760,1251644182218103,1),
  (3413907000,662107135944928,0), (3427514881,123944769007406,1), (3477846529,411901132643711,1), (3528178177,741915343534166,0), (3536379000,476491443182428,1)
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

private def list_0 : List ℕ := [938835, 946239, 946703, 947333, 948075, 948285, 954975, 955943, 956265, 956783, 957525, 957735, 965139, 965393, 965603, 967185, 967283, 973875, 974843, 975683, 976635, 984039, 984615, 986085, 1126365, 1126883, 1127835, 1134525, 1135239, 1135493]
private def rows_ok_0 : PLift (checkRows orbitTable list_0 [
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,52,33),(18,29,62),(8,62,158),(16,27,50),(20,55,199),(15,14,69),(5,9,60),(6,47,100),(9,79,112),(10,140,176),(19,46,188),(21,142,80),(12,6,103),(11,140,30),(17,188,104),(22,108,51),(24,125,96),(23,0,128),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,11,24),(7,29,80),(18,86,163),(8,78,195),(16,132,162),(20,182,136),(13,10,0),(5,93,68),(6,32,4),(9,48,86),(10,35,77),(19,66,14),(21,72,37),(12,89,17),(11,87,0),(17,171,86),(22,64,16),(24,87,64),(23,0,129),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,28,14),(7,1,41),(18,114,22),(8,168,96),(16,3,39),(20,166,116),(14,16,77),(4,85,67),(3,35,16),(9,3,46),(10,170,10),(19,197,135),(21,153,94),(12,11,132),(11,3,137),(17,6,133),(22,23,187),(24,192,160),(23,0,130),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,25,27),(7,90,51),(18,119,33),(8,130,53),(16,183,30),(20,119,60),(14,4,61),(4,89,74),(3,46,31),(9,163,2),(10,109,148),(19,41,185),(21,199,138),(12,121,45),(11,72,197),(17,138,55),(22,48,7),(24,65,42),(23,0,131),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,36,33),(18,81,171),(8,157,85),(16,26,59),(20,140,79),(15,31,0),(5,75,62),(6,64,46),(9,134,172),(10,119,160),(19,97,52),(21,131,73),(12,192,124),(11,170,97),(17,21,154),(22,191,160),(24,93,69),(23,0,132),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,20,24),(7,34,67),(18,83,174),(8,79,5),(16,24,57),(20,127,67),(15,59,27),(5,77,64),(6,23,14),(9,54,93),(10,33,79),(19,51,196),(21,145,84),(12,31,159),(11,132,54),(17,65,192),(22,198,162),(24,128,102),(23,0,133),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,18,14),(7,77,55),(18,3,108),(8,84,30),(16,109,144),(20,145,90),(15,41,16),(5,110,24),(6,102,10),(9,56,104),(10,183,31),(19,12,153),(21,109,67),(12,36,180),(11,185,142),(17,152,67),(22,98,76),(24,163,123),(23,0,134),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,28,14),(7,84,41),(18,6,113),(8,67,18),(16,1,44),(20,33,190),(14,31,12),(4,78,17),(3,69,4),(9,58,106),(10,146,196),(19,56,5),(21,139,81),(12,195,152),(11,43,191),(17,49,176),(22,126,101),(24,155,120),(23,0,135),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,25,27),(7,35,51),(18,131,75),(8,48,3),(16,42,102),(20,97,41),(15,9,81),(5,20,56),(6,3,43),(9,183,35),(10,131,188),(19,29,171),(21,59,8),(12,196,154),(11,27,180),(17,57,184),(22,53,20),(24,113,81),(23,0,136),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,15,22),(7,73,85),(18,11,122),(8,145,105),(16,177,33),(20,176,134),(14,43,23),(4,47,82),(3,27,59),(9,136,182),(10,197,53),(19,44,192),(21,202,143),(12,142,93),(11,62,17),(17,12,149),(22,148,131),(24,67,44),(23,0,137),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,20,24),(7,19,67),(18,144,94),(8,170,127),(16,23,68),(20,197,155),(15,72,54),(5,32,69),(6,38,84),(9,103,156),(10,15,67),(19,100,59),(21,134,75),(12,16,170),(11,159,125),(17,112,32),(22,90,75),(24,97,73),(23,0,138),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,19),(7,17,5),(18,146,95),(8,95,50),(16,17,61),(20,179,138),(15,5,77),(5,34,74),(6,110,44),(9,21,70),(10,126,182),(19,55,4),(21,147,93),(12,56,10),(11,121,73),(17,159,79),(22,100,79),(24,130,108),(23,0,139),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,18,14),(7,92,55),(18,41,13),(8,108,94),(16,125,180),(20,108,57),(13,9,1),(5,2,91),(6,103,76),(9,188,50),(10,22,83),(19,76,32),(21,74,48),(12,141,126),(11,64,51),(17,134,58),(22,59,46),(24,92,72),(23,0,140),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,17,9),(7,68,75),(18,67,54),(8,82,64),(16,194,49),(20,105,52),(14,71,57),(4,40,25),(3,55,32),(9,24,83),(10,44,102),(19,61,19),(21,140,88),(12,21,1),(11,35,13),(17,135,60),(22,13,5),(24,156,122),(23,0,141),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,7,4),(7,65,14),(18,68,56),(8,2,185),(16,187,46),(20,85,31),(14,6,85),(4,16,81),(3,82,67),(9,141,7),(10,155,16),(19,7,154),(21,161,102),(12,57,40),(11,186,175),(17,174,103),(22,18,12),(24,194,170),(23,0,142),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,28,14),(7,1,41),(18,38,22),(8,110,101),(16,12,69),(20,37,196),(15,51,35),(5,101,86),(6,96,82),(9,192,57),(10,21,84),(19,60,18),(21,149,98),(12,74,67),(11,114,100),(17,29,172),(22,195,185),(24,132,111),(23,0,143),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,19),(7,44,5),(18,78,66),(8,163,154),(16,145,22),(20,162,114),(14,27,13),(4,48,37),(3,81,72),(9,102,161),(10,62,120),(19,180,128),(21,64,24),(12,144,135),(11,31,19),(17,108,36),(22,81,77),(24,34,8),(23,0,144),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,26,4),(7,45,30),(18,120,139),(8,115,124),(16,95,152),(20,63,12),(15,28,24),(5,19,46),(6,55,80),(9,195,62),(10,168,39),(19,24,174),(21,114,71),(12,76,86),(11,173,181),(17,111,41),(22,92,103),(24,167,131),(23,0,145),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,7,4),(7,53,14),(18,123,151),(8,99,111),(16,186,55),(20,167,128),(14,24,18),(4,8,28),(3,40,60),(9,197,66),(10,130,4),(19,68,26),(21,141,96),(12,43,59),(11,25,39),(17,10,153),(22,123,129),(24,161,124),(23,0,146),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,23,12),(7,42,59),(18,128,164),(8,177,193),(16,160,40),(20,100,50),(14,34,28),(4,68,6),(3,77,9),(9,69,142),(10,186,60),(19,54,10),(21,2,159),(12,184,4),(11,48,63),(17,180,119),(22,141,155),(24,70,51),(23,0,147),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,17,9),(7,81,75),(18,96,115),(8,123,142),(16,7,80),(20,106,62),(15,85,83),(5,55,92),(6,75,108),(9,160,33),(10,115,187),(19,65,25),(21,151,101),(12,92,119),(11,103,126),(17,118,54),(22,93,111),(24,136,114),(23,0,148),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,26,4),(7,61,30),(18,161,48),(8,135,183),(16,117,192),(20,23,188),(13,3,7),(5,25,104),(6,56,17),(9,129,10),(10,5,87),(19,82,49),(21,77,52),(12,182,33),(11,50,96),(17,96,30),(22,55,78),(24,101,78),(23,0,149),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,23,12),(7,82,59),(18,145,39),(8,100,141),(16,32,118),(20,74,34),(15,45,49),(5,0,80),(6,54,19),(9,94,175),(10,13,96),(19,45,0),(21,61,29),(12,70,112),(11,200,49),(17,106,47),(22,143,171),(24,119,94),(23,0,150),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,7,4),(7,65,14),(18,158,56),(8,136,191),(16,0,87),(20,169,135),(15,38,43),(5,10,100),(6,49,21),(9,132,15),(10,3,91),(19,71,35),(21,155,108),(12,122,167),(11,91,144),(17,201,148),(22,186,10),(24,140,117),(23,0,151),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,19),(7,32,5),(18,17,175),(8,128,42),(16,143,189),(20,200,11),(15,18,53),(5,3,89),(6,58,22),(9,38,76),(10,200,45),(19,109,122),(21,76,89),(12,2,123),(11,71,183),(17,145,163),(22,8,74),(24,153,164),(23,0,3),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,28,14),(7,70,41),(18,64,52),(8,25,140),(16,91,129),(20,77,96),(14,52,80),(4,34,19),(3,65,43),(9,187,26),(10,69,106),(19,127,140),(21,36,49),(12,147,66),(11,117,24),(17,97,117),(22,118,169),(24,100,110),(23,0,4),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,23,12),(7,13,59),(18,32,7),(8,172,97),(16,124,150),(20,87,102),(15,15,50),(5,15,106),(6,50,26),(9,71,114),(10,192,34),(19,139,155),(21,181,200),(12,58,176),(11,158,82),(17,26,52),(22,62,124),(24,174,181),(23,0,5),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,21,1),(7,58,46),(18,112,125),(8,178,120),(16,8,45),(20,113,131),(15,88,36),(5,50,59),(6,5,24),(9,75,123),(10,142,191),(19,101,117),(21,148,169),(12,64,3),(11,20,165),(17,109,136),(22,158,19),(24,200,211),(23,0,6),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,6),(7,87,10),(18,91,103),(8,187,132),(16,31,78),(20,8,21),(13,11,21),(5,96,1),(6,34,53),(9,42,90),(10,89,133),(19,161,187),(21,106,126),(12,145,84),(11,118,58),(17,7,28),(22,11,89),(24,127,142),(23,0,7),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,64,33),(18,116,134),(8,160,107),(16,106,141),(20,3,17),(14,83,30),(4,27,41),(3,89,12),(9,78,130),(10,110,157),(19,147,166),(21,175,194),(12,26,165),(11,80,21),(17,8,31),(22,178,56),(24,195,204),(23,0,8),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_1 : List ℕ := [1135703, 1137075, 1137285, 1137383, 1144943, 1145783, 1146525, 1146735, 1146833, 1153425, 1154603, 1155233, 1155975, 1162875, 1163589, 1165635, 1173039, 1173293, 1173615, 1174875, 1175085, 1175183, 1181775, 1182489, 1182743, 1183583, 1184325, 1184535, 1325333, 1326075]
private def rows_ok_1 : PLift (checkRows orbitTable list_1 [
  [(0,0,0),(0,1,0),(1,10,5),(2,20,24),(7,63,67),(18,117,137),(8,83,27),(16,100,138),(20,191,2),(14,17,54),(4,88,18),(3,38,52),(9,200,47),(10,24,72),(19,96,107),(21,189,6),(12,62,7),(11,34,178),(17,53,78),(22,183,63),(24,13,22),(23,0,9),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,23,12),(7,0,59),(18,85,106),(8,70,19),(16,123,157),(20,168,181),(15,32,68),(5,79,109),(6,67,94),(9,126,174),(10,177,26),(19,6,27),(21,171,187),(12,44,193),(11,189,149),(17,75,99),(22,152,17),(24,133,149),(23,0,10),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,13,6),(7,94,93),(18,87,107),(8,189,137),(16,120,154),(20,157,170),(15,60,2),(5,82,111),(6,27,62),(9,44,95),(10,88,136),(19,146,165),(21,184,3),(12,75,32),(11,152,109),(17,115,146),(22,159,27),(24,175,189),(23,0,11),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,23,12),(7,42,59),(18,128,164),(8,41,193),(16,54,116),(20,61,73),(14,38,72),(4,35,58),(3,36,62),(9,154,1),(10,125,178),(19,75,86),(21,85,103),(12,150,99),(11,76,28),(17,189,9),(22,36,122),(24,57,63),(23,0,12),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,20,24),(7,49,67),(18,8,63),(8,175,151),(16,99,146),(20,71,92),(14,33,74),(4,80,45),(3,73,44),(9,51,108),(10,198,64),(19,151,176),(21,178,1),(12,51,24),(11,68,46),(17,94,126),(22,80,167),(24,196,209),(23,0,13),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,7,4),(7,38,14),(18,15,72),(8,59,33),(16,81,136),(20,201,16),(14,44,88),(4,50,31),(3,28,85),(9,128,186),(10,55,116),(19,137,158),(21,41,53),(12,190,166),(11,92,69),(17,59,93),(22,112,194),(24,105,116),(23,0,14),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,13,6),(7,79,93),(18,147,43),(8,87,65),(16,119,165),(20,20,42),(15,73,26),(5,38,4),(6,41,1),(9,96,157),(10,68,127),(19,13,36),(21,173,191),(12,69,50),(11,182,169),(17,162,187),(22,45,138),(24,137,154),(23,0,15),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,76,33),(18,150,46),(8,4,186),(16,115,159),(20,4,25),(15,6,56),(5,40,7),(6,0,93),(9,17,72),(10,180,43),(19,150,175),(21,186,5),(12,102,80),(11,145,133),(17,198,20),(22,58,144),(24,176,193),(23,0,16),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,13,6),(7,26,93),(18,24,84),(8,60,39),(16,48,121),(20,130,151),(14,75,32),(4,0,64),(3,10,79),(9,121,181),(10,20,82),(19,80,95),(21,87,110),(12,168,156),(11,65,52),(17,66,100),(22,137,21),(24,59,68),(23,0,17),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,19),(7,27,18),(18,65,168),(8,12,16),(16,193,56),(20,24,47),(15,80,44),(5,65,73),(6,86,92),(9,19,80),(10,128,193),(19,108,133),(21,152,176),(12,107,109),(11,1,5),(17,72,107),(22,154,57),(24,205,0),(23,0,18),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,28,14),(7,31,41),(18,69,0),(8,114,122),(16,90,147),(20,120,144),(14,7,59),(4,20,29),(3,83,7),(9,140,8),(10,7,78),(19,103,125),(21,197,19),(12,106,111),(11,11,22),(17,13,51),(22,180,87),(24,15,30),(23,0,19),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,25,27),(7,21,51),(18,73,2),(8,75,88),(16,70,137),(20,66,91),(14,84,47),(4,24,33),(3,6,23),(9,99,166),(10,144,17),(19,143,169),(21,43,57),(12,14,25),(11,86,93),(17,150,179),(22,200,117),(24,106,118),(23,0,20),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,64,33),(18,40,134),(8,102,112),(16,114,174),(20,89,117),(15,22,76),(5,105,12),(6,13,40),(9,64,137),(10,158,30),(19,21,43),(21,174,0),(12,83,100),(11,177,187),(17,33,74),(22,145,54),(24,141,159),(23,0,21),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,18,14),(7,9,55),(18,121,88),(8,24,61),(16,185,60),(20,95,124),(15,29,89),(5,23,85),(6,60,111),(9,184,63),(10,23,100),(19,116,144),(21,156,182),(12,129,162),(11,196,32),(17,161,194),(22,47,168),(24,207,4),(23,0,22),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,19),(7,39,18),(18,100,60),(8,31,72),(16,16,94),(20,195,13),(13,19,12),(5,71,26),(6,87,30),(9,152,30),(10,164,47),(19,186,11),(21,115,144),(12,13,53),(11,88,130),(17,56,98),(22,120,24),(24,135,157),(23,0,23),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,19),(7,44,5),(18,98,66),(8,32,81),(16,105,176),(20,139,164),(15,86,64),(5,58,22),(6,78,36),(9,155,34),(10,163,50),(19,160,194),(21,188,17),(12,148,189),(11,134,171),(17,166,3),(22,49,174),(24,182,199),(23,0,24),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,18,14),(7,23,55),(18,166,170),(8,46,118),(16,11,101),(20,54,88),(13,4,23),(5,28,36),(6,61,69),(9,120,12),(10,59,145),(19,190,22),(21,116,150),(12,37,105),(11,77,148),(17,144,182),(22,3,142),(24,138,165),(23,0,25),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,17,9),(7,95,75),(18,21,26),(8,21,98),(16,86,158),(20,49,83),(14,64,42),(4,61,63),(3,20,24),(9,159,49),(10,81,171),(19,168,2),(21,183,14),(12,113,181),(11,45,120),(17,147,185),(22,173,114),(24,202,2),(23,0,26),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,15,22),(7,47,85),(18,148,156),(8,9,80),(16,128,21),(20,115,146),(15,46,20),(5,5,11),(6,59,72),(9,85,178),(10,66,156),(19,138,170),(21,86,123),(12,117,186),(11,29,105),(17,157,196),(22,107,33),(24,166,179),(23,0,27),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,19),(7,32,5),(18,160,175),(8,128,6),(16,104,189),(20,6,36),(15,12,82),(5,14,27),(6,89,99),(9,0,97),(10,143,36),(19,30,58),(21,177,9),(12,131,8),(11,162,38),(17,2,48),(22,140,82),(24,148,169),(23,0,28),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,28,14),(7,31,41),(18,162,0),(8,49,126),(16,97,182),(20,194,18),(15,39,17),(5,16,31),(6,51,74),(9,122,18),(10,58,149),(19,167,1),(21,190,26),(12,164,48),(11,122,188),(17,40,92),(22,149,86),(24,186,203),(23,0,29),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,19),(7,71,5),(18,35,49),(8,109,181),(16,38,131),(20,112,143),(14,20,89),(4,71,86),(3,53,66),(9,32,124),(10,98,190),(19,88,118),(21,95,128),(12,39,115),(11,41,124),(17,120,169),(22,26,172),(24,61,76),(23,0,30),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,26,4),(7,72,30),(18,74,111),(8,56,153),(16,170,79),(20,10,43),(15,19,4),(5,51,99),(6,6,73),(9,125,23),(10,6,103),(19,126,162),(21,162,196),(12,175,73),(11,179,78),(17,125,173),(22,41,192),(24,212,11),(23,0,31),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,8,9),(7,7,89),(18,53,93),(8,66,164),(16,6,108),(20,126,160),(13,16,14),(5,97,47),(6,35,95),(9,91,193),(10,152,52),(19,193,31),(21,118,160),(12,60,160),(11,66,167),(17,15,69),(22,116,61),(24,144,168),(23,0,32),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,7,4),(7,78,14),(18,77,118),(8,35,138),(16,77,166),(20,121,158),(14,14,2),(4,30,70),(3,1,49),(9,131,28),(10,174,75),(19,179,16),(21,185,23),(12,139,38),(11,37,141),(17,17,73),(22,73,15),(24,206,6),(23,0,33),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,23,12),(7,69,59),(18,82,126),(8,121,22),(16,51,149),(20,45,82),(14,26,11),(4,2,46),(3,47,2),(9,4,107),(10,25,123),(19,159,200),(21,47,69),(12,77,183),(11,59,161),(17,190,38),(22,97,44),(24,112,126),(23,0,34),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,28,14),(7,15,41),(18,50,97),(8,144,51),(16,96,198),(20,72,111),(15,58,42),(5,81,39),(6,70,12),(9,173,73),(10,37,137),(19,37,69),(21,179,13),(12,157,63),(11,156,60),(17,85,141),(22,35,189),(24,150,172),(23,0,35),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,17,9),(7,12,75),(18,51,99),(8,69,173),(16,92,190),(20,53,93),(15,79,67),(5,83,43),(6,28,97),(9,92,198),(10,151,54),(19,178,15),(21,192,33),(12,191,96),(11,115,9),(17,131,178),(22,42,197),(24,190,208),(23,0,36),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,19),(7,17,5),(18,124,95),(8,155,125),(16,173,35),(20,175,56),(14,5,15),(4,4,52),(3,48,5),(9,151,9),(10,14,73),(19,48,120),(21,63,146),(12,19,188),(11,135,104),(17,18,160),(22,161,151),(24,143,197),(23,0,46),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,15,22),(7,62,85),(18,90,58),(8,179,152),(16,20,73),(20,193,75),(15,33,48),(5,87,45),(6,71,16),(9,118,176),(10,27,85),(19,102,195),(21,4,78),(12,88,71),(11,18,194),(17,123,45),(22,115,94),(24,178,14),(23,0,47),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_2 : List ℕ := [1326285, 1326383, 1333943, 1334153, 1334265, 1334783, 1335525, 1335833, 1343603, 1344975, 1345185, 1345283, 1352589, 1352843, 1353053, 1353683, 1354635, 1361325, 1362039, 1362293, 1362503, 1363875, 1364085, 1364183, 1370775, 1371489, 1371953, 1380225, 1381403, 1382033]
private def rows_ok_2 : PLift (checkRows orbitTable list_2 [
  [(0,0,0),(0,1,0),(1,1,5),(2,5,16),(7,57,24),(18,92,59),(8,103,77),(16,15,66),(20,178,64),(15,61,70),(5,90,48),(6,29,101),(9,37,100),(10,138,195),(19,57,134),(21,22,97),(12,128,104),(11,176,155),(17,164,91),(22,121,106),(24,1,41),(23,0,48),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,15,22),(7,4,85),(18,132,104),(8,156,129),(16,148,19),(20,94,177),(14,40,51),(4,38,10),(3,39,88),(9,145,5),(10,179,38),(19,177,67),(21,125,20),(12,197,172),(11,110,79),(17,27,168),(22,196,182),(24,85,139),(23,0,49),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,13,6),(7,11,93),(18,10,9),(8,92,91),(16,191,52),(20,101,187),(14,35,53),(4,84,83),(3,76,75),(9,43,110),(10,56,118),(19,63,145),(21,12,91),(12,95,94),(11,99,98),(17,143,70),(22,31,30),(24,17,58),(23,0,50),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,8,33),(18,12,14),(8,10,13),(16,184,47),(20,80,174),(14,56,79),(4,49,51),(3,15,19),(9,162,29),(10,167,32),(19,8,93),(21,32,105),(12,133,134),(11,55,56),(17,181,114),(22,38,39),(24,45,83),(23,0,51),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,19),(7,60,5),(18,138,140),(8,74,76),(16,37,112),(20,161,38),(15,10,34),(5,29,33),(6,7,9),(9,171,39),(10,42,108),(19,39,112),(21,122,16),(12,97,98),(11,83,84),(17,155,83),(22,163,164),(24,198,33),(23,0,52),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,28,14),(7,1,41),(18,18,22),(8,168,171),(16,164,39),(20,27,132),(14,45,62),(4,54,60),(3,29,33),(9,119,190),(10,105,175),(19,53,130),(21,66,154),(12,42,46),(11,123,128),(17,105,37),(22,65,68),(24,146,201),(23,0,53),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,16),(7,43,24),(18,152,159),(8,192,0),(16,14,82),(20,51,153),(15,74,1),(5,44,52),(6,42,48),(9,89,158),(10,117,189),(19,104,3),(21,7,82),(12,116,125),(11,7,15),(17,0,140),(22,201,1),(24,183,16),(23,0,54),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,16),(7,86,24),(18,28,36),(8,169,176),(16,142,25),(20,159,35),(14,76,9),(4,5,14),(3,13,25),(9,115,185),(10,76,139),(19,184,74),(21,127,28),(12,22,29),(11,94,108),(17,116,50),(22,95,99),(24,88,147),(23,0,55),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,20,24),(7,88,67),(18,71,110),(8,23,57),(16,179,53),(20,152,30),(14,8,39),(4,23,59),(3,87,45),(9,135,11),(10,63,134),(19,20,99),(21,35,113),(12,158,185),(11,44,75),(17,61,1),(22,139,157),(24,46,86),(23,0,56),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,23,12),(7,28,59),(18,44,80),(8,14,43),(16,9,88),(20,123,5),(15,23,55),(5,107,54),(6,15,85),(9,60,139),(10,12,93),(19,110,17),(21,10,90),(12,140,174),(11,201,40),(17,82,16),(22,109,125),(24,187,21),(23,0,57),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,13,6),(7,26,93),(18,45,84),(8,131,167),(16,4,84),(20,103,192),(15,52,78),(5,108,57),(6,98,45),(9,177,59),(10,122,1),(19,70,152),(21,27,104),(12,173,12),(11,160,195),(17,127,63),(22,119,132),(24,5,47),(23,0,58),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,23,12),(7,69,59),(18,82,126),(8,188,22),(16,139,29),(20,9,110),(14,29,55),(4,55,21),(3,84,50),(9,84,165),(10,162,46),(19,189,81),(21,129,34),(12,47,78),(11,90,131),(17,199,142),(22,188,4),(24,90,152),(23,0,59),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,21,1),(7,2,46),(18,102,4),(8,143,8),(16,113,197),(20,19,129),(13,20,2),(5,78,66),(6,88,77),(9,143,31),(10,19,104),(19,84,183),(21,157,54),(12,65,127),(11,119,174),(17,101,42),(22,71,104),(24,180,19),(23,0,60),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,20,24),(7,74,67),(18,127,47),(8,119,180),(16,178,65),(20,14,125),(14,25,58),(4,12,9),(3,42,34),(9,180,67),(10,40,124),(19,73,164),(21,18,100),(12,143,5),(11,81,143),(17,102,44),(22,25,66),(24,23,62),(23,0,61),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,19),(7,71,5),(18,129,49),(8,36,106),(16,169,58),(20,0,104),(14,48,87),(4,69,65),(3,70,68),(9,105,191),(10,154,41),(19,23,105),(21,39,120),(12,178,41),(11,36,101),(17,151,89),(22,32,72),(24,48,91),(23,0,62),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,7,4),(7,65,14),(18,135,56),(8,2,68),(16,153,46),(20,163,48),(14,36,69),(4,76,73),(3,80,78),(9,61,148),(10,94,181),(19,62,149),(21,68,167),(12,82,153),(11,107,166),(17,68,11),(22,60,88),(24,151,210),(23,0,63),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,8,33),(18,101,14),(8,146,17),(16,196,89),(20,165,58),(15,87,37),(5,61,63),(6,79,83),(9,146,36),(10,18,107),(19,72,163),(21,30,112),(12,194,68),(11,154,16),(17,5,158),(22,0,37),(24,7,50),(23,0,64),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,19),(7,54,18),(18,19,130),(8,150,38),(16,83,167),(20,183,76),(15,71,25),(5,95,21),(6,37,81),(9,149,45),(10,166,65),(19,38,123),(21,193,79),(12,0,87),(11,10,113),(17,81,24),(22,110,150),(24,31,71),(23,0,65),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,11,24),(7,83,80),(18,169,105),(8,159,52),(16,110,5),(20,86,186),(13,5,18),(5,35,76),(6,65,104),(9,113,14),(10,113,9),(19,87,191),(21,158,58),(12,81,177),(11,111,192),(17,183,137),(22,166,6),(24,185,26),(23,0,66),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,10,19),(7,60,5),(18,23,140),(8,133,28),(16,168,75),(20,81,184),(14,65,19),(4,62,13),(3,21,61),(9,153,52),(10,129,28),(19,79,173),(21,21,107),(12,161,61),(11,70,163),(17,186,139),(22,133,176),(24,25,66),(23,0,67),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,28,14),(7,56,41),(18,25,143),(8,54,148),(16,161,67),(20,68,172),(14,0,46),(4,36,72),(3,56,0),(9,68,169),(10,48,141),(19,28,114),(21,40,124),(12,199,90),(11,26,127),(17,19,177),(22,135,179),(24,49,99),(23,0,68),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,91,33),(18,165,109),(8,37,139),(16,195,98),(20,32,148),(15,13,63),(5,17,67),(6,90,25),(9,199,101),(10,194,97),(19,121,34),(21,11,99),(12,179,79),(11,184,89),(17,46,197),(22,102,147),(24,191,29),(23,0,69),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,20,24),(7,88,67),(18,167,110),(8,161,63),(16,188,93),(20,15,133),(15,40,84),(5,18,70),(6,52,109),(9,116,20),(10,112,11),(19,78,172),(21,31,119),(12,20,120),(11,147,42),(17,90,35),(22,113,156),(24,10,55),(23,0,70),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,36,33),(18,37,171),(8,20,117),(16,135,34),(20,141,29),(14,21,63),(4,77,32),(3,54,3),(9,27,127),(10,150,51),(19,199,94),(21,135,46),(12,85,187),(11,67,168),(17,167,113),(22,184,34),(24,98,162),(23,0,71),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,18,14),(7,37,55),(18,76,61),(8,166,93),(16,74,175),(20,39,154),(15,21,75),(5,53,30),(6,8,107),(9,117,25),(10,61,165),(19,42,131),(21,198,83),(12,27,146),(11,2,136),(17,170,122),(22,199,67),(24,32,74),(23,0,72),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,19),(7,66,18),(18,55,42),(8,174,104),(16,103,10),(20,156,46),(13,17,8),(5,102,88),(6,39,18),(9,81,196),(10,0,114),(19,92,201),(21,163,60),(12,108,35),(11,95,14),(17,64,14),(22,69,130),(24,188,28),(23,0,73),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,17,9),(7,40,75),(18,79,70),(8,71,194),(16,155,76),(20,137,26),(14,41,3),(4,1,79),(3,41,26),(9,40,150),(10,135,49),(19,33,124),(21,42,132),(12,23,149),(11,12,146),(17,110,62),(22,28,96),(24,52,104),(23,0,74),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,8,9),(7,20,89),(18,136,173),(8,182,134),(16,64,181),(20,109,7),(15,65,30),(5,6,42),(6,105,20),(9,87,6),(10,153,70),(19,47,141),(21,201,92),(12,52,198),(11,198,151),(17,43,4),(22,105,177),(24,35,77),(23,0,75),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,7,4),(7,25,14),(18,142,1),(8,90,40),(16,151,85),(20,189,98),(14,81,50),(4,53,87),(3,18,51),(9,13,133),(10,29,147),(19,40,132),(21,45,136),(12,49,201),(11,4,164),(17,193,156),(22,134,2),(24,53,109),(23,0,76),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,16),(7,16,24),(18,149,5),(8,45,7),(16,140,62),(20,149,44),(14,67,37),(4,56,3),(3,30,64),(9,168,88),(10,172,90),(19,77,182),(21,70,180),(12,155,110),(11,74,33),(17,121,77),(22,153,22),(24,158,3),(23,0,77),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_3 : List ℕ := [1383083, 1523265, 1524735, 1524833, 1532715, 1542053, 1543733, 1551039, 1551293, 1551503, 1551615]
private def rows_ok_3 : PLift (checkRows orbitTable list_3 [
  [(0,0,0),(0,1,0),(1,0,5),(2,10,19),(7,3,5),(18,157,20),(8,47,15),(16,127,41),(20,59,171),(14,10,70),(4,7,42),(3,14,57),(9,164,82),(10,132,57),(19,9,106),(21,137,51),(12,136,91),(11,53,6),(17,132,87),(22,181,70),(24,103,171),(23,0,78),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,22,33),(18,141,89),(8,184,11),(16,134,13),(20,185,150),(15,11,8),(5,37,72),(6,11,57),(9,167,41),(10,95,169),(19,129,89),(21,165,111),(12,151,171),(11,116,139),(17,195,25),(22,127,29),(24,20,89),(23,0,88),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,15,22),(7,4,85),(18,155,104),(8,26,58),(16,107,172),(20,69,22),(15,7,3),(5,49,94),(6,2,63),(9,201,77),(10,86,159),(19,157,115),(21,56,15),(12,200,34),(11,190,23),(17,88,130),(22,170,84),(24,38,115),(23,0,89),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,25,27),(7,50,51),(18,31,153),(8,86,113),(16,43,126),(20,180,147),(14,78,73),(4,11,44),(3,17,63),(9,111,189),(10,121,199),(19,83,50),(21,170,121),(12,72,101),(11,129,153),(17,165,200),(22,52,165),(24,129,12),(23,0,90),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,20,24),(7,6,67),(18,34,16),(8,1,55),(16,130,18),(20,40,1),(15,57,62),(5,103,84),(6,106,91),(9,138,22),(10,185,74),(19,136,98),(21,166,117),(12,169,28),(11,106,157),(17,76,124),(22,14,146),(24,24,95),(23,0,91),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,36,33),(18,133,171),(8,149,34),(16,72,156),(20,28,198),(14,49,60),(4,75,15),(3,74,8),(9,98,194),(10,2,101),(19,113,85),(21,62,38),(12,30,114),(11,61,150),(17,191,34),(22,193,136),(24,79,177),(23,0,92),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,16),(7,16,24),(18,149,5),(8,116,7),(16,36,133),(20,107,70),(14,68,82),(4,26,57),(3,71,11),(9,53,147),(10,111,8),(19,91,64),(21,172,133),(12,118,9),(11,112,193),(17,128,175),(22,43,190),(24,134,18),(23,0,93),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,6),(7,48,10),(18,172,57),(8,73,190),(16,2,111),(20,122,84),(13,6,13),(5,41,8),(6,68,31),(9,109,16),(10,161,71),(19,198,156),(21,195,164),(12,138,54),(11,138,47),(17,22,80),(22,128,83),(24,9,82),(23,0,94),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,22,33),(18,27,89),(8,44,162),(16,71,171),(20,118,78),(14,66,86),(4,66,43),(3,22,86),(9,144,55),(10,184,92),(19,181,142),(21,55,25),(12,15,130),(11,102,8),(17,23,84),(22,85,40),(24,54,145),(23,0,95),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,20,24),(7,19,67),(18,30,94),(8,165,89),(16,63,163),(20,99,65),(14,1,22),(4,39,22),(3,58,37),(9,65,170),(10,99,201),(19,119,90),(21,65,44),(12,55,163),(11,57,172),(17,71,129),(22,91,50),(24,80,184),(23,0,96),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,28,14),(7,70,41),(18,154,52),(8,29,147),(16,122,28),(20,173,142),(15,47,66),(5,13,98),(6,66,33),(9,74,179),(10,173,80),(19,148,111),(21,168,130),(12,18,137),(11,85,199),(17,39,95),(22,9,175),(24,27,107),(23,0,97),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rows_ok_0.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_1.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_2.down) (checkRows_sound orbitTable_ok rows_ok_3.down)))

end A249609CertH1

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 :=
  A249609CertH1.all_rows
