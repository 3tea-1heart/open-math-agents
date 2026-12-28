import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-!
# Shared-orbit binary long-division parity certificate for `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1`

Verifies all 98 column-22 residue rows in `H1` via folded `2^22`-bit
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
private def orb3 : Orbit := (359286283125, 95463293234, [
  (1656900,196008151109,1), (3610861,27605526643,1), (5607961,247670535268,1), (6162361,349563364768,0), (6237000,129681034484,1), (7012861,97596361018,0),
  (7025461,67249717768,0), (7875961,174568997143,0), (12713400,354654042359,1), (12996900,192897447359,1), (17577000,126570330734,0), (17785861,19828767268,0),
  (18069361,55601860393,1), (19203361,198694232893,0), (19233900,227115188609,1), (19782961,239893775893,0), (20066461,275666869018,0), (21200461,59472958393,0),
  (25754400,99576334859,0), (30051000,195005813234,0), (30334500,33249218234,0), (30573900,224004484859,0), (30839461,197899275268,1), (32244361,47825101018,0),
  (32274900,331323764234,0), (33107461,124797737143,1), (35154000,157677368234,1), (36571500,67466959484,1), (36855000,264996647609,0), (37094400,96465631109,0),
  (45014461,190122515893,1), (47628000,226112850734,1), (49568400,164901113609,1), (54432000,296103685109,1), (56058361,178474658518,0), (56088900,37362259859,0),
  (57192361,321567031018,0), (58055461,39253384018,0), (58326361,105373120393,1), (58968000,223002146984,1), (59189461,182345756518,1), (59460361,248465492893,1),
  (60908400,161790409859,0), (65488500,95463293234,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 96857671103, [
  (25200,52409170853,1), (5110261,208456370431,1), (9072000,263280321728,1), (9097200,218831821478,1), (10131361,220518988306,1), (13633200,122400005228,1),
  (18169200,25968188978,0), (18352861,320061508306,1), (20135761,18703441681,1), (20702761,174238629181,1), (20720700,16636077728,0), (22680000,333271156103,1),
  (22970761,77806812931,1), (23455861,282733063306,0), (24122700,123955357103,1), (25156861,30766059556,0), (31192261,177349332931,1), (33460261,80917516681,1),
  (34303500,131075412353,0), (35746200,281045896478,1), (38864700,349481378978,0), (40282200,184614080228,1), (42248761,335995224181,0), (43375500,297498062978,0),
  (44793000,132630764228,1), (44818200,88182263978,0), (46702861,192522654556,0), (46784761,143131591681,0), (47269861,348057842056,0), (47911500,201066246728,1),
  (49329000,36198947978,1), (49537861,251626025806,0), (52447500,104634430478,0), (54999000,95302319228,0), (56441700,245272803353,0), (57274261,146242295431,1),
  (57759361,351168545806,0), (59535000,358156786103,0), (60027361,254736729556,0), (60109261,205345666681,0), (61810261,312664946056,1), (62295361,158304913306,0),
  (64563361,61873097056,0), (65488500,96857671103,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 260840950756, [
  (105239,156885036578,1), (567000,57089855131,0), (1204920,352525734331,1), (1754039,345388746203,1), (1801800,12572228131,1), (1886339,291677261453,1),
  (1916579,166481804528,1), (2389320,126515825206,1), (2835000,319944322006,0), (2887920,61403364331,0), (2946539,235205644328,1), (3303839,126809962703,1),
  (3604979,302246741528,1), (3965220,213205707331,1), (4657320,30084008956,1), (6058739,254872204703,1), (6233220,116773891081,0), (6337800,178994878756,1),
  (6452579,70049988278,1), (7839839,30378146453,1), (8140979,205814925278,1), (8501220,20342074831,0), (8605800,82563062506,1), (9408420,53626604956,0),
  (10034039,129441716828,0), (10988579,332904455153,0), (11222939,350676942578,1), (11694420,355636438081,1), (11728739,313975575953,1), (12018539,42342011828,0),
  (12243539,346944098078,1), (12406079,168037156403,0), (13324500,323055025756,0), (13445820,285161716456,0), (13891500,119303930131,0), (13944420,220049255581,1),
  (14094479,303802093403,0), (14303520,31125847831,1), (15758939,254245126328,1), (16004520,138445127206,1), (16159500,22872113881,0), (16212420,123617439331,1),
  (16911839,196800797078,0), (17212979,12951292778,1), (17394300,337640770006,0), (17688539,101445383078,0), (17981820,92298083956,1), (18427500,285726580756,1),
  (18630479,207370277153,1), (19493579,62273228903,1), (19557720,178987966081,0), (19662300,241208953756,1), (20294939,157813310078,0), (21315539,154080465578,1),
  (21447839,100368980828,0), (21712439,352232294453,0), (21825720,82556149831,0), (22218239,315530927828,0), (22612079,130708711403,0), (23166479,110938460903,1),
  (23642039,199432551203,0), (23867039,144748354328,0), (23999339,91036869578,0), (24093720,345410616706,1), (24381000,122414633881,0), (25018920,58564229956,0),
  (25336739,24680127203,1), (26248439,255800478203,1), (26701920,126728143081,0), (27061020,297091018456,0), (27286920,321418696831,1), (27883800,340751473756,0),
  (28403039,48316538078,0), (28565579,228695879528,0), (28917000,288837284506,1), (29329020,200659202206,1), (29896020,356194389706,0), (30047220,182098669831,1),
  (30151800,244319657506,0), (30253979,5174533403,0), (30784439,159368661953,1), (31185000,192405468256,0), (31306320,154512158956,0), (32419800,147887841256,1),
  (32714039,6568918703,1), (33071339,257459520203,0), (33101579,132264063278,1), (33372479,73610015903,1), (33574320,58080342706,1), (35320439,62936845703,0),
  (35490420,22519567456,0), (35826239,26235479078,1), (36220079,200699545778,0), (37250039,269423385578,1), (37758420,285374034331,0), (37908479,336464482778,1),
  (38117520,96450626581,1), (39325979,171597184028,1), (39973500,88196892631,1), (40044420,228097584331,0), (40385520,18810331,0), (41674500,195516172006,1),
  (41786039,172991569328,1), (42011039,118307372453,0), (42143339,64595887703,0), (42173579,298686713903,1), (42241500,351051359506,1), (42653520,262873277206,1),
  (42909300,150998545006,1), (43861979,75165367778,0), (44063820,61191046456,0), (44921520,166441460956,1), (45639720,147880928581,0), (46331820,324045513331,1),
  (46709579,202254897653,0), (46943939,220027385078,0), (47449739,183326018453,0), (47907720,51449112331,0), (48012300,113670100006,0), (49261079,192922786403,0),
  (50175720,314303579206,1), (51082920,347588109331,1), (51245579,105823081403,0), (51479939,123595568828,0), (51985739,86894202203,0), (52500539,119862724328,1),
  (52632839,66151239578,1), (52731000,354162063256,0), (52783920,95621105581,0), (52801920,134776471831,0), (53143020,265983980956,0), (53368920,290311659331,1),
  (53965800,309644436256,1), (55120320,219836937706,0), (55751339,134586722078,0), (56015939,27163752578,1), (56233800,213212620006,0), (56521739,349748669078,0),
  (57036539,23430908078,1), (57168839,329005706453,0), (57433439,221582736953,0), (57469979,145156202153,0), (57904920,97448026831,0), (58170539,178966095578,0),
  (58964220,210095003581,0), (60551939,290018219453,1), (61232220,113663187331,0), (61969439,125150920703,1), (62869079,262913620778,1), (63500220,17231371081,1),
  (64199520,65343589081,0), (65488500,260840950756,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 346386167668, [
  (180180,295667871193,0), (385679,180109327784,1), (669179,18352732784,0), (1314180,79473960568,1), (1955999,270287148209,1), (2372699,50780091209,1),
  (2448180,222566333068,1), (2773379,358698286409,1), (3056879,196941691409,0), (3808980,178705410193,0), (4474379,106731282659,0), (4602899,239392428584,0),
  (4886399,77635833584,1), (5510099,224772120959,1), (6906179,52570474034,1), (8678099,259261431584,1), (8794800,242557789168,1), (9010379,33629744534,1),
  (9078300,278330882293,1), (9176699,120770925584,1), (9293879,231159432659,0), (9343080,160727517568,0), (9639000,125526201418,0), (9771480,326562590818,0),
  (10046099,151670582834,0), (10212300,62136971668,0), (10537380,141480655318,0), (10773000,268618573918,0), (11611080,87625979443,1), (11671380,284573027818,1),
  (11725679,176998624034,1), (11907000,52424663293,1), (11954880,320346120943,0), (12087180,1706366818,1), (13221180,144798739318,0), (14355180,287891111818,0),
  (14996999,15209440709,0), (15198599,131722577834,1), (15413699,154988666834,0), (15530879,265377173909,0), (15814379,103620578909,1), (15942899,236281724834,1),
  (15999480,279803282068,0), (16566599,24131729084,0), (16849980,27836278318,0), (16850099,221661417209,1), (17962679,211216365284,0), (19816499,139637590709,1),
  (20350379,30519040784,0), (20985300,343655661043,0), (21678480,32601086443,0), (22463399,108742871084,0), (22680000,333943352668,1), (22812480,175693458943,0),
  (23253300,270554122918,1), (23578380,349897806568,1), (23814000,117749442043,0), (24387300,54360212293,1), (24483179,83677511534,0), (24652080,296043130693,1),
  (24766679,281207199659,1), (25128180,210123518068,1), (25786080,79849220068,0), (26470199,313634558084,0), (26870879,262266470159,0), (27906480,345128060818,1),
  (28288379,172056061409,1), (28700399,142960612334,0), (28983899,340490300459,0), (30174480,272026522693,1), (31308480,55832612068,0), (32573999,46316478209,0),
  (32775599,162829615334,0), (35160300,335878901668,1), (35569980,348337517068,1), (35823179,80566807784,1), (35853480,24824327068,1), (36559080,2081626318,1),
  (36902880,234801767818,0), (37138500,2653403293,1), (37240679,349642682159,1), (37693080,145173998818,0), (37753380,342121047193,0), (37810199,310523854334,0),
  (38121480,311009072068,0), (38272500,145745775793,0), (39012599,197047356584,0), (39227699,220313445584,1), (39586680,238119851818,0), (40040399,139849908584,0),
  (40720680,21925941193,0), (40947480,194258928943,0), (41854680,165018313693,1), (42081480,337351301443,1), (42343679,312314237159,0), (43630499,204962369459,0),
  (43913999,43205774459,1), (44047199,344741595584,0), (44447879,293373507659,1), (45533099,69508502834,1), (45748199,92774591834,0), (46277399,174067649834,0),
  (46560899,12311054834,1), (47184599,159447342209,0), (47760480,90149105818,0), (48201300,185009769793,0), (48297179,149002290284,1), (48484800,220782862918,1),
  (48580679,346531978409,1), (48809880,300126546568,1), (49618800,4588952293,0), (49896000,175297461418,1), (49943880,83932635943,1), (50150999,77423515709,1),
  (50284199,19673053709,0), (50352599,193936652834,0), (50567699,217202741834,1), (50684879,327591248909,1), (50752800,147681324793,0), (51017580,30077960068,1),
  (51077880,227025008443,0), (51720599,86345804084,0), (52151580,173170332568,1), (52211880,10831097818,0), (52447500,137969016418,0), (52514399,208285391084,1),
  (52627680,87250719943,0), (52797899,46528796084,1), (53421599,193665083459,0), (53761680,230343092443,0), (54895680,14149181818,0), (56387999,111641256959,0),
  (56671499,309170945084,1), (56804699,251420483084,1), (57205379,200052395159,0), (57390480,113380631443,1), (57957599,120563545334,0), (58241099,318093233459,0),
  (58290599,335473673459,1), (61525800,69913731043,0), (61850880,149257414693,1), (61935480,82372346443,1), (62086500,276395333293,1), (62376300,177233010418,1),
  (62659800,213006103543,1), (62924580,95402738818,0), (63393599,298145228459,1), (63442379,234270136409,0), (63854399,205174687334,0), (64137899,43418092334,1),
  (64354500,203293795168,0), (65488500,346386167668,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 959572719449, [
  (29279,637543521787,0), (51840,837793111499,0), (90720,217109948399,0), (97319,623794211212,0), (119880,810294490349,0), (142560,95330340449,0),
  (158760,189611327249,1), (187920,782795869199,0), (188039,252562825687,0), (210600,67831719299,1), (255960,755297248049,0), (256079,238813515112,1),
  (278640,40333098149,0), (294840,134614084949,0), (346680,12834476999,1), (346799,926279043862,0), (362880,107115463799,0), (369360,356567241374,1),
  (385560,450848228174,0), (414720,1044032770124,0), (414839,912529733287,1), (453600,423349607024,0), (476280,767082371399,0), (482760,1016534148974,0),
  (505440,301569999074,1), (505559,541298347762,0), (521640,395850985874,1), (528120,645302763449,1), (550800,989035527824,0), (573480,274071377924,1),
  (573599,527549037187,0), (589680,368352364724,1), (618840,961536906674,0), (641520,246572756774,0), (657720,340853743574,0), (664200,590305521149,1),
  (664319,156317651662,1), (680400,684586507949,0), (732240,562806899999,1), (732359,142568341087,1), (748440,657087886799,0), (777600,191575514474,1),
  (793800,285856501274,1), (800280,535308278849,0), (816480,629589265649,0), (822960,879041043224,1), (823079,830033869837,0), (868320,507809657699,1),
  (884520,602090644499,0), (891000,851542422074,1), (891119,816284559262,0), (913680,136578272174,0), (936360,480311036549,0), (952560,574592023349,1),
  (981720,109079651024,0), (981839,445053173737,0), (1004400,452812415399,1), (1043280,890826166574,1), (1049879,431303863162,0), (1111320,863327545424,1),
  (1140480,397815173099,1), (1140599,60072477637,0), (1163160,741547937474,0), (1179360,835828924274,0), (1185840,26583787574,0), (1208520,370316551949,1),
  (1208639,46323167062,0), (1299240,686550695174,1), (1299359,733788695812,1), (1321920,1030283459549,0), (1338120,65867532074,1), (1367280,659052074024,0),
  (1367399,720039385237,0), (1389960,1002784838399,1), (1412640,287820688499,1), (1435320,631553452874,0), (1451520,725834439674,1), (1458000,975286217249,1),
  (1458119,348807999712,1), (1480680,260322067349,0), (1503360,604054831724,0), (1526159,335058689137,1), (1542240,1042068582899,1), (1571400,576556210574,0),
  (1594080,920288974949,1), (1610280,1014569961749,1), (1616760,205324825049,0), (1616879,1022524217887,0), (1639440,549057589424,0), (1662120,892790353799,0),
  (1678320,987071340599,0), (1684919,1008774907312,0), (1701000,272107190699,0), (1707480,521558968274,0), (1746360,959572719449,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 948113840899, [
  (1435439,199208815187,0), (1701000,1022770730899,0), (2081819,644537164037,0), (2786400,403162982524,0), (2956619,201795143162,1), (4079279,10860146987,1),
  (5337900,515148317524,0), (6674519,745323965537,1), (7654500,206210996524,1), (10440900,739118987524,1), (10951200,761516054524,1), (11641439,423179485187,0),
  (12754379,201235216487,1), (16836779,290823484487,1), (17973900,299843179399,1), (19456200,56941655149,0), (19674900,374500069399,0), (19942319,1036485836537,1),
  (20646900,109201478149,1), (24398939,703142822687,1), (25749900,333172148149,0), (25920119,705729150662,1), (26260200,355569215149,0), (27110700,392897660149,1),
  (27216000,1064765231524,0), (27329400,710456074399,1), (29492219,784118885162,0), (29501939,815128157687,1), (29638019,171399123662,0), (33404400,669128153149,0),
  (34094639,915914959187,0), (34765200,728853665149,1), (34983900,1046412079399,1), (35834400,5881675024,1), (35955900,781113488149,0), (36466200,803510555149,0),
  (39197639,1027900294187,0), (41569200,1027481225149,1), (42259439,17232645812,1), (42525000,658818392149,1), (42905819,462560994662,1), (43780619,19818973787,0),
  (44300639,62026779812,0), (44903279,906742826987,0), (47352719,98208708287,1), (47362439,129217980812,0), (47863019,109407241787,1), (48883619,131804308787,1),
  (50006279,1018728161987,1), (50292900,640465240024,1), (51264900,375166648774,0), (52601519,675333131162,1), (52625700,434892160774,0), (53578379,19259047112,1),
  (56367900,599137318774,1), (56878200,621534385774,1), (58681379,131244382112,0), (58919400,711122653774,1), (60620519,389370579287,0), (60766319,854509667162,1),
  (61236000,402185332774,0), (62763779,220832650112,1), (64022400,935093323774,0), (65359019,955296468662,1), (65488500,588827557774,1), (65723519,501355914287,0),
  (66573900,1047078658774,1), (67084200,1069475725774,1), (67934700,28945321399,0), (68887379,355215052112,1), (70316219,602142715787,0), (70462019,1067281803662,1),
  (71442000,850126672774,0), (71847119,635738316287,0), (74228400,305175814399,0), (74918639,733938789812,1), (75419219,714128050787,1), (75428939,745137323312,1),
  (80910900,906430410649,0), (81761400,943758855649,0), (82393200,663528886399,1), (83243700,700857331399,1), (88176719,994091388287,0), (88687019,1005289921787,0),
  (88832819,392570160287,0), (89537400,977087824399,0), (89707619,1027686988787,1), (90227639,1069894794812,1), (90830279,836751992612,0), (90898200,1036813336399,1),
  (92088900,11214310024,0), (93279719,28217873912,1), (96106500,854792728399,1), (97191900,235184980024,0), (98382719,140203208912,1), (102060000,38232994024,1),
  (102985139,271999282937,1), (103485719,252188543912,0), (103587779,38856480737,0), (104608379,61253547737,1), (104846400,571140985024,0), (106207200,630866497024,0),
  (106425900,948424911274,1), (106547519,319379744912,1), (107397900,683126320024,1), (107568119,341776811912,1), (108088139,383984617937,0), (109711379,173238882737,1),
  (109714500,374188999024,1), (111415500,448845889024,0), (112379400,131865176899,1), (112500900,907096990024,1), (113011200,929494057024,1), (116899319,1008489502787,1),
  (117774119,565747481912,1), (118896779,374812485737,0), (120665700,187591212649,0), (121355939,675146488937,1), (121448279,430805153237,0), (121621500,896787229024,1),
  (122706900,277179480649,1), (124043519,87410122412,0), (125428619,733725484412,1), (126724500,42899049649,0), (127571879,565187555237,0), (127688400,803777186899,1),
  (127809900,501150150649,1), (128320200,523547217649,0), (129511019,823313752412,0), (130361400,613135485649,1), (131722200,672860997649,1), (132674879,677172890237,1),
  (132678000,304198164649,0), (134103719,924100553912,0), (134113439,955109826437,1), (135342900,61874342524,1), (135634619,957696154412,1), (136757279,766761158237,1),
  (136825200,896831667649,0), (138015900,949091490649,1), (142997400,397830347524,0), (143118900,95203311274,1), (143629200,117600378274,0), (144698400,472487237524,1),
  (145432379,957136227737,0), (145670400,207188646274,0), (147987000,976110174649,0), (150773400,431159316274,1), (151973939,269199649562,0), (152239500,84893550274,1),
  (152352900,808443242524,0), (153324900,543144651274,0), (153495119,271785977537,0), (154617779,80850981362,1), (155638379,103248048362,0), (157076939,381184984562,1),
  (157213019,815314799912,1), (157577519,361374245537,0), (159894000,420849555274,1), (160979400,879100656274,1), (161489700,901497723274,1), (162170219,462161047037,0),
  (162340200,938826168274,1), (163296000,570163335274,0), (163530900,991085991274,0), (166592700,47609543899,0), (166772639,593957121062,1), (171355619,663734650037,1),
  (172478279,472799653862,1), (173498879,495196720862,0), (173502000,1018104675274,0), (174927719,742124384537,0), (175073519,129404623037,1), (175203000,14902715899,0),
  (175438019,753322918037,1), (175583819,140603156537,1), (177581279,584784988862,1), (177649200,532879328899,0), (178839900,585139151899,0), (180541019,865308253037,1),
  (180686819,252588491537,1), (181561619,887705320037,1), (182684279,696770323862,1), (183821400,33878008774,0), (183942900,809109821899,0), (184453200,831506888899,1),
  (184633139,985905793562,0), (188811000,612157835899,1), (189736139,20032279187,0), (190625400,332505568774,0), (191359379,887145393362,1), (193444319,532551829037,1),
  (194839139,132017614187,0), (196465500,948113840899,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 1873981760963, [
  (907200,2102929556963,1), (9960181,2510726955976,0), (11532661,3160698135526,0), (18660780,762918370988,1), (19300561,1692134895151,1), (19629421,133547888251,0),
  (20758680,1292360149238,1), (21908880,1582633247738,0), (27011880,2870464600238,0), (29393161,2474787958651,1), (32114880,924719404613,0), (33124021,2633309421751,0),
  (37489921,2681214259501,1), (40960080,3156960415613,0), (43908361,2256105485026,0), (44872261,586901852776,0), (54034020,3007249650563,0), (54809881,357186749851,1),
  (55021561,320314541401,0), (58684500,516159574088,1), (61542061,2533580259526,1), (61768861,1570195308151,0), (63541681,452996425351,1), (64694700,2032938722588,1),
  (68845021,1261489068001,0), (72242280,1350841379738,0), (80593261,2448658047151,0), (80593380,224811060863,1), (82448280,692927536613,0), (82974661,417057428026,0),
  (86705521,575578891126,1), (90530881,2218942944226,0), (91071421,623483728876,1), (99262681,2314752619726,1), (100835161,2964723799276,0), (107615520,361596111188,1),
  (108070200,45199026338,1), (108931921,3171150100126,1), (112718520,1649427463688,1), (116314261,1076837693401,1), (118276200,2620861731338,0), (118695661,2278813622401,1),
  (122472000,446168739713,0), (123379200,675116535713,0), (140287021,1751424908626,1), (141132780,2568681897863,0), (144652921,1799329746376,0), (146235780,622936702238,0),
  (150844561,2337605923276,0), (153226080,2387061237488,1), (162184561,2672006576401,0), (166754700,1920953387588,1), (168931861,688310795026,1), (170704681,2804688460351,1),
  (171403020,291605276813,0), (171857700,3208784740088,0), (176053500,1034091748463,0), (176960700,1263039544463,0), (179833381,2022968607976,1), (182346120,3053288066063,1),
  (190137661,2768749463026,0), (194714280,3156604906613,1), (196812180,452470136738,0), (197693881,1337058431101,1), (199817280,1210859710988,1), (206807580,2974984246238,0),
  (207998161,2082839286151,0), (211910580,1029239050613,0), (216094921,2289265587001,1), (216333180,2145359556113,0), (217013580,2317070403113,0), (222116580,371325207488,1),
  (224286181,746957929726,0), (225439200,563131200713,0), (225858661,1396929109276,0), (229589521,1555450572376,0), (230542200,1850962553213,0), (233626561,3161942417026,0),
  (240373861,1178246635651,1), (241030620,1695465879188,1), (246133620,2983297231688,0), (247450021,869540395501,0), (265492080,1617162059363,0), (269135881,1826994271726,0),
  (269914680,2733282564863,0), (276094861,3040002830026,0), (277058761,1370799197776,0), (278566020,1467451294313,1), (280120680,2075368721738,1), (283171021,2731296589876,0),
  (283669020,2755282646813,0), (285223680,129623526113,0), (288772020,809537451188,0), (289509120,995557535438,1), (293875020,2097368803688,0), (295728181,1236893770351,0),
  (299715120,337643692313,1), (305397421,2093291250751,0), (311589061,2631567427651,1), (311815861,1668182476276,1), (313588681,550983593476,0), (315161161,1200954773026,0),
  (328599180,1375460377988,1), (329279580,1547171224988,1), (329676361,982272299401,1), (330640261,2546645215276,0), (333702180,2663291730488,0), (334382580,2835002577488,0),
  (336752521,673566059251,1), (337250520,109629107438,0), (347911200,2368894727588,1), (348500761,1860735038401,1), (352559520,739546616813,0), (353296620,925566701063,0),
  (354613021,3221232430501,0), (354658500,838117412213,0), (359761500,2125948764713,0), (364864500,180203569088,1), (365170561,573836897026,1), (366361261,1174824861526,1),
  (372473521,2535322253626,1), (375417180,256495800488,1), (376839421,2583227091376,1), (383031061,3121503268276,1), (384221761,488914684651,0), (387964080,189349038113,1),
  (401038020,39638273063,0), (402592680,647555700488,0), (402891181,355009257226,0), (411981120,2801321062313,1), (412560421,1211406737626,1), (413343000,2713871773463,0),
  (417084120,855575866688,1), (418446000,768126577838,0), (418752061,1749682914526,0), (418978861,786297963151,1), (428998680,844418809238,1), (429880381,2120955776101,1),
  (430420921,525496560751,1), (434101680,2132250161738,0), (436839361,100387786276,0), (438612181,2216765451601,0), (440354880,476778064613,0), (443915521,3025258094251,0),
  (445457880,1764609417113,0), (447740881,1435045599226,1), (448281421,3073162932001,1), (450560880,3052440769613,1), (451751580,119358203738,1), (456174180,1235478709238,0),
  (461776021,2339347917376,1), (465601381,749135422351,1), (465813061,712263213901,0), (470665620,1443498875438,1), (472027500,1356049586588,0), (473524261,292940348401,1),
  (477130500,2643880939088,1), (480871620,785585032313,0), (483461881,63225245476,1), (484002421,1701342578251,0), (490194061,2239618755151,1), (492786180,774427974863,1),
  (493766161,809006100526,1), (499039380,2352532425863,1), (501534061,2574019408276,1), (502992180,116514131738,1), (504142380,406787230238,1), (508054561,1553708578276,0),
  (509245380,1694618582738,0), (510054181,2706701292226,1), (511626661,123095923651,1), (514858680,3111233070488,0), (519182881,1924981439851,0), (519723421,329522224501,1),
  (525609000,1943972595338,0), (527105761,1468786365901,0), (529487161,2670762294901,1), (534453120,1373508041063,0), (535815000,1286058752213,1), (537583921,2877188595751,0),
  (540918000,2573890104713,0), (543775561,181888224526,0), (544966261,782876189026,1), (546367680,1362350983613,1), (554475780,174995362238,0), (555115561,516288877651,1),
  (557723880,994710238988,1), (559578780,1462826714738,1), (562826880,2282541591488,1), (567929880,336796395863,0), (572764381,3100827457351,1), (572976061,3063955248901,0),
  (581496181,3196637132851,1), (583068661,613031764276,1), (585200700,815098204463,1), (589396500,1873981760963,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 1623828298562, [
  (326041,2114648773099,1), (775861,1870914765274,1), (1569661,109323231649,0), (5429041,1876679936224,0), (9642780,1222941537287,0), (14088060,1033064180387,1),
  (15902460,559615069637,0), (23417100,1778430274937,0), (24804360,1268233383887,0), (26221860,1504646868887,0), (26550601,392820921124,1), (27503280,1614890209787,0),
  (31948560,1425012852887,0), (41277600,2170378947437,0), (45175741,1208811841099,1), (48142080,271377260162,1), (50048161,2698984103524,1), (57293341,2429896378849,0),
  (59138100,2562327619937,0), (60525360,2052130728887,1), (62396341,2191927541974,0), (69926101,3220450629874,1), (70323001,722866588999,1), (76998600,2954276292437,0),
  (79803360,2680492886387,1), (82423861,1296989923399,1), (88320661,2531006101024,1), (88551241,802865001724,0), (89302500,349995112937,1), (95441101,2030606445499,0),
  (95838001,2766598952749,1), (98627760,1810429047512,0), (100668841,2023949539474,0), (100941001,2528630115874,0), (103390560,2992807542887,1), (105771841,1785980702599,0),
  (116805780,341057024162,1), (118938661,1103193079774,0), (121251060,151179667262,0), (123065460,2911307104637,1), (133384860,622762355762,0), (134348760,2594326392512,1),
  (137444580,2231120622662,0), (138816601,1624659606124,0), (143919601,1386690769249,0), (145915441,1854105114724,0), (148440600,1288494434312,0), (152209260,2986275065012,0),
  (155305080,2623069295162,1), (156417361,2696806610899,1), (160744500,1917789802937,0), (162314161,697246240399,0), (163435741,2007151739224,0), (166173541,2464602944974,0),
  (166301100,1680443106812,0), (167688360,1170246215762,1), (168538741,1769182902349,0), (170069760,144647189387,1), (178605000,2309738475437,0), (185548860,1562194888262,1),
  (187692001,1716736437124,0), (188247780,1908851714162,0), (189290941,1448158275349,0), (194507460,1245525246512,1), (200817241,2034703686724,1), (204446041,2296624942474,0),
  (204895861,2052890934649,0), (205689661,291299401024,0), (218037841,3017819387599,1), (221269860,2346092233262,0), (223968780,2692749059162,0), (228414060,2502871702262,0),
  (231067501,1310789597749,0), (232186500,252007944812,1), (239089741,1866725684224,0), (239130360,2738040905762,1), (241829280,3084697731662,1), (244607580,1349236109537,0),
  (246274560,2894820374762,0), (249065161,3118929109774,1), (250186741,1195258060474,0), (256582501,120945413374,1), (259372260,2104390551887,1), (261413341,2611872548224,0),
  (262468080,1741184782037,0), (266516341,2373903711349,1), (280328580,2133133454537,0), (280804741,3001021587349,1), (285768000,1427853962312,0), (291324600,1190507266187,1),
  (292711860,680310375137,1), (294458101,2450551451749,1), (295093260,2888287896887,0), (295410780,1026967201037,0), (299561101,2212582614874,1), (299856060,837089844137,1),
  (299958001,2948575122124,1), (301556941,2679996960349,1), (301670460,363640733387,0), (306659941,2442028123474,0), (316049580,2917030799537,1), (319077241,2833043584849,1),
  (319530960,755589405887,1), (323058661,1285169249149,0), (324180241,2595074747974,1), (328432860,1464207720137,0), (330943741,816863168599,1), (335406841,778112687599,1),
  (335577060,1620987189137,1), (337391460,1147538078387,0), (344932441,2274050120974,0), (347710860,2092569877637,0), (348674760,830557366262,1), (357210000,2995648652312,0),
  (360087541,3122516788099,0), (360537361,2878782780274,0), (362452741,2427096745474,0), (362766600,2758301956187,1), (365190541,2884547951224,1), (365571360,2484518550137,1),
  (366434161,879222409774,0), (369631080,859300268912,0), (373679341,610134685099,0), (373951501,1114815261499,1), (375070500,154020776687,1), (378782341,372165848224,1),
  (383431860,2876467222637,0), (384713280,2986710563537,0), (388307941,1868103281599,0), (392931000,545969449187,0), (398809861,2710804777774,1), (402256260,2006403383762,0),
  (402573780,145082687912,1), (403912861,2472835940899,1), (405352080,1643197613912,0), (407019060,3188781879137,0), (416930101,3206452462999,1), (417327001,708868422124,0),
  (418925941,440290260349,1), (424879560,347154003512,1), (429427861,1282991756524,1), (434081041,1288756927474,0), (435324661,2517007934149,0), (438294780,928980032912,0),
  (440427661,2279039097274,1), (441073080,2427094958912,1), (441549241,355368047974,0), (444554460,265653565262,1), (452069100,1484468770562,0), (455202601,3038474460499,0),
  (455599501,540890419624,0), (457198441,272312257849,0), (458933580,2819043631412,1), (460305601,2800505623624,1), (460702501,302921582749,0), (472734360,1602634037012,1),
  (472803361,877044917149,1), (473827741,620888832349,1), (477456541,882810088099,1), (490594860,1994582709512,1), (491048341,1604004533224,1), (491558760,732570198137,1),
  (491876280,2104826050412,1), (500094000,2897661484187,1), (505650600,2660314788062,0), (505676941,2861973129724,0), (512515080,761313100787,0), (514182060,2306897366012,0),
  (515996460,1833448255262,1), (516178861,471098077774,1), (517203241,214941992974,1), (520832041,476863248724,1), (521281861,233129240899,0), (523197241,3015019754224,1),
  (527597280,2888723395412,0), (529196101,1204714599874,0), (529593001,1940707107124,1), (530375580,1153261773287,1), (531191941,1672128945349,1), (532042560,2698846038512,0),
  (534423841,1198057693849,0), (535815000,447982281062,1), (539526841,960088856974,1), (541371600,210635584937,0), (551717460,2617345600262,0), (560578741,3042571701724,0),
  (563000760,2300364888137,0), (566096580,1937159118287,0), (567468601,1036736597374,0), (572968501,1534760267749,0), (578071501,1296791430874,0), (578479860,484336038887,1),
  (579670441,1028213269099,1), (580861260,2692313560637,0), (585624060,641115507887,1), (589396500,1623828298562,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 6391347283564, [
  (221400,10762048993939,1), (226681,4101302122403,1), (1077181,1796270643653,1), (3439681,9405570466778,1), (4252500,628768586689,1), (4932781,5358959648528,1),
  (5969520,2661368581114,1), (6962760,5363384122339,0), (7881181,11380348897403,0), (8644860,12425407465714,0), (8874781,8687486725403,1), (8969281,8431372116653,0),
  (9819781,6126340637903,0), (11736781,930872860403,1), (12544200,12746263225939,0), (12587281,12638006423528,1), (12795181,12074554284278,0), (14288281,8027943466028,0),
  (15212581,852176993153,0), (18324781,11100355934153,1), (20241781,5904888156653,0), (20449681,5341436017403,1), (21092281,3599856677903,0), (21300181,3036404538653,0),
  (21942900,4680771291439,1), (22113000,4450268143564,0), (22979520,7635383877364,1), (23717581,5826192289403,1), (25741681,5011182969278,0), (26343720,7747265522239,0),
  (26592181,2706151490528,0), (26829781,2062206188528,1), (27437400,1905875417689,0), (29075760,3422304982339,0), (29597281,8573871974153,1), (30655681,5705388356153,1),
  (31298281,3963809016653,0), (34178760,10519375587964,0), (38102281,13547887270403,1), (38952781,11242855791653,1), (39160681,10679403652403,0), (39760200,3890089649689,0),
  (40427100,7657092639439,1), (43353720,12721280818489,1), (43839781,12010236781028,1), (44055900,2739692151439,1), (44447400,6879890713939,0), (45092520,5694304737364,0),
  (47457781,2204706046028,1), (49158781,11606808130403,1), (51188760,1481225842339,1), (53559720,12903256987864,1), (53581500,3843680912314,0), (54261900,2921668320814,1),
  (55962781,7178721342278,1), (56291760,8578296447964,1), (56770200,8864104945939,1), (57437100,12631107935689,0), (57973860,1628154749464,0), (64467781,12152736638528,0),
  (65318281,9847705159778,1), (66792600,13965599844439,0), (67205520,3753225597364,0), (69354781,12920117627903,1), (69854281,11566368981653,1), (70569720,3865107242239,1),
  (71271900,7895683617064,1), (71663400,12035882179564,1), (71895600,7050505408189,1), (73424581,11231558505653,1), (73823281,809555414153,0), (74673781,12516688977278,1),
  (74983860,6602170045714,1), (75524281,10211657498528,0), (75672720,10962177847864,0), (75694500,1902601772314,0), (76374900,980589180814,1), (78359281,2528219236028,0),
  (78404760,6637217307964,1), (79560781,13284069966653,0), (80086860,13699240651339,1), (82328281,5783570710403,1), (83178781,3478539231653,1), (83507760,13734287913589,0),
  (87714781,5197203053528,1), (88905600,12024520704439,1), (92534281,6147523049153,0), (92682720,1924028102239,0), (92863260,1056614780464,0), (93776400,10094803039564,1),
  (94008600,5109426268189,1), (94421520,8909217062989,0), (96219781,10171218349778,1), (97070281,7866186871028,1), (97807500,13973687674189,0), (99111600,12206496873814,0),
  (100517760,4696138167964,0), (102038220,3258520010989,1), (102910500,7058593237939,1), (103777020,10243708971739,1), (106099200,12079017271564,0), (108295081,798258128153,0),
  (109145581,12505391691278,0), (110351700,6316438574689,1), (113229781,6107083900403,1), (114795720,13995114004114,0), (115454700,13413509180314,0), (115497900,4013525337064,0),
  (115889400,8153723899564,0), (116800081,5772273424403,1), (117650581,3467241945653,0), (117738781,7898923324778,1), (119920500,12032608534189,0), (120787020,1205559226114,1),
  (121734781,11081099196653,0), (122585281,8776067717903,0), (124151220,1317440870989,1), (124312860,9817082371339,0), (125023500,5117514097939,1), (125305081,10746288720653,1),
  (125890020,8302629831739,0), (126155581,8441257241903,0), (129254220,8414511476614,1), (129415860,2901987935089,0), (130993020,1387535395489,0), (131986260,4089550936714,1),
  (132581581,5037628888778,1), (133432081,2732597410028,0), (133668360,11151574280089,1), (135599281,1529757396653,1), (137089260,11186621542339,0), (138234600,1227267988189,1),
  (138771360,4236479843839,0), (139595281,4711933268528,1), (141086581,10011644185028,1), (142713900,9169516802689,0), (143165581,4377122792528,1), (143337600,8324338593814,1),
  (143961181,6891603386153,0), (144016081,2072091313778,0), (144811681,4586571907403,1), (147136500,3176434957939,0), (147816900,2254422366439,1), (148003020,6361550691739,1),
  (148950781,7380917086028,0), (149846760,7911050493589,0), (151292581,10375596523778,0), (151528860,960908795089,0), (153316681,9560587203653,1), (153459781,9172756510403,1),
  (155781360,9210495140089,1), (156529681,852690506153,0), (156605281,647798819153,0), (157563900,7729112837689,0), (158947081,3642478256903,0), (159202260,9245542402339,0),
  (159797581,1337446778153,0), (160175581,312988343153,0), (160347600,13298353890064,1), (161114281,2439638243528,1), (161821681,522437458028,0), (164305260,2330447966089,1),
  (164783700,2616256464064,0), (165034681,5826705802403,0), (165885181,3521674323653,0), (168302581,6311462074403,1), (169249500,1235355817939,0), (170321400,4453541788939,1),
  (170469781,5108622061028,0), (171177181,3191421275528,1), (173480220,4532353196614,0), (173539681,10800721098653,1), (174352500,8332426423564,1), (175219020,11517542157364,0),
  (175957081,13590508849403,1), (177894360,7269416000089,0), (178036081,7955987456903,0), (178605000,2569847726689,0), (178831681,10470468050528,1), (178974781,10082637357278,0),
  (179682181,8165436571778,1), (179825281,7777605878528,1), (181793700,7590271760314,1), (182997360,354321563839,1), (185312581,2247327625028,0), (186896700,675177324064,0),
  (187336681,1432318304903,0), (187479781,1044487611653,0), (187563600,4442180313814,1), (188187181,13139451868028,0), (188424781,12495506566028,0), (191400181,4431555170528,0),
  (192042900,12384429128314,0), (192250681,2126523691778,0), (192893281,384944352278,0), (196465500,6391347283564,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 3068587410587, [
  (396781,11281622829874,1), (567000,2684415497462,1), (1360681,9975438325249,1), (1417500,9114240148712,1), (1566000,2674787128712,1), (4649281,5519044132999,0),
  (7425000,3375732373712,1), (10716181,11309930233999,0), (11048821,583580825224,0), (12001500,11284474464962,1), (12762061,1553709584824,1), (15819181,4394835797749,1),
  (15876000,6323938884962,0), (16151821,7680651430849,0), (16726500,12753763536212,1), (17599500,9715692249962,0), (18711000,4403079319337,1), (18922500,13490012799962,0),
  (19278000,4018907406212,0), (20128381,12567587760124,1), (20128500,10448732057462,1), (20519881,693883417624,1), (21127500,10439103688712,1), (21613921,4949660918599,1),
  (21883500,585431109962,0), (22509781,9340543689874,0), (23100361,6227127208699,1), (26762281,3577964992999,1), (29772061,6527724881074,1), (29862000,6189141722462,0),
  (30121081,6366148015624,0), (30712500,12618966373712,0), (32058000,6925390986212,0), (32829181,9368851093999,1), (37161000,3467843768087,1), (37633500,812339666837,0),
  (37932181,2453756657749,0), (43035181,9550827263374,1), (43726921,3008581778599,1), (44509500,7941504834962,0), (44622781,7399464549874,1), (47131081,11340163311874,1),
  (47344381,3711414183874,1), (48829921,10105652384224,1), (51619500,677542504337,0), (51880500,2947269964337,1), (51885061,4586645741074,0), (52234081,4425068875624,0),
  (52447381,10808484789499,1), (53298000,8992922702462,0), (60156000,9684239578712,0), (60377821,3798493150849,0), (62194381,269272355749,0), (63220500,9275996743712,1),
  (65480821,10895563756474,1), (65839921,1067502638599,0), (69733321,5132985059599,0), (70942921,8164573244224,0), (71653500,5786354963087,1), (72292500,3129246133712,0),
  (72429361,9442039534324,1), (72859500,2745074220587,1), (73858500,2735445851837,0), (73998061,2645566601074,0), (74347081,2483989735624,1), (74836321,12230055665224,1),
  (74951881,11005866348874,1), (76091281,6792877318624,0), (82158181,12583763419624,1), (82593000,12497648927462,1), (82782000,3028148261837,0), (83443500,4915308536837,1),
  (87261181,5668668983374,1), (87593821,8954484616474,0), (89041500,3346526321837,0), (89439361,403889788699,1), (91003500,4463738042462,0), (91570500,4079566129337,0),
  (91846321,3191905919599,1), (92421000,10509390780587,1), (92569500,4069937760587,0), (93055921,6223494104224,1), (93325500,8228430223712,1), (94176000,646089833087,0),
  (96673381,6926326509499,1), (98158921,13320564709849,1), (98204281,4851798178624,0), (99645361,585865958074,0), (101214061,7801558066699,0), (101317381,3302208511999,1),
  (101493000,4362640170587,0), (101563081,7639981201249,1), (102154500,6249800445587,0), (104271181,10642684279624,1), (107514421,642891576724,0), (107730000,136749126212,0),
  (108603000,11110842881837,0), (109075500,8455338780587,1), (109926000,872998389962,1), (110569561,9136049975449,0), (112131000,11834254320587,1), (112887000,1980581741837,0),
  (113959321,1250826779599,0), (115168921,4282414964224,1), (115951500,1572338906837,0), (116613000,3459499181837,0), (116655361,5559881254324,1), (116802000,8002163558087,0),
  (118573081,12613996497499,0), (119062321,8347897385224,1), (120317281,2910719038624,1), (121054500,12126956730587,1), (121338000,4928788253087,1), (121758361,12656951859949,0),
  (123038881,13234833714499,0), (123061500,8320541618087,1), (124173000,3007928687462,0), (124384500,12094862168087,0), (125420281,10007789644249,0), (125590500,9053581425587,0),
  (126441000,1471241034962,0), (126589500,9043953056837,0), (127579561,97900229824,1), (128533381,8458199977624,0), (128637000,2207490298712,1), (129487500,8637314949962,1),
  (131487181,1786510703374,0), (131598000,3315073650587,0), (132448500,9744898301837,1), (132682561,7194970835449,0), (134662500,2906830815587,1), (135324000,4793991090587,1),
  (135513000,9336655466837,0), (137785561,279876399199,0), (138768361,3618802114324,1), (140049000,6263280161837,1), (140899500,12693104813087,1), (141175321,6406818245224,0),
  (141772500,9655033526837,0), (142430281,969639898624,1), (144301500,10388073334337,1), (145151881,11293754574499,0), (145152000,2805732943712,0), (145543381,13432215273874,1),
  (146637421,3675827732974,1), (147533281,8066710504249,0), (148123861,4953294023074,1), (150403500,6920897747462,1), (151740421,10772898338599,1), (154224000,10671147375587,1),
  (154795561,5253891695449,1), (154885500,12558307650587,1), (155074500,3088806984962,0), (155357881,11475730743874,1), (155736000,4975967259962,1), (158193000,7981943983712,1),
  (160881361,1677722974324,0), (161806500,751680943712,1), (162445500,12106737156212,1), (163012500,11722565243087,0), (163863000,4140224852462,0), (164497921,7497327289849,1),
  (164767500,1859264295587,1), (165712500,10560421134962,0), (167902081,1816743781249,0), (168682500,7880846111837,1), (169646281,6125631364249,0), (170236861,3012214883074,1),
  (172154581,10066330126249,0), (172367881,2437580998249,0), (172759381,4576041697624,0), (173853421,8831819198599,1), (174942000,8199224171837,1), (175339861,10109285488699,0),
  (175792500,616883781212,0), (176904000,9316435892462,1), (177257581,3151235689999,1), (177470881,9534651603874,1), (178956421,1916724762349,0), (179172000,7779748239962,1),
  (180816181,5001423028999,0), (182007000,5858888674337,1), (182011561,10409883161074,0), (182218500,933657113087,1), (188244000,1632997629962,1), (188905500,3520157904962,1),
  (190504321,9621730570849,1), (191759281,4184552224249,0), (192496500,5757790802462,1), (192780000,12571787366837,0), (193158000,7644951077462,1), (194503500,1951375689962,0),
  (194872381,2634962557624,1), (195615000,10650927801212,0), (195826500,5725696239962,0), (196465500,3068587410587,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 1615435066361, [
  (3061800,17556547503611,1), (5817301,11501569069222,0), (29087100,1724620767986,1), (40449780,15484445521661,1), (43511580,6203660883536,1), (56881321,20292231224497,0),
  (58412221,11011446586372,1), (69536880,15593631223286,0), (70421400,15154462067861,1), (73483200,5873677429736,1), (84845880,19633502183411,0), (90561121,17890145788747,0),
  (93622921,24550473587872,1), (95153821,15269688949747,1), (96446700,24544432407611,0), (97671301,9536226439972,0), (110871180,3801575447786,1), (122472000,8712505671986,0),
  (127302721,22148388152122,1), (128289301,473813205097,0), (129820201,16414925642347,1), (131351101,7134141004222,0), (139958280,3910761149411,1), (162513421,10465518078247,1),
  (162921780,22581516127286,1), (166868100,12861562333736,1), (192893400,22251532673486,1), (204256080,10789460351786,0), (207317880,1508675713661,0), (208202400,1069506558236,0),
  (216094921,13522717723747,1), (217625821,4241933085622,0), (219156721,20183045522872,0), (230281380,20179430691536,0), (234227700,10459476897986,0), (251305621,1839847649872,1),
  (252836521,17780960087122,1), (253823101,21328282215472,1), (255354001,12047497577347,0), (286278300,4017520502111,1), (286516321,15378874651372,0), (287502901,18926196779722,1),
  (289340100,19958632939361,1), (290564701,364627503472,0), (292095601,16305739940722,0), (300702780,8496560617661,1), (303764580,24437673054911,0), (304649100,23998503899486,1),
  (322713601,7243326705847,0), (323257921,19637117014747,1), (324244501,23184439143097,0), (353637900,1615435066361,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 16659792049016, [
  (10478160,5636888882741,1), (11764321,11356011241807,0), (26025300,827865313391,1), (26631061,3060324267232,1), (28161961,19001436704482,1), (44396100,20808848710766,0),
  (51812460,19066730182616,1), (54874260,9785945544491,0), (60310861,658238831482,0), (67359600,14257706613266,1), (80899560,19175915884241,0), (95521561,14197265832982,1),
  (96446700,14366892314891,0), (98583361,20857593632107,1), (100556521,2730340813432,1), (102087421,18671453250682,1), (106924860,3343989148616,1), (122233860,7383860108741,1),
  (125295660,23324972545991,1), (148259160,16773830448491,0), (169447021,13867282379182,1), (174039721,11246825540182,1), (185844661,21512707841857,0), (186769800,5413664781641,1),
  (189831600,21354777218891,1), (217993561,3169509968857,1), (221055361,9829837767982,1), (231165900,9562721443391,0), (241644060,23761715352491,1), (254735161,7427752332232,0),
  (256266061,23368864769482,1), (257191200,18952691783141,0), (261301021,11901939749932,0), (270731160,23870901054116,1), (291476761,11685994695607,0), (296511721,219069676057,1),
  (301587300,23101748444891,0), (315127260,2798060640491,1), (327612600,7269821709266,0), (328660621,7097768878432,1), (330191521,23038881315682,1), (331722421,13758096677557,1),
  (333253321,4477312039432,0), (353637900,16659792049016,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 12529855743637, [
  (986699,16536025145756,0), (1530900,3249071105512,0), (3061800,19190183542762,0), (11187720,13245975297787,1), (12718620,3965190659662,0), (19595520,4712159507287,1),
  (22657320,11372487306412,1), (24188220,2091702668287,0), (29485739,7097874448781,0), (31434480,22058127972112,1), (35210700,846985669762,0), (36095339,12685409401781,0),
  (36697979,9337394506556,0), (36741600,16788098107012,1), (38272500,7507313468887,1), (39759779,56609868431,1), (46398420,1563105223912,0), (48648719,7422658583456,0),
  (49188060,2026537868587,0), (51710519,23363771020706,0), (55511039,16487844788531,1), (59058839,6134267304281,1), (59398920,15630729669787,1), (62120639,22075379741531,0),
  (68890500,23666797309387,0), (74674019,16812628923206,0), (77735819,7531844285081,0), (81536339,655918052906,0), (85084139,15524237644031,1), (85929660,6284780231962,1),
  (87460560,22225892669212,1), (93078720,13228644234037,0), (94371599,23523910049756,1), (103454939,10283323966031,0), (118350720,19360374588787,1), (123458699,23633095751381,1),
  (133144679,7044494772431,0), (138767699,2451069636131,0), (142033619,14410543487456,0), (145095419,5129758849331,1), (152443739,13122152208281,0), (153906480,11030372107987,0),
  (155437380,1749587469862,1), (155505539,3841367570156,0), (156108179,493352674931,1), (156968280,17690699907112,1), (158499180,8409915268987,1), (167266739,18234816014531,1),
  (167854799,2560255337756,0), (171120719,14519729189081,0), (171932220,22417574234287,1), (180340020,13883758443787,0), (190648080,15288614471362,0), (190818299,21231010315631,0),
  (192178980,6007829833237,0), (194424300,19299369244387,0), (195955200,10018584606262,0), (197486100,737799968137,1), (207142920,10734704160412,0), (209189099,15990096637631,1),
  (209932560,11198136805087,1), (210204720,17395031959537,0), (211463460,1917352166962,0), (214019820,11481673008037,0), (215550720,2200888369912,1), (222379139,2512074980531,0),
  (227389680,19546856834737,1), (228104100,16897283808637,0), (229635000,7616499170512,1), (231165900,23557611607762,0), (235214399,158169902006,0), (238480319,12117643753331,0),
  (241542119,2836859115206,1), (242081460,18076836007462,1), (242353620,24273731161912,1), (245143260,24737163806587,1), (245342639,21182829958406,0), (252292320,6459130733287,0),
  (252554879,23422350016181,0), (255616679,14141565378056,1), (258177899,18828924879881,1), (261239699,9548140241756,1), (264505619,21507614093081,1), (278823060,22335078370837,1),
  (280353960,13054293732712,0), (280971180,22604056480237,1), (293286539,14978309135906,1), (296950979,2349509602556,1), (305839919,9715558317581,0), (308901719,434773679456,1),
  (312702239,18780744522656,0), (314650980,20201971044487,1), (322976279,11739479942306,0), (328599299,7146054806006,1), (334927019,9824744019206,0), (338727539,2948817787031,1),
  (342275339,17817137378156,0), (348330780,17799885608737,1), (349001579,21129450282056,0), (353637900,12529855743637,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 13162450680758, [
  (2823779,40296487120579,1), (15138900,35096644962758,0), (16480379,14563323664579,1), (18132779,24464560384954,1), (22699440,12039282209333,1), (22963500,7703165599508,0),
  (28800360,28939611254933,0), (30353940,38243850599333,0), (30447900,3432791491508,0), (33441779,8632633649329,0), (38272500,18075807253883,0), (41096279,21734917844329,0),
  (45927000,2243880518258,0), (47098379,24935965318954,1), (48750779,34837202039329,1), (53581500,28448448908258,1), (54752879,38038249513954,1), (56405279,5902991108704,0),
  (59418360,7648399438058,1), (60971940,16952638782458,0), (61065900,24178074800258,1), (70061879,22206322778329,0), (71714279,32107559498704,0), (74727360,18021041092433,0),
  (78639660,4324301410808,0), (79368779,3173348568079,1), (82381860,2189114356808,1), (84199500,7157237091383,0), (87023279,16275632763079,0), (90036360,28393682746808,1),
  (93025379,19476680237704,1), (94677779,29377916958079,0), (99508500,17529878745758,0), (99610560,2185648144058,0), (100291079,27776526667579,1), (109257660,25069584719558,1),
  (109986779,13545990222454,1), (114919560,12558289798433,1), (115600079,11944599931954,0), (125295779,39750558612454,1), (130126500,38275162054508,1), (130228560,22930931452808,1),
  (130909079,38149168321954,1), (132950279,10816347681829,0), (133849379,19294704068329,1), (138563579,9214957391329,0), (143666579,3937648479454,0), (145537560,33303573107183,1),
  (148988279,30261801209329,0), (149158379,3462777332704,1), (153872579,35419525781329,0), (154091279,24984492297454,1), (156812879,16565061527704,1), (164467379,29667345722704,1),
  (164928960,18417922452308,0), (166630079,1208005938829,1), (168501060,27844288025933,1), (183103740,38983887021458,0), (183810060,38216929680308,1), (184490579,3755672310079,0),
  (189593579,40514858523829,1), (192363779,6422923021204,1), (194915279,24802516128079,1), (200018279,19525207216204,1), (204902579,24682931788204,1), (206067240,33524601940208,1),
  (210855960,7499352289808,1), (218048879,37310344836454,0), (220211579,8851005052579,0), (221376240,1860748468958,1), (225533279,35175157782454,0), (229030740,28065316858958,0),
  (233819460,2040067208558,1), (235520579,35055573442579,0), (235860660,31447416179558,0), (238290779,963637939954,1), (240842279,19343231046829,1), (241473960,28244635598558,1),
  (248496779,32445515241829,1), (249128460,12412708862933,1), (252428400,6708362540258,0), (256151279,3511304311204,0), (258824160,25988131098308,0), (259648740,6774105042083,1),
  (267643440,9855568176833,1), (270731279,36474987563704,1), (272091960,6953423781683,1), (274133160,36360772752683,1), (281787660,20528846017058,0), (283046400,27453645849008,1),
  (286040279,20643060828079,0), (297096660,30901487671433,1), (298355400,37826287503383,1), (301349279,4811134092454,1), (306009900,21994360767758,0), (306180000,10432808140133,1),
  (309003779,17913418287454,0), (312016860,31669253795558,0), (315005879,21114465762079,1), (316658279,31015702482454,1), (321224940,25141566404333,1), (321318900,32367002422133,0),
  (321489000,20805449794508,1), (324312779,2081491551829,1), (328879440,9309639668708,0), (330314879,5282539026454,1), (331967279,15183775746829,1), (336533940,35514208058708,1),
  (336627900,703148950883,0), (336798000,31178091448883,0), (339621779,28286059941829,1), (346547160,38717797422683,0), (350289360,36582610368683,0), (351842940,3850354587458,1),
  (352107000,41550733103258,1), (353278379,2552896485829,1), (354201660,22885870687058,1), (357943860,20750683633058,1), (361856160,7053943951433,1), (362585279,25556417401204,1),
  (375070500,36091448022008,0), (375853079,37057311305704,1), (377165160,17426585605808,0), (377894279,9724490665579,1), (382827060,4915290684683,1), (383896379,12925538140204,0),
  (385548779,22826774860579,1), (396216360,25664040206183,1), (398034000,30632162940758,1), (398136060,15287932339058,0), (399205379,39130106530204,0), (400857779,6994848124954,0),
  (405790560,41492500729058,0), (406471079,5393457834454,0), (407783160,38171868914558,0), (408512279,20097132319954,1), (411574079,116148922579,0), (413445060,25660573993433,1),
  (414514379,23298179794579,1), (421099560,9828647257808,0), (421780079,31598026224454,1), (424720379,12743561970829,1), (431475779,17367489779329,0), (436408560,20201288912183,1),
  (439130279,30469773974329,0), (442192079,10488790576954,1), (451011240,31340887907708,1), (451717560,30573930566558,0), (453710160,27253298752058,1), (455338379,23116203625204,0),
  (457501079,36693358966954,0), (460052579,13036456948204,1), (460271279,2601423464329,1), (462992879,36218487820204,1), (466320240,41713529562083,0), (467707079,26138741143204,0),
  (467925779,15703707659329,0), (475361579,39241025338204,0), (475580279,28805991854329,1), (481629240,10049676090833,0), (485956379,33488845279579,1), (488119079,5029505495704,1),
  (490889279,12974065118704,0), (493440779,31353658225579,0), (494072460,10228994830433,1), (495773579,18131789690704,1), (501265379,17656918543954,0), (501726960,36433563220433,0),
  (503428079,31234073885704,0), (512247240,30794959399583,1), (516574379,1824991808329,0), (517035960,4769709749183,1), (518737079,15402147150079,1), (519077160,34177058720183,1),
  (521507279,23346706773079,0), (524058779,41726299879954,1), (526731660,18345131984558,0), (535210740,25335674318333,0), (538638779,32653488006829,1), (541700579,12672504609454,0),
  (547653960,25514993057933,1), (549695160,12885846903308,1), (550519740,35708315972708,1), (550953900,19810646735258,1), (553947779,16821561271204,1), (557349660,39090415293308,0),
  (558514440,38789779107458,1), (558608400,3978719999633,1), (562962960,35887634712308,0), (566262900,30183288389633,1), (573823440,7125925636208,1), (576911279,14091918730579,0),
  (589132440,17498567290583,0), (589396500,13162450680758,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 51998566705066, [
  (1435439,13427543516108,1), (3212039,25620361624733,0), (8315039,8010667695983,1), (10206000,36530592308191,1), (10534320,35137177745266,1), (18699239,11441196230108,1),
  (20468160,21547570700791,1), (35369039,8886997380983,0), (37024560,35545426505416,0), (40472039,46248104770358,0), (43080239,37247594540108,0), (43874039,34508308817858,1),
  (47230560,20077452108541,0), (48572039,34002152879108,0), (53524800,49058329520566,1), (66339000,33912935102566,0), (66667320,32519520539641,0), (67774439,4384727714858,0),
  (74654039,53938653212858,1), (76601160,18929913495166,0), (85038239,2398380428858,1), (106811039,37205288969108,1), (115316039,7855799087858,1), (117195120,528198840766,1),
  (129831239,12736804341983,0), (130625039,9997518619733,1), (132734160,16312256289541,0), (136948439,40529549937983,1), (149290560,30310112094166,1), (163122120,13378516032016,0),
  (165049920,18397014391891,1), (165790800,43823015109316,1), (171789239,32858391548858,0), (188459039,30304192699733,0), (194922720,26871726811141,0), (196170239,3693988540733,1),
  (196964039,954702818483,1), (198184439,49096428065483,1), (203287439,31486734136733,0), (205468920,9055793223766,1), (215761439,43411616962358,0), (219429000,21776524421941,0),
  (222641039,37994741142233,0), (229635000,6308550025066,0), (239897160,46296329735791,1), (258200039,9521580945983,0), (262898039,9015425007233,1), (275890320,17765452653391,1),
  (282100439,34368801161108,1), (284935439,24585637867358,1), (286096320,2297478256516,1), (296030160,43678672530166,0), (307933920,21728578108141,1), (312586560,2705727016666,1),
  (318880800,31686604428691,1), (324539039,478765144733,1), (329642039,37839872534108,0), (331695000,16541210010691,0), (332023320,15147795447766,1), (341549039,51721388018483,0),
  (344157239,42720877788233,0), (344951039,39981592065983,1), (349649039,39475436127233,0), (363748439,27467704891733,0), (364807800,44536921619941,0), (368764920,36422209464391,0),
  (370628039,22050829071608,1), (374272920,3642946505641,0), (375013800,29068947223066,0), (386115239,7871663676983,0), (390878039,46406750661608,0), (404145720,12117658924891,1),
  (424897920,33804552258766,1), (428478120,50977592258266,1), (430908239,18210087590108,0), (438025439,46002833186108,1), (438684120,35509617861391,1), (439186320,45131868894016,1),
  (460278720,9500001719266,1), (467763239,970567407608,1), (470824920,46654869450016,1), (477629039,21895960463483,1), (495047160,44392579040791,1), (495319320,42514211688391,0),
  (497247239,9167271788858,1), (502739039,5921830127858,1), (504364439,36960017384858,1), (516838439,48884900210483,0), (528103800,16932536542441,1), (532015560,27454486051666,0),
  (534102239,46898552924483,0), (538865039,30462838590983,1), (551124000,41289969045691,1), (551452320,39896554482766,0), (555875039,26734660146608,0), (558483239,17734149916358,0),
  (559277039,14994864194108,1), (561386160,26306947438291,0), (563975039,14488708255358,1), (577942560,40304803242916,1), (578074439,2480977019858,1), (583177439,39842084409233,0),
  (583495920,43859679937516,1), (584236800,14314879336816,1), (588148560,24836828846041,0), (591774120,23373207180766,0), (593701920,28391705540641,1), (594442800,53817706258066,1),
  (615750239,39997456655108,0), (617111039,35301538274108,1), (620853239,22387762726358,0), (623574720,36866417959891,0), (623914920,34518458769391,0), (630314039,5445892454108,1),
  (634075560,37687146037291,0), (634120920,19050484372516,0), (647907120,20755549975141,1), (669501720,49716735151141,0), (669928439,15331294211108,0), (679707720,34248760754266,1),
  (680047920,31900801563766,0), (687192239,13344946925108,1), (691955039,51880033909733,1), (704040120,18137892769516,0), (704214000,29153558365066,1), (707264039,54021753441608,0),
  (713587439,29582983441733,0), (714476160,14170536757666,0), (717065039,35905903574108,1), (718690439,11973289512983,0), (725634720,47099077945516,0), (735840720,31631103548641,0),
  (738044039,18481296518483,0), (741238560,12700418165416,1), (747532800,41681295577441,0), (750141000,42003875556316,1), (760347000,26535901159441,1), (760675320,25142486596516,0),
  (770609160,11552879552041,0), (773603039,44978937640358,0), (778706039,27369243711608,1), (780815160,51055706473291,0), (793221239,32250248965733,1), (794015039,29510963243483,0),
  (799280039,27048174645983,0), (802924920,13637637654391,0), (816808320,22524829390891,1), (830076239,15010728783233,1), (835179239,52371836172608,1), (849592800,51913955563066,1),
  (851849039,49817637323483,0), (853504560,7465103754166,0), (853549920,43799243407516,0), (857130120,6001482088891,0), (859057920,11019980448766,1), (859798800,36445981166191,0),
  (860354039,20468147442233,1), (866677439,51000178760483,0), (867336120,45504309010141,0), (878724720,34962667264891,0), (896415239,5967912981983,1), (904984920,23870297640016,1),
  (918188039,40774821522233,1), (921590039,29035025569733,0), (923699160,54387270189541,0), (923971320,52508902837141,1), (931391039,10919175702233,1), (941208239,16306336895108,0),
  (946311239,53667444284483,0), (969570000,11781833273191,1), (980104320,49891245631516,1), (983166239,36427924101983,0), (987929039,19992209768483,0), (990038160,36301638587041,0),
  (1004939039,16264031324108,0), (1006594560,50299494391666,1), (1007547239,7263521093858,1), (1008341039,4524235371608,1), (1014664439,35056266689858,0), (1026031320,7770761504641,1),
  (1032241439,29371455586733,0), (1035965160,49151955778291,0), (1039121039,23954579766608,0), (1046171160,33683981381416,0), (1049505239,27385108300733,0), (1062727560,47681837186041,0),
  (1066175039,24830909451608,0), (1074680039,50452220888483,1), (1079378039,49946064949733,1), (1094298239,37723532213858,0), (1098153720,4740624981766,1), (1098580439,20328639785483,0),
  (1101415439,10545476491733,0), (1108359720,44243451903016,1), (1108699920,41895492712516,0), (1159031568,35888012608996,1), (1178793000,51998566705066,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 26843705241979, [
  (119,41632001550452,0), (168480,35686476128929,1), (243119,34266299456702,1), (1869480,11968915387054,1), (1944119,62108653371077,0), (2209680,38986310666929,1),
  (3402000,58810852328854,1), (3402119,17914440808577,1), (3570480,67653623215804,1), (3910680,15268749925054,0), (4082400,33443374317979,0), (5103119,45756794722952,0),
  (5271480,43936062473929,1), (5346119,38391092629202,1), (5783400,9725813576104,1), (7484400,65410521404854,1), (7630200,8930317749979,0), (8505119,22039233981077,0),
  (8673480,75903209560804,1), (8748119,14673531887327,0), (9331200,64615025578729,1), (10374480,52185648818929,1), (11907119,77723941809827,0), (11975040,56789703674329,1),
  (12393000,69564777385729,0), (12587400,73660107749854,0), (13608119,26164027153577,1), (13851119,18798325059827,1), (14288400,49942547007979,0), (14434200,72864611923729,0),
  (15309119,54006381067952,1), (15795000,22129655901979,0), (15989400,26224986266104,0), (17010119,2446466411702,0), (18779040,41321729277454,0), (20412119,58131174240452,0),
  (20480040,17604168535579,0), (21160440,71638959095329,1), (22113119,6571259584202,1), (22356119,78607826061077,0), (23814119,34413613498577,0), (24562440,24203837611579,0),
  (26263440,486276869704,0), (27216119,10696052756702,1), (27459119,3330350662952,0), (30618119,66380760585452,1), (30861119,59015058491702,1), (32319119,14820845929202,1),
  (34528680,64766267995054,0), (37422000,60873248915104,1), (38782800,10138292893354,1), (39123119,46787993016077,0), (39631680,73015854340054,1), (40824000,13438127431354,1),
  (40824119,74630346930452,0), (40992480,22280898318304,0), (41067119,67264644836702,1), (42525000,69122835260104,0), (42525119,23070432274202,0), (43885800,18387879238354,0),
  (44712000,15942466143229,0), (45586800,74072587067104,1), (45927119,78755140102952,1), (46170119,71389438009202,0), (47287800,50355026325229,0), (48136680,33830319201304,0),
  (48988800,26637465583354,1), (49572119,47671877267327,0), (51030119,3477664704827,1), (51098040,67101686605579,0), (51516000,474491746354,1), (51710400,4569822110479,0),
  (52731119,31320018619202,0), (53411400,60254529939229,0), (54091800,34887051928354,1), (54432119,59162372533577,1), (54675119,51796670439827,1), (55112400,36536969197354,0),
  (55258200,59459034113104,1), (56133119,7602457877327,1), (56301480,47029657353304,0), (56619000,8724078091354,1), (56959200,35741473371229,0), (57834119,35444811791702,0),
  (57902040,51633712208704,0), (58320000,64408785920104,0), (59778119,55921463612327,0), (60283440,2548673455954,0), (61984440,58233381284704,0), (62062200,43991059716229,1),
  (62937119,39569604964202,1), (63180119,32203902870452,1), (63763200,20273498974354,1), (64706040,36165737811829,1), (66339119,15852044222327,0), (66407040,12448177069954,1),
  (68040119,43694398136702,0), (68283119,36328696042952,0), (71442119,19976837394827,0), (71685119,12611135301077,1), (72190440,74732553974704,1), (78754680,3925568700679,1),
  (79947119,384069825452,1), (81648119,28226423739827,1), (81891119,20860721646077,1), (82156680,35892715787554,0), (83349000,55717257449479,1), (83857680,12175155045679,1),
  (84709800,4982301427729,1), (85050119,4508862997952,0), (85218480,40842467594554,1), (85293119,76545429474827,1), (86410800,60667009256479,1), (86751000,8282135965729,0),
  (86751119,32351216912327,1), (86994119,24985514818577,1), (87259680,44142302132554,1), (88452119,60193570826702,1), (89132400,38599365783604,0), (90153000,40249283052604,0),
  (90153119,8633656170452,0), (90321480,49092053939554,0), (90396119,1267954076702,0), (91513800,68916595601479,0), (91854000,16531722310729,1), (91854119,36476010084827,0),
  (95424480,57341640284554,0), (95742000,19036061022604,0), (96957119,40600803257327,0), (97637400,78816099215479,0), (97783200,22335895560604,1), (98658119,68443157171702,0),
  (98726040,38228134398079,0), (99338400,55098538473604,1), (100602119,9517540421702,0), (101039400,31380977731729,1), (101107440,68545364215954,0), (101185200,54303042647479,0),
  (102128040,70195281484954,0), (103761119,72567950344202,0), (104247000,59252794454479,1), (105530040,22760160001204,0), (106210440,76794950560954,0), (107163119,48850389602327,1),
  (107231040,78444867829954,1), (107911440,53077389819079,0), (108864119,76692743516702,0), (109107119,69327041422952,1), (109612440,29359829077204,0), (110565119,25132828860452,0),
  (110633040,31009746346204,1), (112266119,52975182774827,0), (112334040,7292185604329,0), (113967119,1415268118577,0), (114035040,62976893433079,1), (114715440,37609415422204,1),
  (116416440,13891854680329,0), (117369119,57099975947327,0), (117612119,49734273853577,1), (120771119,33382415205452,1), (121014119,26016713111702,1), (122472119,61224769119827,0),
  (122715119,53859067026077,0), (124681680,78171845805679,1), (125533800,70978992187729,0), (125874119,37507208377952,1), (126117119,30141506284202,1), (126382680,54454285063804,0),
  (127575119,65349562292327,0), (128935800,23543870703979,1), (130977000,26843705241979,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 69007059632989, [
  (3207600,8897731228864,1), (11809919,10534332276707,0), (26171100,51480154862614,1), (49134600,94062578496364,0), (71587800,51625735798114,0), (88354919,81505038332957,1),
  (95061600,53117940386989,0), (137781000,72282630681739,0), (151729319,118245160376582,1), (163441800,95845944956239,1), (164899919,26366259012332,0), (172554419,33463329617957,0),
  (175713419,98446153148582,1), (186915600,97338149545114,0), (209368800,54901306846864,0), (212698019,98707852211207,1), (220619819,56009310450332,0), (230155020,71026821802414,1),
  (232332300,97483730480614,0), (255295800,13956668737489,1), (276082020,30082183693039,1), (304819319,7967601735332,1), (325644419,49295256353582,0), (336457919,121375150489832,1),
  (344972520,31719969217414,1), (361394460,125426951186014,0), (373442519,121636849552457,0), (407321460,84482313076639,1), (436826520,75940178375539,0), (442333019,59400999626207,0),
  (449987519,66498070231832,0), (452227860,125718113057014,0), (453248460,43537674967264,0), (457909319,23799528470957,1), (461565659,106191521078882,0), (465563819,30896599076582,1),
  (476211960,86120098601014,1), (480712320,73246931068789,1), (482753520,34995540266164,0), (489547919,11097591848582,1), (492949800,100343355999364,0), (515913300,16816294256239,0),
  (521118360,1246413204514,0), (522138960,45175460491639,1), (526532519,11359290911207,1), (528680520,120160387533664,1), (538110659,51052741758257,0), (542108819,101867305132832,1),
  (552654900,84948172070239,0), (572566320,117467140226914,1), (573747419,89165368510457,0), (584803800,18454079780614,1), (590008860,2884198728889,0), (595529820,33940078483789,0),
  (598581900,44003533960864,1), (607767300,61036503414364,0), (610732019,89427067573082,1), (613992960,89395669649764,1), (635935860,88049045996389,0), (650292419,34026589189832,0),
  (664420320,35577864008164,1), (667472400,45641319485239,0), (679622519,27191217646832,1), (681862860,47104407887014,0), (683716259,73957475610257,1), (687544319,110602161262832,1),
  (695198819,117699231868457,0), (710347320,120742711275664,1), (711868500,1857853133614,1), (713399400,4696681375864,1), (727789860,6159769777639,0), (745072139,110694362521982,0),
  (756274320,79798073166289,0), (757795500,87022700401114,0), (759326400,89861528643364,1), (771743819,62560452547832,0), (775400159,18842959778882,0), (779602439,86661376419857,1),
  (787256939,93758447025482,1), (805253400,48916890533989,1), (821617139,55555583201357,1), (840367019,50120214988082,0), (844460759,96886472951507,1), (849649500,5133424182364,0),
  (852857100,71133581155114,1), (855943319,14518743832832,0), (859599659,96910736440757,1), (895576500,90298271449864,0), (905816639,7513874486357,0), (913471139,14610945091982,1),
  (918540000,6771209706739,1), (928490159,34674886514507,0), (932488319,85489449889082,1), (938101619,48657473207582,1), (948001439,116687444366732,1), (967164300,72916947614989,1),
  (967674600,31826728570114,0), (982361639,78484580542607,1), (989896259,105621329081507,0), (990638100,74409152203864,0), (997550759,112718399687132,1), (1001111519,73049212329332,0),
  (1005035159,105645592570757,0), (1009237439,47354523834857,0), (1012689659,112742663176382,1), (1014646619,119628179263832,1), (1016891939,54451594440482,0), (1059018300,117137156773114,1),
  (1066561139,30442871827607,1), (1081580159,50506813250132,0), (1091191619,64489399943207,0), (1093436939,125422300496732,0), (1098846119,71586470548832,1), (1101091439,6409885725482,1),
  (1102768020,49735609985539,0), (1105455600,35102299618864,1), (1135451639,94316507278232,0), (1143106139,101413577883857,1), (1150640759,2440841045882,1), (1158295259,9537911651507,1),
  (1169981939,70283521176107,1), (1173434159,9562175140757,0), (1175391119,16447691228207,0), (1177636439,77380591781732,1), (1188080460,18970892101639,0), (1194622020,93955819143664,0),
  (1217585520,10428757400539,0), (1227185759,73411547102132,1), (1234840259,80508617707757,1), (1242324659,73435810591382,1), (1246526939,15144741855482,0), (1249979159,80532881197007,0),
  (1251936119,87418397284457,1), (1255950360,102789115715764,0), (1263512520,95593604668039,1), (1273708800,34831935024364,1), (1279934460,63191101259764,1), (1303730759,18272767781507,0),
  (1303850639,124342575225107,0), (1305420419,74953896235457,0), (1311385259,25369838387132,1), (1319635800,119996782291864,0), (1325861460,22246463150389,1), (1328481119,32279617963832,1),
  (1330726439,93212518517357,1), (1332403020,97231390192414,1), (1336135619,39376688569457,1), (1342599300,36469720548739,1), (1347804360,20899839497014,1), (1372741139,62106725298857,1),
  (1376288820,94538142885664,1), (1380395639,69203795904482,1), (1388526300,121634567816239,1), (1393731360,106064686764514,0), (1397274419,34009258126082,0), (1407271439,38073739196732,0),
  (1412680619,110347394625707,1), (1422215820,53593504776289,1), (1440678960,109049095942264,0), (1445179320,96175928410039,0), (1456940639,14065016583857,0), (1457416800,123272353340614,0),
  (1463642460,25522034199139,1), (1468142820,12648866666914,1), (1483816439,109044445252982,0), (1485585360,24175410545764,1), (1486605960,68104457832889,1), (1489225619,55208615305082,1),
  (1491470939,116141515858607,0), (1496880119,62305685910707,0), (1508548860,66757834179514,0), (1517121900,107877169411489,0), (1531512360,109340257813264,0), (1553523419,114824008392332,1),
  (1563048900,66932531302114,1), (1565770619,69835984457,1), (1573425119,7166906590082,1), (1577439360,68395619703889,1), (1584481500,106676126693614,1), (1608975900,25987893192739,0),
  (1625219759,64130762464007,0), (1626909419,120811890917957,1), (1628887320,58506861349414,1), (1631939400,68570316826489,1), (1637722919,66782299677332,0), (1646329860,70033405228264,1),
  (1653372000,108313912217989,1), (1654902900,111152740460239,1), (1676335500,24786850474864,0), (1677866400,27625678717114,0), (1699299000,67369274108614,1), (1701996300,48350164749364,0),
  (1706613419,4546449751082,1), (1714267919,11643520356707,1), (1723793400,112790525984614,0), (1768189500,69007059632989,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 115525858657327, [
  (327240,56279155066252,0), (10703459,82435766930576,0), (23937120,91914941727727,1), (28904040,26726225159752,1), (32393639,8808902044001,0), (33666959,66057911686826,1),
  (35550900,93773640544702,0), (39537839,68169528494126,1), (44213040,46925579960377,1), (55357139,118540532177126,1), (55507799,99803572535726,0), (59079899,66429143072351,0),
  (73470359,54484227314576,1), (78320639,102162676933376,0), (79593959,33302201199326,1), (81464940,125502889896502,0), (93736440,110667499326502,0), (96433859,38106372070826,1),
  (99835740,124520218581877,1), (101434799,67047862048226,1), (105006899,33673432584851,0), (122472000,24901726308577,1), (122799240,91764508094377,1), (123445620,34046519866477,1),
  (146409120,1290809378977,0), (147361799,34292151560726,0), (150933899,917722097351,0), (166685040,82410932988502,1), (183320820,110246007856102,1), (185226059,109295449530326,1),
  (196295400,116702637885952,1), (232975559,49217317040951,0), (237289500,113342144624827,0), (260253000,80586434137327,1), (260580240,21339730546252,1), (278902559,16461606553451,1),
  (284190120,56975517207727,1), (288598259,88014636351701,1), (292136339,14122606189751,0), (318754440,123319175864002,1), (318767400,26078505537202,0), (321101820,39821230307977,1),
  (324051840,100683073500127,0), (324829559,109815381442826,0), (326068859,437305010201,0), (330919139,48115754629001,1), (331025940,108483785294002,1), (332192459,105364764271826,1),
  (338063339,107476381079126,0), (341717940,90563465376502,1), (353989440,75728074806502,1), (357605399,105735995657351,1), (371995859,93791079899576,1), (382725000,116071787165452,1),
  (383052240,56825083574377,0), (399809639,125091674274626,0), (401082959,56231198540576,0), (406662120,92460870235852,0), (421971120,112660225036477,1), (422923799,89976859389476,0),
  (426938040,47471508468502,1), (443573820,75306583336102,1), (449901540,14715797981002,0), (458882820,95505938136727,0), (461832840,30258295952002,1), (479511900,49007502878452,0),
  (484796340,123612070841377,0), (491770440,5303297258377,0), (520506000,45647009617327,1), (520833240,112509791403127,1), (544443120,22036092687727,1), (567406620,115389867577102,0),
  (578667359,72499868082701,0), (584304840,65743648980127,0), (587682540,70400505809752,1), (594329400,11338435817827,0), (604318320,98235580677352,0), (610203899,51689073352976,1),
  (624594359,39744157595201,0), (624934440,22868330369002,0), (629551440,60988005087127,1), (630717959,18562131479951,0), (633167399,35311218109226,1), (636588839,20673748287251,0),
  (643305240,21885659054377,0), (647557859,23366302351451,1), (652558799,52307792328851,0), (653681459,2184276236201,0), (656130899,18933362865476,0), (659552339,4295893043501,1),
  (698335139,38289041482751,1), (722085840,121428356808877,0), (726790320,7611448328602,0), (736350059,94555379810951,1), (739751940,111308748685252,0), (774986940,63717647627752,0),
  (780759000,10707585097327,1), (804049740,44814656395627,1), (807063059,18099392077826,1), (816758759,89652421876076,0), (847935540,35461081289752,0), (862685759,56896711388576,1),
  (866223839,109114166603501,1), (870899040,2705370802252,1), (877545900,69752786187202,1), (897458940,99203000655877,1), (905006639,16997829665876,0), (906279959,74246839308701,1),
  (926194500,13437227637952,1), (928120799,107992500157601,0), (931692899,74618070694226,0), (941503500,33636582438577,1), (950933639,110351604555251,0), (952206959,41491128821201,1),
  (958077839,43602745628501,0), (973897139,93973749311501,0), (974047799,75236789670101,0), (975170459,25113273577451,0), (987043320,98781509185477,1), (997011299,58858934426351,0),
  (1000017900,105238139215327,1), (1005302340,53733221801377,1), (1055633988,43011124407187,0), (1064302740,9875231875627,1), (1080802559,101106521908451,0), (1087912620,45511018537102,1),
  (1103766059,84728666664701,0), (1124824320,28356731637352,0), (1128552059,41028389419076,0), (1138247759,112581419217326,1), (1145440440,79098966705877,1), (1164749339,22311533811626,1),
  (1184174759,79825708729826,1), (1204805459,113553691893701,1), (1224720000,92050932807952,1), (1225047240,32804229216877,0), (1226646299,21189867365726,0), (1227768959,97175836649951,1),
  (1233639839,99287453457251,1), (1244608859,101980007521451,0), (1247296320,63842084665477,0), (1248657120,68440015878352,1), (1249459139,23548971763376,0), (1253181899,97547068035476,0),
  (1262605320,84041439466102,1), (1283221440,8674189157752,0), (1288518840,112147572170752,1), (1295536799,98165787011351,0), (1299108899,64791357547976,1), (1324555740,101045292732502,0),
  (1333401059,47059599604076,1), (1347519240,68289582245002,1), (1348165620,10571594017102,0), (1356364559,30681744360326,1), (1385077320,119526792494227,0), (1398051900,125983422524077,0),
  (1404114059,96713097247826,1), (1405693440,44159542185877,1), (1408040820,86771082006727,1), (1414368540,26180296651627,1), (1421015400,93227712036577,0), (1426299840,41722794622627,0),
  (1427077559,80335242004076,1), (1428656940,11403831698377,1), (1436773259,25778786425451,0), (1459736759,9400931181701,0), (1479094139,111989390079626,0), (1486238339,45240531152876,0),
  (1497207359,47933085217076,0), (1505780399,43500145731101,1), (1508910120,33500591358352,0), (1509201839,28862675909126,1), (1520170859,31555229973326,0), (1526294459,10373203858076,0),
  (1529186040,114620714967877,0), (1543487400,2603579687827,1), (1545821820,16346304458602,1), (1548135299,44118864706976,0), (1551707399,10744435243601,0), (1566097859,124909004862701,0),
  (1571098799,27741009463226,1), (1574670899,120476065376726,1), (1578709440,52253148957127,1), (1597634399,104098210132976,0), (1607445000,92596861316077,0), (1607772240,33350157725002,1),
  (1631926559,86366452189076,1), (1654890059,69988596945326,0), (1668293820,51831657486727,1), (1674621540,117350357508502,0), (1677853559,53610741701576,1), (1681268400,58288287516577,1),
  (1686552840,6783370102627,1), (1689371759,97841349497951,0), (1735298759,65085639010451,0), (1748566559,103264239345326,0), (1768189500,115525858657327,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 88271560142567, [
  (32724000,34149536561942,0), (35275500,85648792495067,0), (45927000,6382283923817,1), (59940119,113743990755796,0), (63342000,21593180875067,1), (65893500,73092436808192,1),
  (67740419,3300053902546,0), (90660179,108495798031021,1), (96511500,60536081121317,1), (97362000,77702499765692,1), (105867119,72799352646421,1), (112671000,8369579233817,0),
  (128830619,115381776280171,1), (136587179,67551159921646,0), (142438500,104756290279442,1), (162850500,12312396236942,0), (174757619,74437138170796,1), (178159500,69088961081942,1),
  (182514179,26606521812271,1), (205477679,69188945446021,0), (243648119,76074923695171,0), (251404679,28244307336646,0), (301736327,91731143743276,0), (303353219,111123533916796,0),
  (306180000,88817488650692,0), (336798000,76261132963817,1), (343258679,72464516494771,0), (349280219,70178895807421,1), (352107000,6928212431942,0), (367416000,63704777276942,0),
  (370712819,34256799972796,1), (395207219,29234257698046,0), (395819579,35414168410021,1), (402691500,61082009629442,0), (404028119,55199657408296,0), (418170719,71816681331796,0),
  (439603319,35894585497171,0), (441134219,114399104965546,0), (458824500,59080271766317,1), (462566819,78477009130921,0), (463806000,33516952735067,0), (464097719,30872043222421,1),
  (484339500,69634889590067,1), (485530319,121059432764671,1), (487673579,79634377568146,1), (494424000,20960597048192,1), (499648500,301969058192,1), (510024719,116036890489921,1),
  (514957500,57078533903192,0), (530266500,113855098748192,0), (533600579,38689739458771,0), (541809119,58475228457046,1), (546871500,28644035310692,0), (554420819,122697218289046,1),
  (589130939,10588806073246,1), (597051000,32586852313817,1), (612360000,89363417158817,1), (621790139,87965073291496,1), (625454579,82909948616896,0), (633663119,102695437615171,1),
  (635057939,95753653340746,0), (648418079,125492372250646,1), (658021439,12226591597621,0), (667717139,47020435182121,1), (671381579,41965310507521,0), (679590119,61750799505796,0),
  (680984939,54809015231371,0), (692201819,125972789337796,1), (700245000,13620891550067,1), (702553619,104333223139546,1), (703768500,84738911648192,0), (708750000,59175592616942,1),
  (717308579,1020672398146,1), (725517119,20806161396421,0), (733681919,103204970889421,1), (734386500,72182555961317,1), (736607639,48658220706496,0), (749695500,2849635429442,1),
  (754677000,103395801775067,1), (780313500,116402765119442,0), (785295000,90839446088192,1), (786199079,2658457922521,1), (790519500,70180818098192,0), (795622500,47069844587567,1),
  (800604000,21506525556317,0), (805828500,847897566317,1), (807124500,111079240037567,1), (810931500,103846409432567,0), (815913000,78283090401317,0), (821137500,57624462411317,0),
  (822433500,41746319505692,1), (828461639,92878429864621,1), (836446500,114401027256317,1), (837742500,98522884350692,1), (841729439,100667009913871,0), (848499419,63898118304421,0),
  (871462919,106480541938171,0), (874388639,51933791755246,0), (897682500,89288315882567,0), (912991500,19955395350692,1), (916393500,88621069928192,0), (917346179,2039738946646,0),
  (920315639,10989153645871,0), (931702500,19288149396317,1), (947011500,76064714241317,0), (975807000,26723175745067,0), (986280419,67173689353171,1), (1009200179,46259948104771,0),
  (1021734000,70943384903192,1), (1025257500,15951919624442,1), (1047370619,53145926353921,0), (1055127179,5315309995396,0), (1070334119,95728349987671,1), (1071184500,60172128782567,0),
  (1086493500,116948693627567,1), (1097995500,54848603700692,1), (1101802500,47615773095692,1), (1107075719,88194536575546,0), (1112008500,1393826074442,0), (1117111500,104392337940692,0),
  (1127317500,58170390919442,1), (1128613500,42292248013817,0), (1139224619,97366135512046,0), (1142626500,114946955764442,0), (1153002719,47249898466171,1), (1159231500,29735892326942,0),
  (1162188119,13839073768921,0), (1169944679,92117942787271,0), (1174540500,86512457171942,0), (1189849500,17179536640067,1), (1191955500,101723354123192,1), (1192908179,8590881044146,1),
  (1203862500,89834244390692,0), (1215871679,51173304677896,1), (1221893219,48887683990546,1), (1222573500,89166998436317,1), (1234480500,77277888703817,1), (1237032000,2667659260067,1),
  (1237882500,19834077904442,1), (1252341000,59444224105067,1), (1266289319,55548011789671,0), (1267820219,7943045881171,1), (1281987000,27269104253192,1), (1283809500,64054287062567,1),
  (1297296000,84045669098192,1), (1312216319,14603373680296,0), (1312605000,14712748566317,1), (1313747219,93107893148671,1), (1343223000,2156392879442,0), (1359674219,52163255039296,0),
  (1360286579,58343165751271,0), (1377364500,60718057290692,0), (1397655000,91931303104442,1), (1404070319,58823582838421,1), (1419484500,112171097053817,0), (1423291500,104938266448817,0),
  (1429177079,59980951275646,0), (1437385619,79766440273921,0), (1446700500,30949066789442,1), (1449997319,17878944729046,0), (1461743939,115407079633246,0), (1462009500,87725631634442,0),
  (1464115500,46159963740692,1), (1472960819,60461368362796,1), (1479424500,102936528585692,1), (1480720500,87058385680067,0), (1494403139,66673861474621,1), (1498067579,61618736800021,0),
  (1512594000,15769943455067,1), (1525351500,21047252366942,1), (1527903000,72546508300067,1), (1529239619,123986649432046,0), (1543994579,20674098690646,0), (1544062500,20380006412567,1),
  (1553597939,33517803414496,0), (1558521000,59990152613192,0), (1559371500,77156571257567,0), (1573830000,116766717458192,1), (1576561439,76100227048246,1), (1586257139,110894070632746,1),
  (1589921579,105838945958146,1), (1589989500,64600215570692,1), (1603476000,84591597606317,1), (1609220639,27367008889621,0), (1635848579,64894307848771,1), (1645451939,77738012572621,1),
  (1649403000,2702321387567,0), (1652221919,40969120963171,0), (1655147639,112531856157121,0), (1675185419,83551544596921,1), (1691378939,36793374463246,0), (1698148919,24482853796,1),
  (1724038139,114169641681496,1), (1737305939,121958221730746,1), (1737571500,100827915829442,0), (1744075919,85189330121296,1), (1768189500,88271560142567,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 103040660823454, [
  (1129561,183348894604583,0), (5181840,62740776799054,1), (6726841,236446549614983,1), (7608481,231879377830808,0), (12641281,74692021504808,0), (13989240,84006377155054,0),
  (16907400,213529465875079,1), (20563200,133266228570829,1), (22191840,83364742661554,1), (23030881,158114326595933,0), (23242561,236971205847083,0), (23257800,205348626082954,1),
  (24195240,96380756672554,1), (28134000,84217199917204,1), (28839841,51862055145608,0), (33917400,234153431737579,1), (34207441,43704130871108,0), (34938000,92466786262204,0),
  (37573200,153890194433329,1), (39385080,112327556266279,0), (40267800,225972591945454,1), (40902840,106051105110304,1), (42712441,64328096733608,1), (42906240,119067119121304,0),
  (47774761,68840053032458,0), (52174800,2202562337329,0), (54089280,108981890693029,1), (54674881,181913728472183,0), (55009681,92736354811808,0), (56284200,176576556882079,1),
  (57912840,126675070972804,1), (58978800,10452148682329,0), (59916240,139691084983804,1), (62153881,14777763851558,1), (63179881,202537694334683,1), (63514681,113360320674308,0),
  (63855000,127527528228454,0), (64784761,110087984757458,1), (64825441,117950407976108,1), (69638400,39256954336954,1), (69887761,122462364274958,1), (70545481,146289919501433,1),
  (70659000,135777114573454,1), (71684881,223161660197183,0), (73289761,130711950619958,0), (77122681,146358666054308,0), (80865000,148151494090954,0), (85627681,166982631916808,1),
  (89186281,22100908555433,1), (92116080,176261850440029,0), (92658481,199912230743933,1), (93633840,169985399284054,1), (95637240,183001413295054,1), (101163481,220536196606433,1),
  (104905800,66136856511079,0), (105359400,82567282648204,0), (108292561,205004058760208,0), (109668481,2953356757058,0), (110827080,198948212888779,1), (111299281,75723219797933,0),
  (119257441,11736983784233,1), (121033080,211322592406279,1), (122394841,40518873921233,0), (122550840,205046141250304,1), (127837080,219572178751279,0), (129354840,213295727595304,0),
  (130193881,179769490751558,1), (130405561,20419564290833,0), (130899841,61142839783733,0), (132865441,44735329164233,0), (134379000,27763185425329,0), (135737280,207976926833029,0),
  (138698881,200393456614058,1), (139560840,225670107112804,1), (140626800,109447184822329,1), (141080400,125877610959454,0), (141329761,57496871808083,0), (146364840,233919693457804,0),
  (148564681,81393173587433,0), (152747280,228600892695529,1), (154937761,90495217188083,1), (154942200,57988753172704,1), (157636800,130071150684829,1), (158090400,146501576821954,0),
  (158271840,10149663849679,0), (160811881,15808962144683,1), (162172681,114391518967433,1), (163442761,111119183050583,1), (169316881,36432928007183,0), (170677681,135015484829933,0),
  (177708481,167945083657058,0), (180306000,83447893254079,1), (180452761,152367114775583,0), (181664280,25454828949904,0), (184089240,52039230068179,1), (186213481,188569049519558,0),
  (190663200,101299081483954,1), (192475080,59736443316904,0), (193342561,173036911673333,0), (196349281,43756072711058,0), (201099240,72663195930679,1), (204017400,202186284650704,0),
  (204854281,64380038573558,0), (206950561,206035257053333,0), (211002840,74083958023429,1), (213359281,85004004436058,1), (215455561,226659222915833,1), (217385280,68765157261154,1),
  (217915441,12768182077358,0), (221052841,41550072214358,0), (223748881,168426309527183,1), (228012840,94707923885929,1), (229557841,62174038076858,1), (233955000,95560381141579,1),
  (238062841,82798003939358,0), (239738400,7289807250079,1), (239987761,58528070101208,1), (240759000,103809967486579,0), (243394200,165233375657704,0), (245206080,123670737490654,0),
  (245861881,222048620769683,0), (246088800,237315773169829,1), (246567841,103421969801858,1), (247026240,128347903759429,1), (247222681,82424371880558,1), (248492761,79152035963708,1),
  (251748000,170068549876579,1), (255392881,192225711403433,0), (255727681,103048337743058,0), (256997761,99776001826208,0), (257038441,107638425044858,0), (262216080,144294703353154,1),
  (262758481,135977936570183,1), (262871881,25089746782808,0), (270116280,132699451434904,0), (275459400,50600135561329,1), (276366481,168976281950183,0), (277840681,156670648985558,0),
  (279110761,153398313068708,0), (280743840,158642218059679,1), (280907881,15890803279058,1), (280927080,166981065801904,1), (281809800,42419295769204,1), (282747240,171658232070679,0),
  (286010881,28265182796558,1), (287126280,153323417297404,0), (291133080,179355445319404,0), (292000561,174068109966458,0), (292015800,54793675286704,0), (292469400,71224101423829,0),
  (296125200,229167669831454,0), (298409281,53036857349183,1), (304479000,234002844050329,1), (305837280,176009779746154,1), (309010561,215316041691458,1), (311180400,93910463872579,1),
  (316464840,201952546370929,1), (317515561,235940007553958,0), (318468240,214968560381929,1), (319975441,22048966715483,0), (320522281,106659168591683,1), (322618561,10107581359583,0),
  (322847280,196633745608654,0), (323112841,50830856852483,1), (325078441,34423346232983,0), (328190400,114534429735079,1), (331846200,34271192430829,0), (333583441,55047312095483,1),
  (335478240,235592526244429,1), (336720841,83829202232483,0), (339417000,223428969489079,0), (340200000,39106366649704,1), (340442881,160258564316558,1), (342088441,75671277957983,1),
  (348947881,180882530179058,0), (349282681,91705156518683,1), (353730841,125077133957483,0), (354189240,20072082981304,1), (355655761,100807200119333,0), (357210000,59730332512204,0),
  (358568280,1737268208029,1), (362890681,124703501898683,0), (363457800,141414331909204,0), (364160761,121431165981833,1), (367567200,77581520742079,0), (369117000,74167108615954,1),
  (369921481,157633100725808,1), (371395681,145327467761183,1), (374117400,170219137563829,1), (374954281,445744399808,1), (375138000,28532492088454,0), (375578280,22361234070529,1),
  (379585080,48393262092529,1), (385555561,162724928742083,0), (386931481,198881032450808,0), (392931000,103040660823454,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1, [
  (50331648,336306354311656,1), (100663296,78660889983586,0), (150994944,1788023351950291,1), (201326592,139661722504396,1), (251658240,467225664305401,1), (301989888,1380591789529681,1),
  (335029079,982551059452463,0), (335437319,1238576971669538,1), (363748439,753935379960263,1), (364014119,2009500815609788,1), (370234919,295973343328163,0), (394632119,1916692969228538,0),
  (396673319,1052961278907038,0), (400852919,203165496946913,1), (424984439,568319687197763,0), (426883079,704127520308713,1), (429604679,1696346517953588,1), (430427639,408896431080638,0),
  (431373719,1376551303289663,0), (431470919,110357650565663,1), (457501079,611319673927463,0), (457909319,867345586144538,1), (460222679,1603538671572338,1), (461991719,1283743456908413,1),
  (486220439,382703994435263,1), (486486119,1638269430084788,0), (488119079,518511827546213,0), (491663639,223280738318138,0), (492609719,1190935610527163,1), (492706919,2068603209210038,0),
  (516838439,289896148054013,1), (518737079,425703981164963,1), (521458679,1417922978809838,0), (522281639,130472891936888,1), (523227719,1098127764145913,1), (547456439,197088301672763,1),
  (549763319,588922047000788,0), (552899639,37665045555638,1), (603231287,2014647973001528,1), (653562935,1646342402617868,1), (703894583,425220866500658,1), (754226231,1496490458690273,1),
  (804557879,1799754964094588,1), (854889527,364704154928978,0), (905221175,1913434806020693,1), (955552823,710153603414483,1), (1005884471,1985801872981973,1), (1006726439,948831857360888,1),
  (1012169639,789408601243763,0), (1013212919,490869820728788,1), (1037610119,2111589446629163,0), (1039243079,991831844090588,0), (1042787639,696600754862513,0), (1070269319,1155049909926413,0),
  (1072582679,1891242995354213,0), (1073088119,881075254847288,1), (1074351719,1571447780690288,1), (1098846119,1925973753866663,1), (1103200679,1798435148972963,0), (1104969719,1478639934309038,1),
  (1105066919,212446281585038,1), (1129198439,577600471835888,1), (1131097079,713408304946838,1), (1135587719,1385832087927788,1), (1185919367,1635351634730678,0), (1236251015,1488547457710268,0),
  (1286582663,2048099134161308,0), (1336914311,1002112390906673,1), (1387245959,357499425270488,0), (1437577607,1482707738275628,1), (1487909255,1109078531323718,0), (1538240903,1686470541285758,0),
  (1588572551,844862475408998,0), (1638904199,1056182687622563,0), (1689235847,2112610677516203,0), (1739567495,492464149515293,0), (1789899143,669789816300833,0), (1840230791,1231952589895073,0),
  (1890562439,1279513688840888,1), (1940894087,1849254678935528,1), (1991225735,181982991978743,0), (2041557383,1083411275877158,1), (2091889031,487576960848023,1), (2142220679,1570771108619213,1),
  (2192552327,634132807797353,1), (2242883975,645690536604068,1), (2293215623,1326752348301608,0), (2343547271,697089904938473,1), (2393878919,254149173440663,1), (2444210567,1154384995202303,1),
  (2494542215,1825079848655018,0), (2544873863,1867868511464183,0), (2595205511,259908850453298,1), (2645537159,1558863451382738,1), (2695868807,1734205467633503,1), (2710645679,1213745716771088,0),
  (2711468639,2070156881305013,0), (2712414719,893950502107163,1), (2738542079,128718872744963,1), (2738950319,384744784962038,1), (2741263679,1120937870389838,1), (2741769119,110770129882913,0),
  (2742086639,1977349034923763,1), (2743032719,801142655725913,1), (2743129919,1678810254408788,1), (2767527119,1155668628902288,0), (2769568319,291936938580788,0), (2771881679,1028130024008588,1),
  (2797879439,1951156598278388,0), (2798145119,1062860782521038,0), (2803005119,2069015688527288,0), (2853336767,685117139020178,0), (2903668415,1048756117096643,0), (2954000063,2118750948644558,1),
  (3004331711,1583207360486798,1), (3054663359,1449037549947488,0), (3104995007,940827766642628,1), (3155326655,1077641714787593,0), (3205658303,21615628439633,1), (3228430079,787654582051838,1),
  (3231657119,769705839189788,1), (3261769679,1687065733315463,0), (3289666079,602038889289338,0), (3290074319,858064801506413,0), (3293210639,306807800061263,0), (3294253919,8269019546288,1),
  (3318385439,373423209797138,1), (3320284079,509231042908088,0), (3320692319,765256955125163,1), (3323005679,1501450040552963,1), (3323511119,491282300046038,1), (3349003439,280615363415888,1),
  (3353623679,1408642194171713,1), (3354446639,121192107298763,0), (3355392719,1088846979507788,0), (3379621439,187807517034638,0), (3379887119,1443372952684163,0), (3381520079,323615350145588,0),
  (3381928319,579641262362663,1), (3384747119,305666607283538,0), (3386010719,996039133126538,1), (3386107919,1873706731809413,0), (3412138079,230807503764338,0), (3412546319,486833415981413,1),
  (3415365119,212858760902288,0), (3416628719,903231286745288,0), (3441123119,1257757259921663,0), (3442756079,137999657383088,1), (3445477679,1130218655027963,1), (3445983119,120050914521038,0),
  (3446300639,1986629819561888,1), (3447246719,810423440364038,0), (3497578367,1644632419368803,1), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1133570995561678, [
  (4095360,1634631228284728,0), (17690281,1197422192150531,1), (48308281,1104614345769281,0), (64832400,307080295026178,0), (86887080,396841687021453,0), (131453280,1734718352521828,0),
  (148123080,304033840640203,0), (187984800,1025619265675678,0), (192689280,1641910506140578,0), (203112360,261075101842228,0), (248540400,28656755882428,0), (253925280,1549102659759328,1),
  (264529800,1981540083402553,1), (314861448,1660035958744018,0), (315161280,1456294813378078,1), (316930201,1976884357957856,0), (367261849,1991985653233286,1), (369554281,1117725295496156,1),
  (371012400,1986902314526803,0), (408784201,1698460818814106,1), (432248400,1894094468145553,0), (448237800,1703116544258803,1), (461408281,839301756352406,1), (473558400,130008816692428,0),
  (493484400,1801286621764303,1), (522644281,653686063589906,0), (553165200,866903116959553,1), (553262281,560878217208656,1), (583880281,468070370827406,0), (596030400,2088254375336803,1),
  (614401200,774095270578303,1), (630050281,1485126515932406,1), (652367401,912481479794231,1), (682985401,819673633412981,0), (691286281,1299510823169906,1), (695721960,991369733033353,1),
  (713603401,726865787031731,0), (742594921,469747786717556,1), (756957960,898561886652103,1), (807289608,351844054775068,1), (813418200,1544400395542678,0), (833502960,1854482704378978,0),
  (841995000,929393733522928,0), (874654200,1451592549161428,0), (894738960,1761674857997728,0), (903231000,836585887141678,0), (928882080,192664424982703,0), (935890200,1358784702780178,0),
  (981233881,311740709589656,0), (1031565529,1954691630392211,1), (1041012000,1699698858487303,1), (1045107360,56897839803478,0), (1051354080,7048732220203,0), (1101685728,1033114537017418,1),
  (1106343360,2107951244829103,0), (1112590080,2058102137245828,0), (1150556281,2051254378858031,0), (1167579360,2015143398447853,0), (1181174281,1958446532476781,0), (1203491401,1385801496338606,0),
  (1218392280,1159309704958078,0), (1263100921,1035875649643181,0), (1264727401,1200185803576106,1), (1273028281,1680022993333031,0), (1290232800,1498939282220053,1), (1293718921,943067803261931,0),
  (1295345401,1107377957194856,0), (1296298080,1779678598102078,1), (1324336921,850259956880681,1), (1356173280,2022422676303703,0), (1377129481,1793248565918156,1), (1387199401,828954418051106,1),
  (1407747481,1700440719536906,1), (1458079129,234328786567586,0), (1473940800,1220515743076303,0), (1514570400,696136679618053,1), (1520632321,159975819462806,0), (1532357881,785060726134031,1),
  (1539881280,1743999137159953,0), (1551250321,67167973081556,1), (1575806400,603328833236803,0), (1624211881,506637186990281,1), (1639423681,2141587349335781,1), (1670041681,2048779502954531,1),
  (1720373329,387771092584586,1), (1747364281,1229094711153656,1), (1759514400,324905294093053,0), (1809846048,597371386274518,0), (1824152281,9481758470531,0), (1839121200,1061799594360178,0),
  (1844842921,1416387819806306,1), (1859205960,1371881903196478,0), (1885388281,1967727317114906,0), (1900357200,968991747978928,0), (1906078921,1230772127043806,1), (1907705401,1395082280976731,0),
  (1938323401,1302274434595481,1), (1944243000,1402713750067303,1), (1961593200,876183901597678,1), (1967314921,1045156434281306,1), (1981677960,1186266210433978,0), (1997932921,952348587900056,1),
  (1999559401,1116658741832981,0), (2005479000,1309905903686053,0), (2016229201,1113771386612231,0), (2020107481,1988145043318781,1), (2022829200,783376055216428,1), (2028550921,859540741518806,0),
  (2050725481,1895337196937531,1), (2081343481,1802529350556281,0), (2102374321,540487989625931,1), (2111961481,1709721504175031,0), (2127951000,1124290210923553,1), (2144717881,1072765049915906,0),
  (2163610321,354872296863431,1), (2165385960,907842671290228,0), (2175335881,979957203534656,0), (2189187000,1031482364542303,0), (2190547681,471046114473281,1), (2198168280,1818245414264953,1),
  (2205953881,887149357153406,1), (2208591360,437410009966603,0), (2221165681,378238268092031,1), (2255464321,76448757719681,1), (2267189881,701533664390906,1), (2282401681,192622575329531,0),
  (2313019681,99814728948281,0), (2320640280,1632629721502453,0), (2331063360,251794317204103,0), (2337310080,201945209620828,1), (2381876280,1539821875121203,0), (2398546080,109137363239578,1),
  (2448877728,1135203168036793,1), (2453535360,66178624441603,0), (2487820921,1611284297206931,0), (2504348280,1354206182358703,0), (2506117201,1772707095919106,1), (2514771360,2117232029467228,1),
  (2514952800,1786643606001928,0), (2521018080,2067382921883953,0), (2550683401,1589978758377356,0), (2565584280,1261398335977453,0), (2567353201,1587091403156606,1), (2576007360,2024424183085978,0),
  (2576188800,1693835759620678,1), (2581301401,1497170911996106,1), (2597971201,1494283556775356,0), (2610292921,1240052911681931,1), (2621435400,1792005837126178,1), (2626820280,1168590489596203,0),
  (2632467481,131988115693781,0), (2637424800,1601027913239428,1), (2659207201,1308667864012856,1), (2663085481,39180269312531,0), (2689825201,1215860017631606,0), (2693703481,2090233674338156,1),
  (2720443201,1123052171250356,1), (2724321481,1997425827956906,1), (2743907400,1606390144363678,1), (2759896800,1415412220476928,1), (2772289681,851558284636406,0), (2775970321,642576620645306,1),
  (2785217400,1986165744317428,0), (2787695881,1267661527316531,1), (2820452400,418449710683678,1), (2833525681,665942591873906,1), (2837206321,456960927882806,0), (2846453400,1893357897936178,0),
  (2861762400,798225310637428,0), (2867824321,364153081501556,0), (2879549881,989237988172781,0), (2894761681,480326899111406,0), (2898442321,271345235120306,1), (2948773969,415758796353611,1),
  (2984234400,612609617874928,0), (2986615681,201903359967656,0), (3036947329,1074549155805836,0), (3063841200,1349503918142053,0), (3107727000,1783225920230428,1), (3125077200,1256696071760803,0),
  (3149095201,1967603573319731,1), (3186313200,1163888225379553,0), (3206397960,1473970534215853,1), (3230199000,1597610227467928,0), (3240949201,1689180034175981,0), (3247549200,1071080378998303,1),
  (3271567201,1596372187794731,0), (3275445481,326884593094406,1), (3302185201,1503564341413481,1), (3306063481,234076746713156,1), (3328869960,1288354841453353,0), (3332803201,1410756495032231,1),
  (3336681481,141268900331906,0), (3352671000,1411994534705428,1), (3357712321,1023088790808431,1), (3363013080,1863205659845203,0), (3388330321,930280944427181,1), (3390105960,1195546995072103,0),
  (3416045281,458789586189281,0), (3424249080,1770397813463953,0), (3451341960,1102739148690853,1), (3477281281,273173893426781,0), (3484124280,2013141891665578,0), (3485485080,1677589967082703,0),
  (3494547360,632306487367228,0), (3507121681,768031222893281,1), (3536379000,1133570995561678,1)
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

private def list_0 : List ℕ := [836619, 836873, 837165, 845229, 845355, 846069, 846225, 846323, 846615, 846645, 854175, 854805, 855519, 863543, 863625, 865125, 996429, 997425, 1006719, 1015329, 1015455, 1016423, 1016745, 1024193, 1024779, 1024905, 1025619, 1025775, 1033643, 1035069]
private def rows_ok_0 : PLift (checkRows orbitTable list_0 [
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,80,1),(18,88,36),(8,53,13),(16,109,35),(20,142,60),(13,49,28),(5,133,37),(6,53,107),(9,151,74),(10,154,71),(19,26,139),(21,101,8),(12,57,30),(11,172,129),(17,134,190),(22,1,178),(24,33,196),(23,0,96),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,58,21),(18,111,64),(8,25,187),(16,183,99),(20,135,56),(14,21,7),(4,8,25),(3,2,20),(9,191,110),(10,173,89),(19,18,122),(21,159,58),(12,147,98),(11,135,98),(17,135,193),(22,160,142),(24,77,36),(23,0,97),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,36,56),(18,119,69),(8,165,123),(16,59,179),(20,136,57),(15,25,89),(5,78,141),(6,62,126),(9,102,28),(10,86,13),(19,49,170),(21,16,118),(12,6,160),(11,21,178),(17,78,144),(22,176,156),(24,71,27),(23,0,98),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,72,88),(18,139,121),(8,186,169),(16,121,56),(20,77,182),(13,12,0),(5,65,32),(6,50,18),(9,47,175),(10,191,122),(19,43,169),(21,39,157),(12,145,131),(11,139,126),(17,45,111),(22,77,66),(24,105,61),(23,0,99),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,34,69),(18,170,158),(8,58,45),(16,80,12),(20,104,13),(15,98,81),(5,151,127),(6,141,115),(9,156,83),(10,100,32),(19,187,86),(21,138,37),(12,8,194),(11,78,62),(17,112,175),(22,42,32),(24,83,43),(23,0,100),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,65,37),(18,143,129),(8,69,57),(16,102,39),(20,3,120),(13,20,4),(5,72,49),(6,23,2),(9,121,52),(10,45,175),(19,28,152),(21,104,14),(12,79,70),(11,164,151),(17,13,75),(22,99,95),(24,34,200),(23,0,101),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,93,92),(18,128,116),(8,184,173),(16,36,164),(20,96,196),(15,17,91),(5,28,11),(6,105,87),(9,51,184),(10,28,156),(19,96,12),(21,41,158),(12,90,81),(11,12,1),(17,146,3),(22,175,172),(24,199,149),(23,0,102),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,41,59),(18,2,163),(8,40,31),(16,178,106),(20,0,116),(14,40,29),(4,37,31),(3,35,32),(9,159,88),(10,67,0),(19,21,132),(21,162,64),(12,168,158),(11,127,117),(17,15,76),(22,61,59),(24,80,39),(23,0,103),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,18,88),(18,11,169),(8,179,168),(16,57,185),(20,1,118),(15,68,39),(5,14,148),(6,34,12),(9,75,8),(10,183,109),(19,55,177),(21,18,125),(12,28,19),(11,14,5),(17,166,26),(22,79,76),(24,73,31),(23,0,104),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,86,67),(18,131,123),(8,26,18),(16,27,157),(20,67,166),(15,74,45),(5,34,16),(6,22,5),(9,86,26),(10,54,185),(19,3,102),(21,69,190),(12,169,163),(11,112,104),(17,24,86),(22,190,185),(24,49,8),(23,0,105),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,24,1),(18,54,84),(8,112,129),(16,88,32),(20,16,125),(15,64,41),(5,91,126),(6,92,137),(9,168,103),(10,57,192),(19,148,51),(21,99,13),(12,115,136),(11,6,25),(17,66,141),(22,111,118),(24,2,163),(23,0,106),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,15,9),(18,60,91),(8,75,92),(16,73,18),(20,160,86),(15,42,33),(5,97,140),(6,110,6),(9,125,66),(10,193,132),(19,191,93),(21,140,44),(12,34,46),(11,65,86),(17,194,60),(22,133,143),(24,84,46),(23,0,107),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,50,69),(18,38,59),(8,82,100),(16,95,43),(20,72,181),(13,42,34),(5,5,60),(6,143,47),(9,90,37),(10,137,77),(19,33,161),(21,105,19),(12,103,132),(11,152,176),(17,90,169),(22,194,6),(24,37,204),(23,0,108),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,27,40),(18,108,3),(8,109,156),(16,5,154),(20,66,172),(14,26,24),(4,23,15),(3,23,9),(9,142,94),(10,145,90),(19,54,181),(21,53,179),(12,123,173),(11,70,114),(17,44,119),(22,3,27),(24,38,1),(23,0,109),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,8,37),(18,114,8),(8,127,175),(16,83,37),(20,80,188),(15,6,97),(5,24,139),(6,66,25),(9,135,85),(10,147,91),(19,153,60),(21,100,17),(12,142,190),(11,195,46),(17,153,23),(22,10,43),(24,3,168),(23,0,110),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,60,67),(18,82,148),(8,15,72),(16,25,176),(20,17,129),(15,4,96),(5,66,30),(6,51,16),(9,192,137),(10,15,160),(19,108,23),(21,46,172),(12,144,5),(11,191,47),(17,107,183),(22,173,0),(24,202,159),(23,0,111),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,6,69),(18,70,12),(8,36,119),(16,41,137),(20,64,27),(13,24,30),(5,0,50),(6,17,67),(9,160,57),(10,73,167),(19,134,95),(21,71,33),(12,95,189),(11,9,89),(17,165,109),(22,45,85),(24,137,120),(23,0,120),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,23,73),(18,61,5),(8,34,122),(16,149,49),(20,81,44),(15,35,48),(5,130,25),(6,75,139),(9,165,63),(10,107,10),(19,192,155),(21,72,35),(12,53,148),(11,64,154),(17,53,2),(22,141,186),(24,18,4),(23,0,121),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,75,56),(18,137,118),(8,131,54),(16,21,122),(20,59,26),(13,2,11),(5,109,80),(6,112,81),(9,12,111),(10,22,128),(19,125,90),(21,131,102),(12,66,191),(11,22,133),(17,9,168),(22,158,24),(24,60,47),(23,0,122),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,68,47),(18,24,44),(8,68,14),(16,33,146),(20,177,149),(13,19,35),(5,33,74),(6,106,148),(9,98,20),(10,61,178),(19,149,114),(21,76,45),(12,149,91),(11,187,131),(17,128,80),(22,38,105),(24,143,128),(23,0,123),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,30,26),(18,51,76),(8,140,83),(16,189,100),(20,9,180),(15,10,38),(5,131,12),(6,56,88),(9,16,126),(10,166,83),(19,69,36),(21,169,141),(12,12,159),(11,115,69),(17,191,151),(22,195,75),(24,119,98),(23,0,124),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,38,12),(18,56,87),(8,120,76),(16,84,3),(20,112,91),(14,2,18),(4,27,0),(3,12,28),(9,18,127),(10,134,51),(19,115,87),(21,195,167),(12,174,125),(11,175,123),(17,89,50),(22,23,98),(24,111,92),(23,0,125),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,83,21),(18,17,45),(8,103,60),(16,128,52),(20,162,133),(15,84,13),(5,8,58),(6,78,132),(9,141,62),(10,119,40),(19,85,57),(21,106,75),(12,177,128),(11,160,107),(17,106,63),(22,152,30),(24,78,65),(23,0,126),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,41,59),(18,102,163),(8,171,149),(16,114,45),(20,105,90),(14,12,28),(4,36,20),(3,3,33),(9,34,154),(10,121,47),(19,151,120),(21,87,55),(12,100,75),(11,120,100),(17,42,1),(22,69,154),(24,62,52),(23,0,127),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,57,79),(18,85,140),(8,81,62),(16,28,151),(20,42,21),(13,41,9),(5,128,87),(6,74,40),(9,69,0),(10,155,78),(19,154,124),(21,78,51),(12,172,150),(11,179,156),(17,7,172),(22,130,22),(24,147,131),(23,0,128),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,13,62),(18,109,1),(8,152,134),(16,181,107),(20,75,53),(15,53,94),(5,70,20),(6,27,134),(9,183,104),(10,63,187),(19,74,48),(21,171,146),(12,37,17),(11,105,91),(17,72,34),(22,96,183),(24,123,104),(23,0,129),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,46,26),(18,89,150),(8,163,145),(16,9,134),(20,171,148),(13,51,17),(5,137,98),(6,57,15),(9,144,77),(10,11,133),(19,137,109),(21,136,108),(12,110,93),(11,4,184),(17,176,143),(22,155,53),(24,63,53),(23,0,130),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,71,82),(18,71,135),(8,80,64),(16,135,63),(20,68,36),(15,75,9),(5,100,61),(6,142,100),(9,78,7),(10,186,112),(19,5,182),(21,79,52),(12,124,101),(11,45,33),(17,103,67),(22,44,127),(24,23,11),(23,0,131),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,22,92),(18,164,98),(8,188,1),(16,108,50),(20,161,139),(14,30,10),(4,17,22),(3,38,1),(9,2,130),(10,17,149),(19,158,129),(21,91,61),(12,130,139),(11,110,121),(17,125,88),(22,164,72),(24,66,55),(23,0,132),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,28,62),(18,146,80),(8,178,191),(16,2,141),(20,37,20),(13,21,46),(5,79,110),(6,28,59),(9,115,56),(10,95,37),(19,143,118),(21,139,112),(12,138,152),(11,192,10),(17,54,25),(22,57,159),(24,67,56),(23,0,133),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_1 : List ℕ := [1035323, 1035615, 1043093, 1043175, 1043679, 1043805, 1044675, 1045065, 1045095, 1053129, 1053255, 1054125, 1054515, 1062075, 1062579, 1063419, 1063575, 1063673, 1063965, 1194879, 1195005, 1203743, 1203825, 1205745, 1213275, 1213905, 1215195, 1222643, 1223229, 1224069]
private def rows_ok_1 : PLift (checkRows orbitTable list_1 [
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,3,82),(18,4,105),(8,150,167),(16,72,14),(20,34,14),(14,41,20),(4,39,3),(3,37,5),(9,152,91),(10,116,59),(19,126,105),(21,0,180),(12,27,36),(11,155,171),(17,55,28),(22,17,120),(24,115,101),(23,0,134),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,78,16),(18,15,115),(8,91,106),(16,148,86),(20,35,15),(15,69,18),(5,17,56),(6,35,68),(9,67,9),(10,36,168),(19,172,147),(21,43,24),(12,68,78),(11,39,53),(17,5,178),(22,36,136),(24,106,90),(23,0,135),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,7,31),(18,53,28),(8,9,46),(16,101,54),(20,31,8),(14,9,32),(4,2,26),(3,31,15),(9,170,114),(10,104,55),(19,164,141),(21,94,67),(12,151,192),(11,102,144),(17,4,181),(22,63,181),(24,69,58),(23,0,136),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,84,26),(18,58,34),(8,21,66),(16,186,132),(20,50,30),(15,65,22),(5,95,31),(6,94,44),(9,161,107),(10,105,56),(19,41,24),(21,133,111),(12,170,13),(11,37,67),(17,116,82),(22,73,191),(24,32,24),(23,0,137),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,20,56),(18,35,166),(8,113,154),(16,16,162),(20,159,144),(13,36,15),(5,2,106),(6,19,118),(9,13,155),(10,138,85),(19,166,145),(21,80,59),(12,24,54),(11,161,8),(17,174,149),(22,126,52),(24,153,136),(23,0,138),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,76,37),(18,62,39),(8,185,27),(16,172,120),(20,190,173),(15,43,1),(5,101,43),(6,113,64),(9,120,68),(10,46,194),(19,84,67),(21,176,154),(12,69,117),(11,93,132),(17,35,10),(22,91,12),(24,126,113),(23,0,139),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,41,59),(18,25,163),(8,111,157),(16,123,71),(20,183,163),(15,59,21),(5,132,85),(6,77,38),(9,19,162),(10,171,120),(19,10,2),(21,81,60),(12,171,23),(11,32,68),(17,68,43),(22,35,153),(24,26,19),(23,0,140),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,63,56),(18,72,48),(8,105,153),(16,144,91),(20,98,88),(15,11,72),(5,113,68),(6,1,102),(9,42,187),(10,126,72),(19,175,157),(21,47,28),(12,87,141),(11,35,76),(17,84,62),(22,129,56),(24,109,94),(23,0,141),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,35,31),(18,30,167),(8,151,3),(16,113,64),(20,147,130),(15,19,79),(5,134,92),(6,146,96),(9,53,4),(10,4,148),(19,100,82),(21,109,97),(12,42,83),(11,130,183),(17,159,129),(22,49,167),(24,82,75),(23,0,142),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,5,88),(18,94,99),(8,128,6),(16,11,169),(20,29,12),(13,6,40),(5,99,115),(6,140,8),(9,180,132),(10,34,188),(19,173,156),(21,84,65),(12,39,105),(11,149,34),(17,52,33),(22,25,157),(24,155,142),(23,0,143),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,61,69),(18,124,132),(8,4,77),(16,168,124),(20,63,45),(15,92,54),(5,38,55),(6,79,98),(9,87,50),(10,139,93),(19,88,76),(21,178,160),(12,94,176),(11,85,159),(17,120,95),(22,187,122),(24,127,118),(23,0,144),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,22,92),(18,86,98),(8,126,8),(16,119,77),(20,51,32),(15,5,77),(5,71,94),(6,54,73),(9,186,140),(10,65,25),(19,15,6),(21,85,66),(12,193,63),(11,20,90),(17,155,133),(22,128,71),(24,28,21),(23,0,145),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,48,88),(18,130,147),(8,121,5),(16,140,94),(20,152,138),(15,56,26),(5,51,81),(6,127,149),(9,10,164),(10,21,180),(19,180,168),(21,49,32),(12,111,2),(11,23,95),(17,171,157),(22,29,166),(24,110,99),(23,0,146),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,55,1),(18,7,52),(8,55,158),(16,177,143),(20,164,151),(15,52,29),(5,122,54),(6,43,122),(9,99,70),(10,88,60),(19,52,40),(21,137,123),(12,20,113),(11,18,108),(17,73,57),(22,67,18),(24,35,30),(23,0,147),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,84,26),(18,151,34),(8,143,49),(16,6,173),(20,93,83),(13,31,18),(5,35,123),(6,108,49),(9,147,116),(10,124,87),(19,178,165),(21,88,73),(12,56,166),(11,141,51),(17,142,122),(22,117,78),(24,157,150),(23,0,148),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,74,69),(18,156,41),(8,24,132),(16,188,156),(20,25,11),(13,38,25),(5,45,142),(6,80,31),(9,31,195),(10,176,144),(19,163,150),(21,144,132),(12,9,106),(11,165,73),(17,105,85),(22,148,101),(24,72,68),(23,0,149),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,7,31),(18,141,28),(8,141,52),(16,112,82),(20,106,99),(15,51,28),(5,3,103),(6,24,116),(9,153,122),(10,158,127),(19,20,11),(21,89,74),(12,22,122),(11,13,109),(17,31,19),(22,28,180),(24,29,25),(23,0,150),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,54,92),(18,19,68),(8,2,107),(16,58,31),(20,22,5),(14,15,1),(4,29,12),(3,13,40),(9,64,36),(10,2,164),(19,146,130),(21,3,193),(12,76,195),(11,128,44),(17,108,87),(22,109,65),(24,124,116),(23,0,151),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,30,26),(18,26,76),(8,140,48),(16,133,100),(20,23,6),(15,0,83),(5,145,90),(6,89,42),(9,177,143),(10,108,79),(19,188,176),(21,50,38),(12,140,50),(11,16,113),(17,51,37),(22,125,84),(24,112,107),(23,0,152),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,53,37),(18,133,55),(8,161,99),(16,129,47),(20,145,184),(13,50,48),(5,102,120),(6,144,11),(9,123,43),(10,23,135),(19,32,79),(21,110,151),(12,179,112),(11,29,162),(17,83,148),(22,93,64),(24,181,203),(23,0,7),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,10,16),(18,165,97),(8,35,172),(16,87,4),(20,175,18),(15,67,60),(5,40,63),(6,83,101),(9,40,149),(10,129,42),(19,179,9),(21,2,31),(12,38,182),(11,153,96),(17,160,8),(22,58,26),(24,161,179),(23,0,8),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,19,51),(18,49,14),(8,73,39),(16,20,142),(20,76,115),(14,35,37),(4,9,35),(3,16,36),(9,54,178),(10,80,8),(19,38,83),(21,116,161),(12,134,97),(11,158,125),(17,0,64),(22,123,108),(24,91,122),(23,0,9),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,2,47),(18,50,18),(8,86,59),(16,92,23),(20,95,127),(15,32,34),(5,129,62),(6,45,129),(9,49,172),(10,81,9),(19,136,185),(21,163,4),(12,154,121),(11,83,54),(17,113,173),(22,134,114),(24,57,76),(23,0,10),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,49,51),(18,21,159),(8,17,192),(16,30,153),(20,193,38),(15,85,88),(5,15,117),(6,82,37),(9,136,65),(10,172,99),(19,1,27),(21,143,188),(12,31,7),(11,188,163),(17,154,14),(22,106,97),(24,114,139),(23,0,11),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,81,79),(18,107,110),(8,101,104),(16,89,29),(20,146,191),(15,78,87),(5,69,73),(6,10,14),(9,21,150),(10,174,106),(19,142,194),(21,165,11),(12,178,180),(11,72,77),(17,195,56),(22,34,37),(24,59,81),(23,0,12),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,72,88),(18,113,121),(8,67,71),(16,78,15),(20,101,140),(15,55,71),(5,76,86),(6,30,39),(9,176,108),(10,111,48),(19,189,22),(21,6,40),(12,73,77),(11,134,138),(17,118,187),(22,54,55),(24,166,184),(23,0,13),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,32,82),(18,79,92),(8,33,41),(16,24,159),(20,65,102),(15,30,37),(5,111,125),(6,60,72),(9,105,46),(10,66,7),(19,4,31),(21,145,192),(12,48,51),(11,180,186),(17,30,99),(22,5,8),(24,117,145),(23,0,14),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,83,21),(18,168,45),(8,96,135),(16,8,150),(20,192,49),(14,31,39),(4,18,1),(3,41,19),(9,193,133),(10,68,14),(19,50,101),(21,122,175),(12,183,16),(11,137,174),(17,170,41),(22,115,135),(24,95,129),(23,0,15),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,2,47),(18,142,18),(8,11,44),(16,115,61),(20,128,179),(13,13,26),(5,75,149),(6,55,135),(9,38,179),(10,97,43),(19,53,107),(21,114,168),(12,44,71),(11,2,38),(17,139,6),(22,184,2),(24,185,6),(23,0,16),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,87,88),(18,149,31),(8,90,125),(16,93,46),(20,71,117),(13,22,29),(5,84,13),(6,32,109),(9,109,58),(10,150,94),(19,37,89),(21,174,20),(12,187,32),(11,24,59),(17,100,177),(22,11,33),(24,96,130),(23,0,17),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_2 : List ℕ := [1224323, 1224615, 1224645, 1232679, 1232805, 1233519, 1234065, 1241543, 1241625, 1242129, 1243223, 1243515, 1243545, 1250993, 1251579, 1252419, 1252673, 1252965, 1260443, 1261155, 1262123, 1402193, 1403873, 1404195, 1411725, 1412229, 1413323, 1421805, 1422519, 1422675]
private def rows_ok_2 : PLift (checkRows orbitTable list_2 [
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,64,12),(18,9,57),(8,65,97),(16,170,116),(20,69,113),(14,42,8),(4,42,19),(3,39,21),(9,146,93),(10,170,114),(19,25,77),(21,25,77),(12,61,99),(11,185,30),(17,104,179),(22,174,193),(24,162,183),(23,0,18),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,44,47),(18,16,63),(8,7,42),(16,48,192),(20,70,114),(15,70,90),(5,22,116),(6,36,128),(9,61,11),(10,84,35),(19,62,113),(21,83,135),(12,119,161),(11,60,99),(17,48,126),(22,188,7),(24,151,178),(23,0,19),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,14,21),(18,138,20),(8,50,85),(16,19,163),(20,122,165),(15,76,93),(5,47,138),(6,29,114),(9,79,29),(10,159,103),(19,7,45),(21,147,196),(12,65,102),(11,169,15),(17,117,189),(22,103,119),(24,121,152),(23,0,20),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,81,79),(18,37,110),(8,23,89),(16,110,65),(20,189,52),(13,37,1),(5,9,7),(6,26,21),(9,6,157),(10,190,146),(19,59,112),(21,115,173),(12,58,133),(11,190,56),(17,20,91),(22,88,112),(24,187,9),(23,0,21),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,42,62),(18,65,152),(8,94,162),(16,67,26),(20,28,79),(15,46,82),(5,108,105),(6,121,117),(9,112,71),(10,98,58),(19,0,34),(21,9,54),(12,127,0),(11,116,189),(17,79,163),(22,51,83),(24,172,194),(23,0,22),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,70,26),(18,42,126),(8,102,170),(16,90,51),(20,126,178),(13,44,5),(5,18,21),(6,151,3),(9,82,41),(10,44,5),(19,44,98),(21,177,22),(12,14,72),(11,17,81),(17,186,61),(22,107,144),(24,97,132),(23,0,23),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,25,79),(18,74,162),(8,19,87),(16,42,1),(20,124,174),(15,14,40),(5,118,124),(6,4,13),(9,35,189),(10,181,136),(19,70,123),(21,86,142),(12,146,21),(11,55,119),(17,138,12),(22,90,116),(24,154,180),(23,0,24),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,54,92),(18,117,68),(8,133,28),(16,193,161),(20,121,168),(14,27,0),(4,28,4),(3,26,43),(9,129,97),(10,52,19),(19,61,119),(21,126,186),(12,29,116),(11,122,27),(17,137,18),(22,113,163),(24,100,134),(23,0,25),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,33,88),(18,120,73),(8,148,47),(16,75,44),(20,131,187),(15,7,44),(5,36,104),(6,70,138),(9,124,89),(10,53,20),(19,162,13),(21,170,21),(12,43,137),(11,50,136),(17,40,123),(22,121,171),(24,64,87),(23,0,26),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,66,16),(18,96,46),(8,38,138),(16,103,69),(20,62,111),(13,7,27),(5,107,19),(6,145,65),(9,174,134),(10,82,49),(19,64,121),(21,117,181),(12,82,185),(11,181,79),(17,98,185),(22,179,31),(24,189,12),(23,0,27),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,32,82),(18,127,92),(8,93,193),(16,160,126),(20,185,46),(14,36,11),(4,5,24),(3,24,0),(9,84,55),(10,157,125),(19,29,92),(21,26,92),(12,107,18),(11,166,66),(17,69,158),(22,168,20),(24,167,191),(23,0,28),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,10,16),(18,134,97),(8,35,137),(16,38,4),(20,186,48),(15,57,95),(5,57,136),(6,130,52),(9,3,167),(10,69,39),(19,75,133),(21,90,148),(12,167,62),(11,49,142),(17,17,97),(22,182,40),(24,156,182),(23,0,29),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,77,92),(18,90,47),(8,79,181),(16,7,175),(20,43,100),(15,61,99),(5,83,1),(6,120,48),(9,22,185),(10,142,110),(19,14,63),(21,149,7),(12,109,25),(11,150,57),(17,77,167),(22,100,151),(24,125,160),(23,0,30),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,35,31),(18,6,167),(8,147,78),(16,191,167),(20,176,39),(14,4,25),(4,10,6),(3,17,10),(9,101,80),(10,143,118),(19,68,128),(21,129,191),(12,47,175),(11,111,48),(17,16,102),(22,15,80),(24,102,138),(23,0,31),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,52,56),(18,153,144),(8,56,183),(16,96,74),(20,119,170),(13,32,3),(5,41,26),(6,111,99),(9,139,117),(10,177,153),(19,71,131),(21,120,185),(12,104,40),(11,170,97),(17,184,70),(22,81,140),(24,192,15),(23,0,32),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,39,1),(18,157,154),(8,139,70),(16,81,60),(20,58,110),(13,39,8),(5,52,44),(6,86,76),(9,25,1),(10,30,12),(19,58,117),(21,182,27),(12,52,186),(11,194,118),(17,152,36),(22,104,169),(24,103,140),(23,0,33),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,14,21),(18,22,20),(8,110,43),(16,155,131),(20,54,107),(14,16,34),(4,32,30),(3,14,11),(9,59,39),(10,50,29),(19,39,103),(21,29,98),(12,135,59),(11,157,88),(17,156,39),(22,70,132),(24,170,198),(23,0,34),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,90,56),(18,29,27),(8,51,182),(16,34,10),(20,55,108),(15,2,50),(5,147,146),(6,91,90),(9,171,145),(10,161,140),(19,80,144),(21,93,150),(12,188,120),(11,40,167),(17,94,188),(22,87,150),(24,158,186),(23,0,35),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,17,67),(18,66,100),(8,164,118),(16,187,171),(20,41,103),(14,23,3),(4,40,7),(3,7,22),(9,73,60),(10,38,24),(19,73,138),(21,130,194),(12,64,33),(11,103,63),(17,93,192),(22,110,192),(24,108,144),(23,0,36),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,89,69),(18,75,103),(8,142,98),(16,55,40),(20,4,73),(15,86,36),(5,77,135),(6,33,84),(9,27,14),(10,179,162),(19,8,66),(21,15,68),(12,3,156),(11,94,58),(17,132,22),(22,137,21),(24,176,0),(23,0,37),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,0,59),(18,81,112),(8,124,88),(16,147,139),(20,109,167),(14,33,17),(4,14,33),(3,4,27),(9,32,17),(10,141,130),(19,46,110),(21,30,103),(12,157,118),(11,147,106),(17,32,130),(22,165,50),(24,173,201),(23,0,38),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,64,12),(18,106,57),(8,0,20),(16,105,53),(20,156,84),(14,14,6),(4,41,11),(3,8,25),(9,23,158),(10,27,165),(19,160,65),(21,155,63),(12,11,35),(11,177,7),(17,136,101),(22,177,94),(24,135,205),(23,0,48),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,45,4),(18,122,77),(8,159,189),(16,70,17),(20,33,143),(14,22,19),(4,16,34),(3,6,29),(9,173,113),(10,131,74),(19,127,35),(21,56,184),(12,88,126),(11,28,52),(17,65,38),(22,39,147),(24,195,42),(23,0,49),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,91,12),(18,83,40),(8,144,176),(16,118,62),(20,92,195),(15,31,16),(5,114,29),(6,63,133),(9,100,48),(10,115,64),(19,97,16),(21,183,96),(12,92,129),(11,11,42),(17,74,47),(22,161,82),(24,164,13),(23,0,50),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,29,47),(18,0,160),(8,30,84),(16,182,136),(20,40,154),(15,23,12),(5,10,144),(6,136,104),(9,182,128),(10,117,70),(19,42,174),(21,1,113),(12,49,96),(11,87,143),(17,121,92),(22,89,14),(24,89,169),(23,0,51),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,61,69),(18,145,132),(8,117,177),(16,13,166),(20,155,89),(13,14,10),(5,82,59),(6,58,41),(9,33,181),(10,151,101),(19,171,78),(21,152,62),(12,86,153),(11,31,84),(17,182,161),(22,139,74),(24,16,70),(23,0,52),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,27,40),(18,13,3),(8,174,37),(16,66,22),(20,97,10),(14,43,38),(4,43,38),(3,42,34),(9,138,95),(10,26,182),(19,135,47),(21,57,189),(12,114,184),(11,19,75),(17,150,127),(22,131,62),(24,197,45),(23,0,53),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,5,88),(18,67,99),(8,10,95),(16,165,127),(20,61,169),(15,47,49),(5,112,6),(6,124,20),(9,106,72),(10,152,113),(19,91,17),(21,34,164),(12,181,60),(11,145,43),(17,131,110),(22,4,149),(24,206,51),(23,0,54),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,36,56),(18,43,69),(8,16,108),(16,190,152),(20,153,87),(13,45,47),(5,23,88),(6,0,61),(9,76,44),(10,92,62),(19,159,72),(21,10,128),(12,55,155),(11,41,124),(17,29,11),(22,68,13),(24,141,5),(23,0,55),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,64,12),(18,32,57),(8,136,29),(16,117,79),(20,47,157),(15,62,66),(5,143,46),(6,85,147),(9,5,166),(10,75,41),(19,19,140),(21,153,70),(12,67,164),(11,80,168),(17,162,145),(22,145,92),(24,86,165),(23,0,56),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_3 : List ℕ := [1423065, 1430625, 1431969, 1432515, 1432545, 1439993, 1440579, 1441965]
private def rows_ok_3 : PLift (checkRows orbitTable list_3 [
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,85,9),(18,78,104),(8,130,22),(16,138,97),(20,150,82),(15,15,20),(5,121,27),(6,7,69),(9,30,190),(10,33,195),(19,184,94),(21,119,36),(12,1,80),(11,82,173),(17,180,164),(22,48,189),(24,188,41),(23,0,57),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,94,16),(18,125,23),(8,63,180),(16,174,145),(20,158,94),(15,8,24),(5,42,4),(6,71,46),(9,119,92),(10,102,76),(19,56,193),(21,5,127),(12,85,15),(11,74,193),(17,81,71),(22,86,47),(24,93,175),(23,0,58),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,18,88),(18,101,169),(8,32,155),(16,184,158),(20,24,137),(13,16,23),(5,119,96),(6,125,95),(9,45,24),(10,189,163),(19,167,81),(21,12,134),(12,74,10),(11,36,148),(17,115,96),(22,162,124),(24,146,7),(23,0,59),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,68,47),(18,136,44),(8,146,74),(16,130,104),(20,19,134),(15,58,73),(5,64,39),(6,131,103),(9,194,169),(10,123,96),(19,190,106),(21,121,42),(12,26,143),(11,71,0),(17,59,46),(22,138,102),(24,190,44),(23,0,60),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,43,21),(18,93,161),(8,190,114),(16,98,76),(20,74,194),(15,63,80),(5,89,67),(6,123,97),(9,15,188),(10,1,169),(19,116,30),(21,187,107),(12,165,84),(11,182,101),(17,124,114),(22,60,19),(24,171,22),(23,0,61),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,0,59),(18,10,112),(8,61,12),(16,85,68),(20,7,132),(14,5,13),(4,13,21),(3,18,30),(9,96,81),(10,3,184),(19,183,99),(21,166,95),(12,89,45),(11,140,92),(17,58,49),(22,170,146),(24,148,10),(23,0,62),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,11,79),(18,155,95),(8,166,116),(16,0,180),(20,141,78),(13,33,43),(5,48,93),(6,119,9),(9,131,118),(10,31,16),(19,186,104),(21,156,82),(12,162,108),(11,3,146),(17,27,21),(22,41,9),(24,20,79),(23,0,63),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,57,79),(18,33,140),(8,160,115),(16,125,111),(20,85,2),(15,3,27),(5,150,53),(6,93,150),(9,163,148),(10,18,6),(19,195,111),(21,124,48),(12,41,4),(11,61,26),(17,147,140),(22,46,16),(24,193,48),(23,0,64),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rows_ok_0.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_1.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_2.down) (checkRows_sound orbitTable_ok rows_ok_3.down)))

end A249609CertH1

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  A249609CertH1.all_rows
