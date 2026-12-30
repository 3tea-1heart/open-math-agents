import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Tactic

/-!
# Shared-orbit binary long-division parity certificate for `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2`

Verifies all 87 column-22 residue rows in `H2` via folded `2^22`-bit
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
private def orb3 : Orbit := (359286283125, 66489323518, [
  (283500,102262416643,1), (1146600,179235052768,1), (10280639,272773406984,1), (10773000,348008012893,0), (11056500,24494822893,0), (11636100,65694365893,0),
  (11937539,14031981734,0), (16517639,306991148234,1), (16801139,145234553234,0), (17040539,335989819859,0), (21337139,72133015109,1), (21620639,269662703234,1),
  (22994039,172677872984,0), (23814000,197138881018,1), (23826600,166792237768,1), (26365500,159810436018,0), (27574139,106350756359,1), (34617539,7810574234,1),
  (36004500,298236752893,1), (36867600,15923105893,1), (38001600,159015478393,1), (38272500,225135214768,1), (40571039,203784910484,1), (40615139,210559331984,1),
  (46852139,244777073234,1), (47091539,76246056734,0), (51955139,207448628234,1), (52176600,151238719018,0), (52447500,217358455393,1), (53594100,330104184643,0),
  (53612039,307993486109,0), (59849039,342211227359,0), (63220500,139590861643,1), (64083600,216563497768,1), (64354500,282683234143,1), (64429139,275884110734,0),
  (64712639,114127515734,1), (65488500,66489323518,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 323552409181, [
  (2753100,72760560181,1), (5021100,335615027056,1), (5379239,155961042353,0), (6513239,311496229853,1), (7289100,239183210806,1), (7856100,35432115181,0),
  (11049239,215064413603,0), (12466739,50197114853,0), (13809600,231406451431,1), (15592500,289334667931,0), (17002739,313051581728,0), (17027939,268603081478,1),
  (18345600,38542818931,1), (18427500,348438039181,0), (20121239,22200781103,0), (21538739,216619765478,1), (24381000,185126092306,0), (28835100,41653522681,0),
  (29193239,188623431728,0), (29402100,197188710181,1), (36589439,77294800853,1), (39406500,354659446681,1), (39682739,190178783603,1), (41125439,340149267728,1),
  (44509500,317331001681,1), (46695600,270290248306,0), (46770239,84414856103,1), (48212939,234385340228,0), (50463000,154019054806,1), (52731000,57587238556,1),
  (52748939,137953523978,0), (54917100,10546485181,0), (55842239,250837506728,0), (60020100,332504323306,1), (60403439,109957190228,0), (61820939,304376174603,1),
  (64939439,13525373978,0), (65488500,323552409181,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 124550650456, [
  (692100,300715235206,1), (1208700,274758140581,0), (1549800,46679366581,0), (1775700,71007044956,1), (2372580,90339821881,1), (3307619,87926165828,0),
  (3527100,532323331,0), (3572219,339789479453,0), (3608759,263362944653,0), (5026259,98495645903,0), (5501819,186989736203,1), (7843619,350780632703,0),
  (8614019,206656296578,0), (9128819,239624818703,1), (9261119,185913333953,1), (9359280,234399968881,0), (9412200,335145294331,0), (9480600,196506659581,1),
  (9771300,146221886581,1), (10037819,90557919953,1), (10425359,216253064528,1), (11748600,100074843331,1), (12039300,49790070331,0), (12247200,34962382456,1),
  (12265200,74117748706,0), (12606300,205325257831,1), (12862080,93450525631,0), (13150019,110224480328,1), (13797119,89481517703,1), (14016600,3643027081,0),
  (14573819,353412386828,0), (14798819,298728189953,1), (16649759,255586185278,0), (17180219,50494030703,1), (17293500,197652188581,0), (17686019,13792664078,0),
  (17860500,353187376081,0), (17965080,56122080631,0), (19334819,202296373703,1), (20827800,304867777831,1), (23133719,148481198828,0), (23639519,111779832203,1),
  (23870819,105864557453,1), (24003119,52153072703,0), (24267719,304016386328,1), (25004700,300927553081,0), (25363800,112004145331,0), (25420619,246572057078,0),
  (25619580,129413131,1), (26186580,155664600631,0), (26197319,151216643078,0), (26758019,180215314703,0), (27219780,103750411381,1), (27290700,243651103081,1),
  (27341100,65857102081,1), (27857700,39900007456,1), (28406819,9432741203,1), (28803719,207584570078,0), (29042100,173176381456,0), (29309519,170883203453,1),
  (30618000,259866263581,1), (30722580,322087251256,1), (30733319,54784826828,1), (32711519,278202482828,1), (32886000,163434447331,0), (33105359,93380266403,1),
  (34793759,229145203403,1), (35269319,317639293703,1), (36061200,100287161206,0), (36079200,139442527456,0), (36686819,152771994953,0), (37611119,122143907078,1),
  (37709280,106861115131,1), (37830600,68967805831,0), (38276280,262396302631,1), (38329200,3855344956,0), (38347200,43010711206,1), (38688300,174218220331,1),
  (38944080,62343488131,0), (39028619,316562891453,1), (39293219,209139921953,1), (39329759,132713387153,1), (40098600,331822272706,0), (40615200,305865178081,1),
  (41212080,325197955006,1), (41674500,59225871706,0), (41779080,121446859381,0), (44341319,124775661203,0), (44728859,250470805778,1), (45983819,264510448703,1),
  (46146359,85603507028,0), (46947719,181143588203,1), (47834759,221368444028,0), (48818700,6966048706,1), (48836700,46121414956,0), (48877319,28343844953,0),
  (49264859,154038989528,1), (49403700,201656602456,0), (50294819,222762829328,0), (50519819,168078632453,1), (50652119,114367147703,0), (51445800,80897107831,1),
  (52856100,238501160206,1), (52901219,279130756328,1), (53301780,72643373881,0), (53407019,242429389703,1), (53413319,291198311828,1), (53939700,8792969956,0),
  (54280800,140000479081,0), (54432000,325191042331,1), (55188119,17935331453,0), (55218359,252026157653,1), (55489259,193372110278,0), (56525519,310864872203,1),
  (56700000,228759226081,0), (56906759,28504811528,0), (57607200,262043756206,1), (57943019,145997573453,0), (58968000,132327409831,0), (59366819,29899196828,1),
  (59535000,287862597331,0), (59591819,334501283078,0), (59724119,280789798328,1), (59988719,173366828828,0), (60234300,335974815331,1), (61442759,291359278403,0),
  (61523280,172185893881,1), (61644600,134292584581,1), (62143200,69180123706,1), (62502300,239542999081,1), (64127819,238069466828,0), (64411200,332034590581,1),
  (64429200,11903673706,1), (64524719,76935012578,0), (65030519,40233645953,1), (65488500,124550650456,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 243707912834, [
  (332280,18076225784,1), (460800,150737371709,1), (664981,129620480068,1), (809881,259682460193,0), (1093381,295455553318,1), (1859281,110373617818,0),
  (2094901,237511536418,0), (2668201,174122306668,0), (2932981,56518941943,0), (2993281,253465990318,1), (3047580,161445105284,0), (3276781,289239083443,0),
  (3361381,222354015193,0), (4334400,54093237584,1), (4350481,235384407568,0), (4543081,113691701818,1), (4646401,200183091418,1), (4751100,193872463709,1),
  (5677081,256784074318,1), (6520500,116169059084,0), (6811081,40590163693,0), (7094581,76363256818,0), (8455381,32502333943,1), (9589381,175594706443,1),
  (10854900,285840666959,1), (11056500,43067520959,0), (11271600,66333609959,0), (11340000,240597209084,1), (11672280,14965522034,1), (12708000,133006360334,0),
  (13441201,96354712918,0), (13501800,254945947334,0), (14104080,320090996534,0), (15135901,86642404543,0), (15268381,287678793943,0), (15674400,50982533834,1),
  (16257481,300709186318,0), (16269901,229734777043,0), (16317781,138369951568,0), (16553401,265507870168,1), (17107981,48742182568,1), (17375400,158301813209,0),
  (17508600,100551351209,1), (17577000,274814950334,1), (18321300,20087814209,0), (18718081,105914942443,1), (18945000,167224101584,0), (19001581,141688035568,1),
  (19228381,314021023318,1), (20341080,354308737784,0), (21496381,240919485193,0), (21911400,85200275084,0), (22630381,24725574568,1), (22728780,173611413284,0),
  (24097500,147276096584,1), (24146280,83401004534,0), (25465500,39685247834,1), (27090781,60602357818,1), (27175381,353003572693,0), (27616201,88577953543,0),
  (27899701,124351046668,1), (28148400,119418016334,0), (28224781,203694730318,1), (28309381,136809662068,1), (28431900,316947704459,1), (28565100,259197242459,0),
  (28917000,271704246584,0), (29014981,114066961318,1), (29443381,279902034568,1), (29594401,114638738293,1), (30492781,130593192193,1), (30908581,207012814318,1),
  (31078800,286052984834,0), (31702500,73902989084,1), (33098580,260987625284,0), (35671381,233142725818,0), (36238500,801450959,0), (36522000,198331139084,0),
  (37599300,158514131084,0), (39523201,153902732293,1), (40071481,72072460693,1), (40131781,269019509068,1), (40188600,94329943709,1), (41189400,223626591959,0),
  (41205481,215164833193,0), (41217901,144190423918,1), (41350381,345226813318,0), (41391000,340139729084,1), (41501401,179963517043,0), (41606100,4119534959,1),
  (42135300,85412592959,0), (42339481,358257205693,0), (42399781,195917970943,0), (42484381,129032902693,1), (42767881,164805995818,0), (42815581,272337593068,1),
  (43042500,70792285334,1), (43769401,106861978918,0), (46008900,348054741959,0), (46142100,290304279959,1), (46425600,128547684959,1), (47578381,298467504568,1),
  (47911500,212600875334,1), (49279500,105010026584,1), (50675580,292094662784,0), (52946100,1008831209,1), (54148500,246818616584,1), (54246481,64295701318,1),
  (54432000,85062021584,1), (54892800,351377763584,1), (55115701,324991438543,1), (55176300,189621168584,1), (55380481,207388073818,1), (55440781,45048839068,1),
  (55525381,337450053943,1), (55778580,254766217784,1), (55808881,13936863943,0), (56858281,223914304693,1), (57196080,164555809034,0), (57348900,344944038209,1),
  (58124581,48366923068,1), (59183100,35226572459,0), (59251500,209490171584,0), (59258581,191459295568,1), (59300280,145615079534,1), (59583780,343144767659,0),
  (59995800,314049318584,0), (60619381,147598372693,0), (60619500,101899322834,0), (61413300,223838909834,0), (62015580,288983959034,1), (62036881,326463838318,0),
  (63302400,181632091334,0), (63433080,198773550284,1), (64002600,159654722459,0), (65488500,243707912834,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 959572719449, [
  (6480,150327582749,0), (22680,244608569549,0), (29279,637543521787,0), (51840,837793111499,0), (74520,122828961599,0), (90720,217109948399,0),
  (97319,623794211212,0), (119880,810294490349,0), (142560,95330340449,0), (158760,189611327249,1), (181440,533344091624,1), (187920,782795869199,0),
  (188039,252562825687,0), (204120,877076855999,0), (226800,162112706099,0), (233280,411564483674,0), (255960,755297248049,0), (256079,238813515112,1),
  (294840,134614084949,0), (317520,478346849324,0), (346680,12834476999,1), (346799,926279043862,0), (385560,450848228174,0), (414839,912529733287,1),
  (437400,329068620224,0), (453600,423349607024,0), (460080,672801384599,0), (482760,1016534148974,0), (505559,541298347762,0), (550800,989035527824,0),
  (573480,274071377924,1), (573599,527549037187,0), (589680,368352364724,1), (618840,961536906674,0), (641520,246572756774,0), (657720,340853743574,0),
  (664200,590305521149,1), (664319,156317651662,1), (680400,684586507949,0), (709560,219074135624,1), (732240,562806899999,1), (732359,142568341087,1),
  (748440,657087886799,0), (800280,535308278849,0), (816480,629589265649,0), (822960,879041043224,1), (823079,830033869837,0), (845640,164076893324,0),
  (868320,507809657699,1), (884520,602090644499,0), (891119,816284559262,0), (913680,136578272174,0), (952560,574592023349,1), (975240,918324787724,0),
  (981720,109079651024,0), (981839,445053173737,0), (1004400,452812415399,1), (1027080,796545179774,0), (1043280,890826166574,1), (1049879,431303863162,0),
  (1072440,425313794249,0), (1095120,769046558624,1), (1111320,863327545424,1), (1117800,54082408724,0), (1140480,397815173099,1), (1140599,60072477637,0),
  (1156680,492096159899,0), (1179360,835828924274,0), (1208639,46323167062,0), (1247400,808330303124,1), (1270080,93366153224,0), (1299359,733788695812,1),
  (1315440,780831681974,1), (1338120,65867532074,1), (1367280,659052074024,0), (1367399,720039385237,0), (1383480,753333060824,1), (1389960,1002784838399,1),
  (1412640,287820688499,1), (1435320,631553452874,0), (1451520,725834439674,1), (1458119,348807999712,1), (1474200,10870289774,0), (1503360,604054831724,0),
  (1526040,947787596099,1), (1526159,335058689137,1), (1594080,920288974949,1), (1616879,1022524217887,0), (1662120,892790353799,0), (1684919,1008774907312,0),
  (1707480,521558968274,0), (1746360,959572719449,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 199208815187, [
  (136080,633338630537,0), (500580,179398076162,0), (646380,644537164037,0), (1521180,201795143162,1), (2930461,780446908774,0), (3902461,515148317524,0),
  (5239080,745323965537,1), (6215940,89249881487,0), (8883961,1041746023774,0), (9005461,739118987524,1), (9695700,411980951687,1), (10196280,392170212662,1),
  (10206000,423179485187,0), (10584961,38544064399,1), (10852380,868507834037,0), (18020761,56941655149,0), (19381680,593743815662,0), (21524940,425205886487,0),
  (22953780,672133550162,0), (23229061,952779896524,0), (23342461,598470739399,1), (24192961,635799184399,0), (25607340,514794154487,0), (27556200,803929624187,1),
  (28056780,784118885162,0), (28567080,795317418662,1), (28712880,182597657162,0), (31968961,669128153149,0), (32659200,915914959187,0), (33435061,322862387149,0),
  (33548461,1046412079399,1), (34282440,705169223987,0), (38262780,1008089555162,1), (39385440,817154558987,1), (41089561,658818392149,1), (41202961,304509235024,1),
  (41470380,462560994662,1), (42345180,19818973787,0), (45917280,98208708287,1), (46063080,563347796162,0), (46427580,109407241787,1), (47277961,263181313774,0),
  (48857461,640465240024,1), (49591440,1041125228987,0), (49707961,677793685024,0), (49829461,375166648774,0), (50339761,397563715774,1), (54932461,599137318774,1),
  (55442761,621534385774,1), (56123280,322179378287,0), (56133000,353188650812,1), (57483961,711122653774,1), (58684500,409181318312,0), (58844761,770848165774,0),
  (59185080,389370579287,0), (59800561,402185332774,0), (60205680,411767646287,1), (60725700,453975452312,0), (61328340,220832650112,1), (62586961,935093323774,0),
  (63787500,521166653312,0), (63947761,994818835774,0), (64053061,588827557774,1), (64166461,234518400649,1), (64433880,966495002162,0), (65138461,1047078658774,1),
  (67451940,355215052112,1), (68880780,602142715787,0), (72792961,305175814399,0), (73483200,733938789812,1), (74129580,101408289287,0), (75109561,1074097342774,1),
  (75344461,417161149399,0), (77661061,108223828399,1), (77895961,529146484399,0), (80447461,641131819399,1), (80957761,663528886399,1), (83689200,957909459812,0),
  (85315561,444179833399,1), (86741280,994091388287,0), (86751000,1025100660812,1), (86887080,381371626787,1), (87251580,1005289921787,0), (87397380,392570160287,0),
  (87980461,201856011274,1), (88101961,977087824399,0), (89568061,630822058399,1), (91844280,28217873912,1), (91990080,493356961787,0), (92970061,780135838399,1),
  (94784461,500483571274,0), (95634961,537812016274,0), (96947280,140203208912,1), (98069940,1027127062112,1), (98307961,347170315024,1), (101549700,271999282937,1),
  (103289461,873768021274,0), (103410961,571140985024,0), (104611500,339190483937,1), (104877061,224875219024,1), (105112080,319379744912,1), (108275940,173238882737,1),
  (109714500,451175818937,1), (109850580,885305634287,0), (111065461,907096990024,1), (113616961,1019082325024,1), (114807780,532151881412,1), (114977761,948987649,1),
  (118598461,467821181899,1), (119230261,187591212649,0), (120056580,31417454912,0), (120080761,224919657649,1), (120186061,896787229024,1), (121271461,277179480649,1),
  (126252961,803777186899,1), (126374461,501150150649,1), (127953961,878434076899,1), (128075580,823313752412,0), (128221380,210593990912,0), (129096180,845710819412,0),
  (132814080,311380792412,1), (133178580,935299087412,0), (133324380,322579325912,0), (134028961,837106155649,0), (134539261,859503222649,0), (135389761,896831667649,0),
  (135608461,136531232524,1), (136580461,949091490649,1), (141448561,752139504649,0), (142373700,90023113562,0), (143149561,826796394649,0), (143996940,957136227737,0),
  (145595761,266914158274,0), (146081880,602542663412,0), (146956680,159800642537,1), (148079340,1046724495737,1), (149216461,733786352524,0), (149337961,431159316274,1),
  (150917461,808443242524,0), (151184880,714527998412,1), (156757561,346192665274,0), (158458561,420849555274,1), (160904761,938826168274,1), (162265680,495756647537,0),
  (164525461,327839513149,0), (165939840,360814318862,1), (165983580,1039285469912,1), (168535080,17419288037,1), (169045380,28617821537,0), (169749961,249183146899,1),
  (174852961,473153816899,0), (175023180,775719985037,0), (175363261,495550883899,0), (175543200,817927791062,1), (176145840,584784988862,1), (178094700,873920458562,1),
  (178741080,241389958037,0), (179105580,865308253037,1), (179834461,999751523149,1), (180126180,887705320037,1), (181248840,696770323862,1), (181422061,350858720899,1),
  (182507461,809109821899,0), (185058961,921095156899,0), (187375561,612157835899,1), (188300700,20032279187,0), (189076561,686814725899,1), (190040461,369834013774,1),
  (191522761,126932489524,0), (192713461,179192312524,0), (192883680,89809808162,0), (196465500,199208815187,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 2254545257738, [
  (1190700,2555039239988,0), (2823541,819458065126,1), (9161640,1117497122438,1), (9241981,394349290651,1), (10716300,1725414549863,1), (12587281,3160698135526,1),
  (14264640,2405328474938,0), (14719320,2088931390088,0), (15001740,2591348559188,0), (19367640,459583279313,0), (20104740,645603363563,1), (20355181,1692134895151,0),
  (38215681,1006224718276,1), (38544541,2681214259501,0), (42225300,3210109011113,0), (45926881,586901852776,1), (50333400,2022753389738,0), (52039141,1947399244876,1),
  (52431300,2552195167988,1), (53581500,2842468266488,0), (55864501,357186749851,0), (62596681,2533580259526,0), (62823481,1570195308151,1), (64297800,2313337558613,0),
  (67846140,2993251483688,1), (80457181,1847670082651,1), (81647881,2448658047151,1), (83892240,575612529188,0), (90357120,1775994592838,0), (91585501,2218942944226,1),
  (103914900,2610676398488,0), (106012800,3140118176738,1), (107163000,196814727113,1), (116178181,475849728901,1), (116404981,2746041325651,1), (119750281,2278813622401,0),
  (122982300,955515371738,1), (123481141,2437335085501,0), (126530640,1635429296813,1), (127306501,847122590476,0), (127518181,810250382026,0), (135229381,390927516526,0),
  (136038301,942932265976,1), (137473740,1163535537938,1), (141341641,1751424908626,0), (144845820,2592865397588,0), (149041620,418172405963,1), (151899181,2337605923276,1),
  (159202141,1065514731751,0), (159594300,494464637363,0), (160744500,784737735863,1), (163239181,2672006576401,1), (164697300,1782295989863,0), (169800300,3070127342363,0),
  (169986481,688310795026,0), (196158240,3039289899188,1), (197520120,2951840610338,0), (198427320,3180788406338,0), (199289041,2975175763876,0), (207480301,1432868106601,0),
  (211077900,552945867863,1), (216180900,1840777220363,0), (216609001,651148254226,1), (221283900,3128608572863,1), (223381800,424473802988,0), (224531881,194953180276,0),
  (225340801,746957929726,1), (226913281,1396929109276,1), (228484800,1712305155488,0), (229635000,2002578253988,0), (234469501,3198814625476,1), (234681181,3161942417026,1),
  (234738000,56833058363,0), (242392381,2742619551526,0), (243583200,2289074069363,1), (252330001,2512904448601,0), (257111820,1822966219463,0), (259062181,1455721410151,1),
  (260252881,2056709374651,0), (261307620,2881849775963,0), (266365141,183630218626,1), (274865400,482955033488,1), (278922301,1922803947226,1), (279968400,1770786385988,1),
  (283216500,2590501262738,1), (287169300,354482968613,1), (288319500,644756067113,0), (288591541,2779201427626,0), (293422500,1932587419613,1), (297164700,2876997078113,0),
  (306123181,418301709526,1), (310693320,2410889228213,1), (314889120,236196236588,1), (315341640,781541117438,0), (319946641,1359476236126,0), (320899320,1752975385088,1),
  (323983681,2965968080776,1), (328446900,1070878042238,1), (334076281,515044596151,0), (335647800,2888151172988,1), (338652900,412964199113,0), (341632501,2316930112351,1),
  (341844181,2280057903901,0), (347004000,2520510428363,0), (348364681,1259747073901,0), (348591481,296362122526,1), (355667641,3221232430501,1), (355849200,1519174891238,1),
  (359493001,1631019935476,0), (363820140,81632773688,0), (366451981,2844028493776,0), (367415881,1174824861526,0), (369797281,2376800790526,1), (384312481,2158118316901,1),
  (384969240,2185401719813,1), (386085301,1040919434101,0), (387657781,1690890613651,0), (395425681,222327373276,0), (402440400,342973364738,0), (403945801,355009257226,1),
  (404327700,819266547488,1), (409430700,2107097899988,1), (413286181,2769993744526,0), (413615041,1211406737626,0), (419636700,1449184056863,1), (424059300,2565304562363,0),
  (427109641,477591723001,1), (428062320,2928821402588,1), (430935001,2120955776101,0), (432710640,1299473291813,1), (437893981,100387786276,1), (443653740,827579532938,1),
  (455754481,2648054157526,1), (456021900,930896373488,0), (456718381,978850525276,0), (459099781,2180826454276,1), (462830641,2339347917376,0), (463012200,2695020908738,1),
  (473218200,2037107065613,0), (473388181,2925528932026,0), (475387801,844945097851,0), (476086140,2545310143688,1), (476960281,1494916277401,1), (477640800,3153227571113,1),
  (482743800,1207482375488,1), (484516501,63225245476,0), (484728181,26353037026,1), (485057041,1701342578251,1), (486292140,1887396300563,0), (486746820,1570999215713,0),
  (491849820,2858830568213,0), (493248301,159034920976,0), (494820781,809006100526,0), (524458800,2034262993613,1), (526119300,2453319227363,1), (527196481,3137989998151,0),
  (528160381,1468786365901,1), (531902700,679284878738,0), (536325300,1795405384238,1), (538098001,1239071262976,0), (538309681,1202199054526,0), (541428300,3083236736738,1),
  (545713740,715594197938,1), (550079640,1817405466188,1), (557281620,3203807614088,1), (562690681,2729554595776,1), (562917481,1766169644401,1), (563881381,96966012151,1),
  (566262781,1298941941151,0), (580551181,2043644418901,1), (581741881,2644632383401,0), (583143300,676440806738,1), (585484200,1267207887488,0), (589396500,2254545257738,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 116954824849, [
  (751259,1623828298562,1), (5103000,3112562536099,0), (8731800,140907243724,1), (9181620,3130749784024,0), (14839319,1033064180387,0), (25555619,1268233383887,1),
  (27426600,624132851974,0), (31032839,3113005135787,1), (36472259,2407725643562,0), (43416119,1660182056387,1), (44833619,1896595541387,0), (48478500,2706615696724,1),
  (48893339,271377260162,0), (52107300,2968536952474,1), (52374719,1343512414637,1), (54332759,2799674316062,0), (54472500,2273116909849,0), (59889359,2562327619937,1),
  (62467200,930226100974,1), (63658019,1026531702512,1), (65699100,456154849474,0), (70235219,1735461087137,1), (72193259,3191622988562,1), (77749859,2954276292437,1),
  (78865920,3006943774774,0), (81836039,2790736227287,1), (86281319,2600858870387,0), (86751000,2538637694224,0), (98743860,294833752999,0), (109074600,50208010099,1),
  (110945700,286310424724,1), (116344620,1366980757774,1), (117557039,341057024162,0), (120335339,1839171950162,1), (121447620,1129011920899,0), (122002319,151179667262,1),
  (123363000,677325886099,0), (123816719,2911307104637,0), (126100800,1134777091849,0), (131331359,896545761812,1), (132718619,386348870762,0), (134136119,622762355762,1),
  (134589600,2093940373849,0), (143635259,1525841130437,1), (147222360,2884494624874,0), (147619260,386910583999,0), (149218200,118332422224,1), (150579119,778297543262,1),
  (152960519,2986275065012,1), (159720120,961033918399,1), (161495759,1917789802937,1), (166738500,271379046724,1), (190597860,2478547785499,0), (193444319,1718974357262,1),
  (203095620,555087079024,1), (204120000,298930994224,1), (205578119,2190557045762,1), (206542019,928544534387,1), (206859539,2300800386662,1), (208198620,317118242149,0),
  (214095420,1551134419774,0), (216112860,1288703601124,0), (221340600,1282046695099,0), (223438619,2582505718262,0), (224720039,2692749059162,1), (226443600,1044077858224,1),
  (229165319,2502871702262,1), (238494359,14661248687,1), (241299119,2974454390762,0), (242263019,1712441879387,0), (243469800,2128646939974,0), (248840219,2421371264012,1),
  (250798259,643956617312,0), (251574120,3144747950899,0), (256354859,406609921187,0), (259159619,132826515137,0), (259885260,1618749268999,1), (260123519,2104390551887,0),
  (261484200,1350171107224,1), (263219339,1741184782037,1), (264988260,1380780432124,0), (273010500,1936716518599,1), (277984019,2496339224387,0), (281742300,1960668937474,1),
  (284107500,1265248894849,1), (284561219,3205268609012,1), (286845300,1722700100599,0), (288088920,2950951107274,0), (295334100,2681863382599,1), (302863860,476809922374,0),
  (308363760,974833592749,1), (309962700,706255430974,1), (314022539,1418915873537,1), (316386000,1530769679224,0), (320464620,1548956927149,1), (322240259,2211751307312,0),
  (326361420,2782973104774,1), (327483000,859302055474,0), (328378860,2520542286124,0), (329184119,1464207720137,1), (330601619,1700621205137,1), (333878760,3018565956499,1),
  (336328319,1620987189137,0), (338142719,1147538078387,1), (345657359,2366353283687,1), (347044619,1856156392637,0), (348462119,2092569877637,1), (350632800,364877913724,0),
  (359761500,1124822839849,0), (363840120,1143010087774,0), (372049319,2404884534137,0), (376857360,1876626609874,1), (378853200,2344040955349,0), (381378359,3150250628687,0),
  (382085100,1869969703849,0), (382765619,2640053737637,0), (383956200,2106072118474,0), (385147019,1614454711262,0), (391724219,2323384095887,1), (393682259,545969449187,1),
  (395251920,1187182081024,1), (396373500,2497087579849,1), (399111300,2954538785599,1), (403137000,718876000474,0), (408240000,480907163599,0), (409584719,2715332768387,1),
  (418486619,190374534512,1), (420232860,1470679770499,1), (421185539,537031360412,1), (422228700,1938094115974,1), (423963839,2035146286412,1), (427445219,3107281440887,0),
  (439749000,2091140740474,1), (443491319,739102676012,0), (443730420,543266404774,1), (445305719,265653565262,0), (454207619,974271879512,0), (455625119,1210685364512,0),
  (456078600,36209843224,1), (465604200,1532147276599,0), (473485619,1602634037012,0), (474449519,340621525637,0), (474767039,1712877377912,0), (477130500,2118692687974,0),
  (479212319,1523000021012,1), (480759300,2380613943724,1), (487105920,137319565399,1), (489123360,3108465294874,0), (491119200,342303092224,0), (492310019,732570198137,0),
  (492627539,2104826050412,0), (497072819,1914948693512,0), (509206619,2386531382012,1), (511377300,952800922474,1), (513266339,761313100787,1), (519481620,1968901933399,1),
  (520506000,1712745848599,1), (524262359,3052263460562,0), (524584620,1730933096524,1), (532895760,204934414624,0), (534608219,2225396927762,1), (536566259,447982281062,0),
  (537726600,2695861549474,0), (539597700,2931963964099,1), (544927619,3170428727012,1), (545891519,1908416215637,0), (554426759,839930953562,0), (554752800,546854083099,1),
  (557118000,3085010588599,0), (561099420,1537136252899,0), (562221000,2847041751724,1), (581612519,2692313560637,1), (581930039,830992864787,1), (589396500,116954824849,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 12677482735403, [
  (1917000,7482014957903,1), (4241819,4624156483189,0), (4468500,566920521653,0), (7303500,6895647301028,1), (7654500,5944364468528,0), (8505000,3639332989778,0),
  (9344819,11721227088814,1), (10422000,12456030254153,0), (12123000,7845967296653,1), (12973500,5540935817903,0), (13824119,5651310861439,1), (14010239,9758439186739,1),
  (14215619,9791509423939,0), (15808500,11869662597278,1), (16332419,11593747486564,1), (18246719,13670394058564,1), (18927000,3417880508528,1), (19113239,2843344750489,0),
  (19378800,11534852121278,0), (20628000,12819982592903,1), (20956979,4392844552339,1), (21478500,10514951114153,1), (22477439,2955226395364,1), (25515000,13587363582278,0),
  (25687919,12928239395314,0), (26354819,2683077343189,0), (27883800,2496702375653,0), (28282500,6086864326028,1), (29983500,1476801368528,1), (31225619,753359678314,0),
  (31870739,13579938743614,1), (33669000,5500496669153,0), (34020000,4549213836653,1), (35234939,13691820388489,1), (35256719,4632244312939,0), (36123239,7817360046739,1),
  (36328619,7850430283939,0), (36787500,11060879622278,1), (37966979,9366859848589,0), (39649079,2416718150089,0), (40359719,11729314918564,0), (41431619,935335847689,0),
  (42525000,9523229132903,1), (43024500,8169480486653,1), (43069979,2451765412339,0), (44215319,6504576900064,1), (44590439,1014147255364,1), (46683000,12266351389778,1),
  (51529500,13143495782903,0), (52425479,3786257321089,0), (53983739,11638859603614,0), (54107579,10848280664464,1), (54249300,1101551743778,0), (58050119,1769152581439,0),
  (58441619,5909351143939,0), (58673819,923974372564,0), (59184000,6410377516028,0), (60885000,1800314558528,1), (61600439,5988162551614,0), (61762079,475639010089,0),
  (63339239,12973351512364,1), (63544619,13006421749564,1), (63693000,8202216940403,0), (66703439,13085233157239,0), (66865079,7572709615714,0), (67575719,2873141342314,0),
  (68539500,9079361333528,1), (69913919,9046081115314,1), (70030800,366907208153,1), (71259300,11049582336278,0), (72960300,6439519378778,1), (73048500,10871200757903,0),
  (75683819,5897989668814,1), (77044500,41211587903,1), (79386300,3035891025653,0), (79460939,9809662108489,0), (79764300,2011432590653,0), (80119919,9228057284689,0),
  (80163119,13840238483314,1), (80786819,12995060274439,1), (81465300,11413534675028,1), (81553500,1833051012278,1), (82404000,13540184575403,1), (85266119,6925144047064,0),
  (85549500,5015226884153,1), (85657619,11065342609564,0), (86400000,2710195405403,1), (87774419,12867580672189,1), (89119800,4680416408153,0), (89688719,932062202314,0),
  (90555239,4117177936114,1), (96651479,13916264082964,0), (97129919,189907539064,0), (98333579,6966122384464,0), (99414000,9476050126028,1), (100264500,7171018647278,1),
  (102899819,11053981134439,1), (106698719,5906077498564,1), (107379119,4984064907064,0), (107919000,437900380403,1), (108626400,12532864636778,0), (113406300,8919787168778,0),
  (116032439,2287980440989,1), (116280900,5799746369903,1), (116424000,5411915676653,1), (117126119,10458755378314,1), (119242919,12260993440939,0), (120344400,8798983235528,0),
  (120446579,5025043244464,0), (121911300,13893802465028,1), (122761800,11588770986278,1), (123612300,9283739507528,1), (123867479,5060090506714,1), (124345919,5345899004689,1),
  (129492119,3042985767064,0), (129699900,11467967053028,1), (129883619,7183184329564,0), (130416300,4855652719403,1), (133204079,1749472195714,1), (133290900,1735611920528,1),
  (133434000,1347781227278,0), (137146500,5298300925403,1), (137354400,4734848786153,0), (138204900,2429817307403,1), (138847500,688237967903,0), (139771800,7524636536903,1),
  (140622300,5219605058153,0), (145859400,9708864082403,1), (146458919,3404819864689,0), (147125819,7171822854439,1), (147560400,5098801124903,0), (147662579,10181034710089,0),
  (151151400,9378611034278,1), (151294500,8990780341028,0), (151561919,10501890470314,1), (151605119,1101906627064,0), (151996619,5242105189564,0), (152001900,7073579555528,0),
  (152239500,6429634253528,1), (155007000,12941300039153,0), (155155439,5320916597239,1), (155857619,9351492972064,0), (157632300,1155470608778,0), (160258439,12417987202864,0),
  (160280219,3358411127314,0), (160506900,12047594851778,0), (162869400,5644729633028,1), (164672579,1142884964464,1), (165361439,5502892766614,1), (165383219,10455481732939,0),
  (166137300,6129485905028,0), (168571919,1463740724689,0), (169238819,5230743714439,0), (169249500,2365499804153,1), (172224900,8313713450528,1), (172867500,6572134111028,0),
  (173075400,6008681971778,0), (174109619,3301026049564,0), (174341819,12327814320064,1), (178140719,7179910684189,1), (180522000,13851180886028,1), (183073500,6936086449778,1),
  (183465119,4635517958314,1), (187110000,10008498917903,1), (187474439,3561813626614,0), (187960500,7703467439153,1), (188176619,7592390001439,1), (190728000,202968182903,1),
  (191578500,11910101746028,0), (192599219,1599308156689,1), (193465739,4784423890489,1), (194764500,3275380651028,0), (195615000,970349172278,1), (196465500,12677482735403,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 1554120395224, [
  (862740,3676764894199,0), (1254960,10129107090499,0), (1845540,7015690609324,0), (3976679,379384018712,1), (3999179,4923653123087,0), (6528179,5656692930587,0),
  (6811679,12470689494962,0), (6948540,100596173074,1), (8377679,12076889213087,1), (8866260,7154711416249,1), (9079560,13538127330124,1), (9133679,2223216634337,0),
  (9228179,4494548822462,0), (10425179,5240426454962,1), (11275679,11670251106212,1), (12051540,7197666778699,0), (13969260,239616979999,0), (14236679,12777834458087,0),
  (15713460,4548504562999,1), (16677360,3242320058374,1), (17872740,8650780190449,1), (18826560,2998914896374,0), (21780360,10339390663999,0), (22687679,1713875927462,0),
  (22975740,1735685754199,1), (25522679,13805181403712,1), (27844679,3557708543087,0), (27939179,5829040731212,0), (30979260,5213632276249,0), (31192560,11597048190124,0),
  (31468500,947533163974,0), (31584060,13735508889499,1), (32678100,3979121348599,1), (34164540,5256587638699,0), (35733240,12472279747324,0), (36673679,1579078764962,0),
  (37826460,2607425422999,1), (38869679,2315328028712,0), (39981179,11014880139962,0), (39985740,6709701050449,1), (42249179,9478192487462,1), (43893360,8398311523999,1),
  (44445179,10214441751212,0), (45651179,7173161008712,1), (46555679,4892200451837,0), (47406179,11322025103087,0), (47500679,13593357291212,0), (49688100,8953136644849,1),
  (51982679,5218602152462,1), (53305560,9655969050124,0), (53581500,13018619065849,0), (53697060,11794429749499,1), (54791100,2038042208599,1), (54836460,7581440719249,1),
  (56235179,9343395324962,0), (56730179,11232160328087,0), (57558060,3893390353249,0), (57846240,10531200607324,0), (58692179,12349372048712,0), (59939460,666346282999,0),
  (60109679,4382859744962,1), (60960179,10812684396212,0), (61959179,10803056027462,1), (63156179,11548933659962,1), (64006679,3966593269337,0), (64146600,3372534117349,0),
  (65633040,4650000407449,0), (66339000,9743048017099,0), (67201740,11865692516074,1), (70693679,6553094061212,1), (74568179,1592558481212,1), (74946179,10677887233712,0),
  (75205260,1331473996249,1), (75418679,8022383132462,0), (75810060,9853350609499,0), (76291679,4984311846212,0), (77614679,8758632396212,1), (78253679,6101523566837,0),
  (78390540,1374429358699,0), (78465179,1176292005587,1), (80797500,4162445489599,1), (84560760,2665965904999,1), (85165560,11187842518249,0), (85678679,6408668529962,0),
  (87155460,5822337748624,1), (87746040,2708921267449,1), (88119360,4516153243999,1), (88743179,6000425694962,1), (89593679,12430250346212,1), (89877060,2134287382624,1),
  (90255179,305245579337,1), (94417740,3009518939824,1), (94980179,1774534650587,0), (95853179,12748628406212,1), (96325679,10093124304962,1), (96964679,7436015475587,1),
  (97807500,9136460785849,0), (98382179,13481668213712,1), (99381179,13472039844962,0), (100137179,3618367266212,0), (104756040,7682936563699,1), (108304679,13764742254962,1),
  (108372600,13502540879224,0), (109268460,3881258608624,1), (109859040,767842127449,0), (110232360,2575074103999,0), (111990060,193208242624,1), (112381560,2331668941999,1),
  (113691179,3109026559337,0), (114564179,70955273087,0), (115335360,9672144709624,0), (117943679,7233819731837,0), (118942679,7224191363087,1), (122616540,11504436120574,1),
  (123424679,12861601266212,0), (126278460,8855273904874,0), (128786760,12795972666874,0), (129391560,7305684238249,0), (130134179,5980206120587,1), (131551679,12025858858712,0),
  (134157179,8592382562462,1), (134494560,390589801999,0), (135448679,11609592383087,1), (135588600,4646367302974,0), (137653679,8558683271837,1), (138504179,976342881212,1),
  (138992760,12977948836249,1), (139597560,7487660407624,1), (141700860,1968486872749,0), (142135679,183928133087,1), (142324679,4726592509337,1), (146647260,2605307181874,0),
  (146803860,9065557478374,0), (147711179,8083041855587,0), (152017679,3497049819962,0), (152962679,12198206659337,1), (154159679,12944084291837,1), (156002760,3939799090624,0),
  (156216060,10323215004499,1), (156607560,12461675703874,1), (159188040,3982754453074,1), (161710560,5546581267624,0), (163813860,27407732749,0), (165004679,3371881026212,0),
  (167295179,6379462478087,1), (169249500,10410293971474,0), (169257179,7496674198712,1), (169468679,2571442637462,1), (169824179,7112502285587,1), (170674679,13542326936837,0),
  (171579179,11261366379962,1), (171673679,13532698568087,1), (175494179,3270783154337,0), (178115760,1998719950624,1), (178329060,8382135864499,0), (179746679,7395576326837,0),
  (179859960,6307607533624,0), (180408179,9282736601837,1), (181674360,3848907289624,1), (182604179,10018985865587,0), (182865179,12288713325587,0), (183218760,9095790556249,1),
  (183432060,1467041428249,1), (183708000,4829691443974,1), (183715679,4706372934962,1), (183823560,3605502127624,1), (184962960,13404678139249,1), (185133179,10752025673087,0),
  (189385679,864653803712,1), (191140679,5013517898087,1), (191235179,7284850086212,0), (191362500,8469214831474,0), (196132860,12280469803999,1), (196465500,1554120395224,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 19305945078536, [
  (13369741,21274902539122,1), (15309000,23345816038661,1), (29971620,18975961624736,0), (41334300,7513889303036,1), (49567021,13139354593597,1), (51097921,3858569955472,0),
  (70421400,7623075004661,1), (84777721,1456484519722,1), (102161941,12649232110747,0), (138903541,16907474474122,1), (139890121,20454796602472,1), (149381820,10131919793111,0),
  (164690820,14171790753236,0), (171052441,23786173676497,1), (173569921,18052711166722,1), (176631721,24713038965847,0), (189831600,24000930248411,0), (190716120,23561761092986,0),
  (193777920,14280976454861,1), (206263141,12103303602622,1), (208780621,6369841092847,0), (231165900,12208874472911,1), (257191200,21598844812661,0), (261137520,11878891019111,1),
  (286278300,21708030514286,1), (300634621,4404498463597,1), (301587300,526004399036,1), (333327841,23676987974872,0), (334314421,2002413027847,1), (353637900,19305945078536,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 6947117302241, [
  (6967501,10921694784232,1), (15064261,6115097563807,1), (44396100,11096173963991,1), (44634240,2247279434516,1), (47457900,1815389325866,0), (50274961,19654124565307,0),
  (63610801,20639222228857,1), (82423861,1310926692307,0), (108932040,9125978636891,1), (129439501,25115835995482,1), (130970401,15835051357357,0), (140842800,8803274229866,1),
  (153328140,13275035298641,0), (166181101,4152181283482,0), (166868100,18193244569616,0), (171216061,17907153339307,0), (179353440,22665005638391,1), (204895861,15505067903557,0),
  (207957661,22165395702682,0), (208202400,6401188794116,1), (208440540,22774191340016,1), (234227700,15791159133866,1), (237289500,6510374495741,0), (241637461,19763310266932,0),
  (243168361,10482525628807,1), (244699261,1201740990682,1), (249774840,10982135564516,1), (258035101,2186838654232,0), (263314800,15900344835491,0), (272738340,4430993467016,1),
  (276848161,8080440193057,1), (286278300,9349202737991,0), (288653101,18346322494732,0), (289340100,68418099866,1), (317134440,8580050128766,1), (326925601,13323780219982,0),
  (333491461,17797967637682,0), (353637900,6947117302241,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 8565468927131, [
  (3805261,3009209183212,1), (4422481,12558971930737,1), (10128240,4368231908156,0), (13190040,20309344345406,1), (16737840,9955766861156,0), (17340480,6607751965931,1),
  (22963500,2014326829631,0), (32353020,20634128480081,1), (36571381,19437671133112,0), (38102281,10156886494987,0), (41164081,16817214294112,1), (44940301,20827969067137,0),
  (46427580,6716937667556,1), (47662020,24673999440206,1), (52050600,2123512531256,0), (54524340,8517288569906,0), (57658921,12263303983162,1), (58072140,23385608161031,0),
  (58917661,22007521265962,1), (66066721,3729488192662,0), (73687320,8842072704581,1), (74843881,14415128858362,1), (77089201,2484771194137,0), (80549640,17907258909656,0),
  (84097440,7553681425406,0), (84700080,4205666530181,0), (87761880,20146778967431,0), (91338721,9861218547412,1), (96650820,2290930607081,0), (96684721,19888972033162,1),
  (99746521,1327402756912,0), (101277421,17268515194162,0), (110725380,13595636869931,0), (113830801,6743013557512,0), (115361701,22684125994762,1), (119410200,24943324170881,1),
  (121883940,6115203134156,0), (124945740,22056315571406,1), (126277261,17203350394462,1), (126549421,23400245548912,1), (127808161,7922565756337,0), (128080321,14119460910787,0),
  (134957221,14866429758412,1), (144108720,22381099706081,0), (148497300,25052509872506,0), (149041501,20282040559012,0), (150971040,6224388835781,0), (154518840,21092708426906,0),
  (160229221,20998160113162,0), (163806300,3870483757256,0), (164549761,12180808119712,0), (165166981,21730570867237,1), (176996340,15614359175531,0), (180544140,5260781691281,0),
  (181146780,1912766796056,0), (189831600,13260454097006,1), (193097520,25219927948331,0), (198846781,19328485431487,1), (203021640,25004329515281,1), (212795100,6709311999506,0),
  (215856900,22650424436756,1), (216872521,5493790482412,1), (221878440,18690622991156,0), (225542880,6061823457806,1), (230995681,985287558487,0), (234057481,7645615357612,0),
  (237493620,4147087534706,1), (237833701,11656370130637,0), (244355940,13212273739781,0), (249021421,12372489684787,1), (251568180,15451793797556,1), (251811061,12835922329462,0),
  (252083221,19032817483912,1), (257191200,10858368661256,1), (258960121,19779786331537,0), (260491021,10499001693412,0), (267737281,5243529921862,0), (269268181,21184642359112,1),
  (269982601,18535069333012,1), (270867240,21529451233406,1), (273929040,12248666595281,1), (277593480,24841764137306,1), (283959961,19714621531837,0), (284232121,689619610912,0),
  (285490861,10433836893712,0), (285763021,16630732048162,1), (286278300,10967554362881,0), (287021761,1153052255587,0), (287293921,7349947410037,0), (289544220,22927028214206,1),
  (295701721,24038028694912,0), (303618780,9009837401681,1), (306724201,22793311696387,0), (308255101,13512527058262,0), (309786001,4231742420137,0), (314777340,1529403665906,0),
  (319170661,8031751457962,0), (321989580,3768923723681,0), (322232461,14692079257087,1), (322504621,20888974411537,1), (329381521,21635943259162,0), (330878520,11134972438706,1),
  (333940320,1854187800581,1), (337740840,20200158643781,0), (344350440,565796521406,0), (353637900,8565468927131,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 30395250400204, [
  (12319981,18566969600558,0), (15309000,14563323664579,0), (29276521,3432791491508,1), (29446621,33907733989508,1), (32270400,8632633649329,1), (36837061,22411923863708,1),
  (38272500,11833681123954,1), (39924900,21734917844329,1), (42937981,39312252909308,1), (44491561,6579997128083,1), (44585521,13805433145883,0), (44755621,2243880518258,1),
  (47579400,34837202039329,0), (52146061,32784565518083,0), (53581500,38038249513954,0), (55233900,5902991108704,1), (58246981,7648399438058,0), (62888400,19005275303704,1),
  (65901481,33852967828058,1), (69813781,20156228146433,0), (70542900,32107559498704,1), (73555981,18021041092433,1), (75203521,34550716454633,1), (76545000,35308606973329,0),
  (83028121,7157237091383,1), (84199500,6374396042704,0), (85122781,30528869800808,1), (85851900,16275632763079,1), (93506400,29377916958079,1), (96519481,12561756011183,1),
  (98439181,2185648144058,1), (100431781,40901511455183,0), (102060000,8922062413954,1), (104173981,38766324401183,1), (106774200,40878810862579,1), (108815400,13545990222454,0),
  (113646121,27902520400133,1), (114817500,16747037697079,1), (116469900,26648274417454,0), (117369000,35126630803954,1), (131778900,10816347681829,1), (144366181,33303573107183,0),
  (147987000,3462777332704,0), (152020681,17471646371558,1), (157804200,30142216869454,0), (158968861,2406676977083,1), (159675181,1639719635933,1), (163125900,14429874473704,1),
  (168010200,19587599045704,0), (174984181,12012361290308,1), (175883400,22254849756829,1), (179066581,28790564106683,0), (183319200,3755672310079,1), (183537900,35357133951829,0),
  (189586861,23151960285833,1), (194375581,39163205761058,0), (197241361,7320033550208,1), (198846900,19525207216204,0), (201398400,37904800323079,0), (209052900,8970589392454,0),
  (216707400,22072873587454,1), (216877500,37310344836454,1), (220204861,1860748468958,0), (224993581,17871993944183,1), (232016400,6240946851829,1), (232186500,21478418100829,0),
  (232648081,2040067208558,0), (234349200,35055573442579,1), (234689281,31447416179558,1), (235513861,12233390123333,0), (239670900,19343231046829,0), (240302581,28244635598558,0),
  (247957081,12412708862933,0), (249998281,41820057833933,1), (251163061,41519421648083,0), (251257021,6708362540258,1), (254250900,10270419173704,0), (255611581,38617277252933,1),
  (258477361,6774105042083,0), (262634400,16613588506204,0), (266472061,9855568176833,0), (266566021,17081004194633,0), (267737400,11336279594329,1), (272961781,36360772752683,0),
  (273786361,17146746696458,1), (277214400,7540776633079,1), (277943400,781661770579,0), (280227481,10923970486808,1), (280616281,20528846017058,1), (289095361,27519388350833,1),
  (292523400,33745345023079,1), (293252400,26986230160579,0), (295925281,30901487671433,0), (300177900,4811134092454,0), (305008621,10432808140133,0), (307103281,33804440849558,1),
  (315486900,31015702482454,0), (321489000,34216749957079,1), (322412281,2140587378308,1), (327802021,16535075686508,0), (329143500,5282539026454,0), (335362561,35514208058708,0),
  (337721281,12513229032683,1), (349117981,36582610368683,1), (352107000,2552896485829,0), (353759400,12454133206204,1), (359372700,10852742915704,0), (360684781,7053943951433,0),
  (361413900,25556417401204,0), (364426981,4918756897433,0), (365980561,14222996241833,0), (366346681,36579144155933,1), (368339281,33258512341433,0), (372081481,31123325287433,1),
  (381289561,24595637896208,1), (381553621,20259521286383,1), (383648281,1594658870183,1), (384377400,22826774860579,0), (389990700,21225384570079,1), (391302781,27799227260183,1),
  (398957281,11967300524558,1), (405299700,5393457834454,1), (407340900,20097132319954,0), (419928181,9828647257808,1), (422649900,4265205584329,1), (425711700,26320717312579,0),
  (427582681,36033215647808,0), (430304400,17367489779329,1), (431203500,25845846165829,1), (435917700,15766099488829,0), (437229781,16880657097683,0), (437958900,30469773974329,1),
  (438858000,38948130360829,1), (442891681,4369362176558,1), (443790900,18433350199954,0), (446512500,10013919430204,1), (446974081,21147564992933,1), (451445400,31535634394954,0),
  (453267900,14637847238704,0), (456329700,36693358966954,1), (458881200,13036456948204,0), (465855181,40946572220933,0), (474408900,28805991854329,0), (482063400,41908276049329,1),
  (489717900,12974065118704,1), (492901081,10228994830433,0), (494602200,18131789690704,0), (499923900,2419447294954,0), (502596781,23804417065808,0), (504808200,7577171866954,0),
  (505026900,39178633508704,1), (509911200,2299862955079,1), (511075861,30794959399583,0), (515232900,28624015684954,0), (515864581,4769709749183,0), (517905781,34177058720183,0),
  (519164521,41101858552133,0), (530541900,12792088949329,1), (533214781,2513205248933,1), (534039361,25335674318333,1), (535644900,7514780037454,0), (541693861,9503747582708,1),
  (545121900,3719277076204,1), (548523781,12885846903308,0), (560430900,29923845466204,0), (561791581,35887634712308,1), (565091521,30183288389633,0), (568085400,989634535579,0),
  (574087500,4190682010204,1), (575739900,14091918730579,1), (588055021,24724003308383,0), (589396500,30395250400204,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 7889720741191, [
  (3911760,18411670250416,1), (3957120,54745809903766,0), (7537320,16948048585141,1), (17743320,1480074188266,0), (21307439,44518864555733,1), (26070239,28083150222233,0),
  (37977239,41964665706608,1), (41379239,30224869754108,0), (45688439,15354461547608,1), (51180239,12109019886608,1), (55392120,34816864136266,0), (60044760,15794013044791,0),
  (60997439,17496181079483,1), (63844200,25346056975066,0), (67056239,12294106759733,0), (68114639,45288926675483,0), (73217639,27679232746733,1), (74050200,9878082578191,0),
  (106017120,10007668571266,0), (117519239,3066204085358,1), (119977200,22728399769441,0), (120305520,21334985206516,1), (128130239,5714079555983,0), (130009320,51215561095141,1),
  (152030639,30561299771108,1), (153807239,42754117879733,0), (157001760,6275259569791,0), (163296000,35256136981816,1), (174057239,12139238151608,0), (176438520,18717328000891,0),
  (185964239,26020753635983,1), (186644520,3249353604016,0), (199167239,51135909134108,0), (219429000,32638479776191,1), (220146239,33711302078483,1), (237172320,26228833223266,1),
  (252303239,16977937834733,0), (258766920,219217081141,0), (259107120,52842059208766,1), (264615120,20062796250016,0), (274821120,4594821853141,0), (280426439,29870560596983,0),
  (281220239,27131274874733,1), (283099320,39079150414516,0), (286485239,24668486277233,0), (300017639,14617387700483,0), (304693920,13069534272391,0), (315240120,50224402003141,1),
  (327147239,33556433470358,1), (330954120,1977164647516,0), (339406200,47477158804441,1), (339734520,46083744241516,0), (342456239,35698153002233,0), (347154239,35191997063483,0),
  (352257239,17582303134733,1), (360826920,10451877066766,1), (366224760,46491993001666,1), (372519000,20502069095566,1), (373236239,157696079108,1), (405393239,38395133153483,0),
  (413898239,9045643272233,1), (422357760,43874335796041,0), (427911120,47429212490641,1), (428413439,13926648526358,0), (428652000,17884411889941,1), (432563760,28406361399166,0),
  (432695639,51502557416108,1), (446395320,11474765337016,1), (451672200,42241844393191,1), (453107639,36034583019233,1), (484044120,44811555285016,1), (487041239,31494036884108,1),
  (488696760,25788704193541,1), (490443239,19754240931608,1), (494250120,29343580888141,0), (494752439,4883832725108,1), (495546239,2144547002858,1), (496766639,50286272249858,1),
  (502528320,8857108131391,0), (514343639,44601461146733,1), (521223239,39184585326608,0), (531607439,42615113860733,1), (534669120,20002359720016,0), (541473239,8569705598483,0),
  (548629200,32723090918191,0), (558661320,6239450925766,0), (558835200,17255116521316,1), (561480239,10205269191608,0), (580255920,35200636101766,0), (582459239,47751463454108,1),
  (583517639,25775482051733,0), (590802120,17384702514391,1), (605090520,28712019149641,0), (615024360,15122412105166,1), (615296520,13244044752766,1), (618358439,18104323662608,1),
  (619719239,13408405281608,0), (623121239,1668609329108,0), (636388920,32582978896141,1), (640131239,52911232202858,0), (641786760,13652293512916,0), (649856639,16732666250483,1),
  (653334239,23055586382858,1), (671157360,12504754899541,1), (681363360,52007581820791,0), (689460239,47596594845983,1), (694008000,512686798066,1), (701367239,6507309012233,0),
  (703473120,14589513001891,0), (704769239,49738314377858,1), (709872239,32128620449108,0), (714570239,31622464510358,0), (716195639,7689850449233,1), (733345920,23064225421141,0),
  (735549239,14197857454733,0), (743551920,7596251024266,0), (743892120,5248291833766,0), (749400120,27439830193141,1), (757678320,6953357436391,1), (760347000,37397856513691,1),
  (766345439,2160411591983,0), (767884320,46456184357641,1), (789478920,20446568215516,1), (790726439,27966809901983,0), (797843639,788754179858,1), (800025120,2630634628141,1),
  (801321239,7111674312233,0), (801888239,5155041653483,1), (802946639,38149861569233,1), (815739120,9354198590641,0), (834453360,39871171140166,1), (854457239,27924504330983,1),
  (857065439,18923994100733,1), (857304000,27879103038691,1), (864182639,46716739696733,0), (867510000,12411128641816,1), (870446520,11340294057766,1), (883536239,53224746702233,1),
  (923643000,9793471436191,1), (924198239,7141892577233,0), (936785520,48225463773391,1), (949875239,44181930900983,0), (963275760,48633712533541,0), (963407639,34130832324233,1),
  (968510639,16521138395483,0), (968829120,52188589228141,0), (969570000,22643788627441,0), (977107320,31702116471391,0), (980671439,32144485038233,0), (990537239,53069878094108,0),
  (998701920,5692500329266,0), (1005846239,240796307858,1), (1008907920,45195327250516,1), (1010155439,40341189419483,1), (1012169639,30772827626108,1), (1015647239,37095747758483,1),
  (1019454120,27379393663141,1), (1024962120,49570932022516,1), (1043676360,25117103253916,0), (1043948520,23238735901516,1), (1047010439,23101669236983,0), (1065040920,42577670044891,1),
  (1068783239,2937776459108,1), (1081986239,28052931957233,0), (1089875520,36089053092766,1), (1091803439,33440093150108,0), (1096085639,16045200721733,0), (1097862239,28238018830358,1),
  (1098920639,6262037427983,0), (1138524239,37125966023483,0), (1145680200,34864810450066,1), (1155534239,33397787579108,1), (1155942360,19881788842666,0), (1178793000,7889720741191,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 26843705241979, [
  (168480,35686476128929,1), (1360800,55511017790854,0), (1701119,69474355464827,1), (3402119,17914440808577,1), (3570480,67653623215804,1), (3910680,15268749925054,0),
  (5103119,45756794722952,0), (5346119,38391092629202,1), (6804000,11375730845104,0), (7484400,65410521404854,1), (8164800,40043043393979,0), (8505119,22039233981077,0),
  (8748119,14673531887327,0), (8991000,37597630298854,1), (9185400,41692960662979,0), (10206119,49881587895452,1), (11032200,40897464836854,1), (11907119,77723941809827,0),
  (12075480,28468088077054,1), (12150119,70358239716077,0), (12733200,17179904094979,1), (13608119,26164027153577,1), (13676040,33072142932454,1), (13851119,18798325059827,1),
  (14094000,45847216643854,1), (14288400,49942547007979,0), (14434200,72864611923729,0), (16057440,63389372750329,1), (16135200,49147051181854,1), (17758440,39671812008454,1),
  (18711119,30288820326077,1), (18954119,22923118232327,1), (22113119,6571259584202,1), (22181040,73288876364329,0), (22599000,6661681505104,0), (22861440,47921398353454,1),
  (23814119,34413613498577,0), (24640200,9961516043104,0), (26263440,486276869704,0), (30861119,59015058491702,1), (32827680,9081560166304,0), (33067440,64420571043454,1),
  (34020119,42663199843577,1), (35721119,70505553757952,0), (35964119,63139851664202,1), (37422000,60873248915104,1), (37422119,18945639101702,1), (37665119,11579937007952,1),
  (37930680,17331146511304,0), (38782800,10138292893354,1), (39123119,46787993016077,0), (40483800,65823000722104,1), (40824000,13438127431354,1), (40992480,22280898318304,0),
  (41067119,67264644836702,1), (42693480,77965606147054,0), (43885800,18387879238354,0), (44226000,45405274518229,1), (44226119,50912786188577,0), (44394480,54248045405179,0),
  (45586800,74072587067104,1), (45927000,21687713776354,0), (45927119,78755140102952,1), (46170119,71389438009202,0), (46607400,75722504336104,0), (48988800,26637465583354,1),
  (49329119,55037579361077,1), (49572119,47671877267327,0), (49837680,10112758459429,1), (50009400,28287382852354,1), (51030119,3477664704827,1), (51198480,38780071008304,1),
  (51856200,27491887026229,1), (52731119,31320018619202,0), (53217000,56159199575104,1), (54432119,59162372533577,1), (54675119,51796670439827,1), (54918000,32441638833229,1),
  (55180440,73701355681579,1), (55258200,59459034113104,1), (55792800,11169491186479,1), (57834119,35444811791702,0), (57902040,51633712208704,0), (58320000,64408785920104,0),
  (59535119,63287165706077,0), (59778119,55921463612327,0), (61722000,16973664436354,1), (61916400,21068994800479,1), (61984440,58233381284704,0), (62937119,39569604964202,1),
  (63180119,32203902870452,1), (66339119,15852044222327,0), (68283119,36328696042952,0), (70489440,19047846145954,0), (71442119,19976837394827,0), (73143119,47819191309202,0),
  (73386119,40453489215452,1), (76788119,16735928473577,1), (78489119,44578282387952,1), (80115480,32592881249554,1), (80455680,59610276529429,1), (81648119,28226423739827,1),
  (81891119,20860721646077,1), (83349000,55717257449479,1), (85050119,4508862997952,0), (85293119,76545429474827,1), (86410800,60667009256479,1), (88452119,60193570826702,1),
  (90153000,40249283052604,0), (90153119,8633656170452,0), (90321480,49092053939554,0), (90639000,10786474677604,0), (90833400,14881805041729,1), (91854000,16531722310729,1),
  (92534400,70566512870479,0), (93214800,45199034859604,0), (93723480,1656932455804,0), (94235400,46848952128604,1), (94381200,69771017044354,1), (95499119,5392747249202,1),
  (97025040,61945695139954,0), (97443000,74720768851354,1), (97637400,78816099215479,0), (98658119,68443157171702,0), (98901119,61077455077952,1), (99144000,51003208109479,0),
  (99484200,78020603389354,0), (100359119,16883242515452,0), (100602119,9517540421702,0), (100845000,27285647367604,1), (101185200,54303042647479,0), (103761119,72567950344202,0),
  (104004119,65202248250452,1), (107163119,48850389602327,1), (107231040,78444867829954,1), (107406119,41484687508577,1), (107649000,11817672970729,0), (107989200,38835068250604,1),
  (108864119,76692743516702,0), (109107119,69327041422952,1), (110565119,25132828860452,0), (112334040,7292185604329,0), (113967119,1415268118577,0), (114210119,73451834595452,0),
  (116416440,13891854680329,0), (117369119,57099975947327,0), (117612119,49734273853577,1), (117877680,14237551631929,1), (120771119,33382415205452,1), (122715119,53859067026077,0),
  (122980680,22487137976929,1), (124173119,9664854463577,0), (124681680,78171845805679,1), (126042480,27436889783929,0), (126117119,30141506284202,1), (128935800,23543870703979,1),
  (130977000,26843705241979,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 119417086907357, [
  (2687461,71845887875239,0), (42014700,88311293688857,0), (47083561,28062421523614,1), (50291161,94062578496364,0), (51238980,46019685304832,1), (57203820,122545112833382,1),
  (68890500,57181236981107,1), (72342720,122569376322632,0), (73254661,10535516753239,1), (81954180,10442477638832,1), (93010561,113227268791114,0), (95707861,94208159431864,0),
  (96218161,53117940386989,0), (118671361,10681097688739,1), (141634861,53263521322489,1), (142145161,12173302277614,1), (150844680,74316113089457,0), (187561861,12318883213114,0),
  (204328980,61851612040457,0), (210525361,54901306846864,0), (211983480,68948682646082,0), (233999161,56393511435739,1), (254275081,113609245436164,1), (277238581,30082183693039,1),
  (279415861,56539092371239,0), (280873980,6712832719832,0), (288528480,13809903325457,1), (294493320,90335330854007,0), (296182980,20906973931082,1), (311589180,97245110430707,1),
  (325342861,15594454261864,1), (346129081,31719969217414,1), (357418980,77683538776082,1), (365073480,84780609381707,1), (371038320,35196551533382,0), (371269861,100759301529364,1),
  (375886980,30751018141082,0), (385514521,41899889442889,0), (435846169,57938358297934,1), (452431980,101721724197332,1), (460086480,108818794802957,1), (472333680,120174107771957,0),
  (499311421,84773474947639,1), (504832381,115829354702539,0), (517069861,16816294256239,0), (525817980,107709606722957,0), (527795881,32302292959414,1), (528976980,46582944876707,1),
  (536631480,53680015482332,1), (550759381,74884716593164,0), (562996861,101981141523739,0), (569222521,4230822382264,1), (576774961,1421110327114,1), (605521980,117553650932957,0),
  (608923861,61036503414364,0), (615149521,89395669649764,1), (622701961,86585957594614,1), (645665461,3058895851489,1), (654850861,20091865304989,1), (668628961,45641319485239,0),
  (678907980,123541533458582,0), (689721480,69511942217957,1), (713025061,1857853133614,1), (726706080,69773641280582,1), (728946421,6159769777639,0), (766266480,14373162897332,0),
  (806409961,48916890533989,1), (811172880,98045805575957,0), (818827380,105142876181582,0), (850806061,5133424182364,0), (887450580,92702638621832,1), (895372380,50004096860957,1),
  (919696561,6771209706739,1), (922904161,72771366679489,1), (945867661,115353790313239,0), (971917380,120974802917207,0), (975573720,77257310148257,0), (991284361,115499371248739,1),
  (991794661,74409152203864,0), (1012070581,5515400827414,1), (1037211361,74554733139364,0), (1040540580,108534565357457,1), (1040807880,58738952990957,1), (1052118720,22118530827632,1),
  (1056116880,72933094202207,1), (1057477561,10046780755489,1), (1057997581,90680248094914,0), (1083138361,33610095029989,1), (1103924581,49735609985539,0), (1117085580,53395786036832,0),
  (1125007380,10697244275957,1), (1143310021,59915530211014,0), (1164300480,5092378259207,0), (1172815081,51373395509914,1), (1185976080,117269421487457,0), (1193630580,124366492093082,0),
  (1198466161,79322508776989,0), (1201552380,81667950332207,1), (1205208720,37950457563257,1), (1212863220,45047528168882,1), (1218742081,10428757400539,0), (1235164021,104135739369139,0),
  (1274865361,34831935024364,1), (1281091021,63191101259764,1), (1285591381,50317933727539,1), (1285751880,33626241617207,1), (1287632581,12066542924914,1), (1297062720,123115304830757,1),
  (1303033921,61844477606389,0), (1310596081,54648966558664,0), (1320792361,119996782291864,0), (1331518381,9373295618164,0), (1335625200,26621372270732,1), (1343279700,33718442876357,0),
  (1343755861,36469720548739,1), (1346720580,14088933451832,1), (1354375080,21186004057457,0), (1358298720,53782384298882,0), (1365953220,60879454904507,1), (1370155500,2588386168607,1),
  (1372945021,107411310417889,0), (1373607720,67976525510132,1), (1375564680,74862041597582,0), (1394887921,106064686764514,0), (1402450081,98869175716789,0), (1412646361,38107506073114,0),
  (1423372381,53593504776289,1), (1427479200,111786219538232,1), (1430920080,92156710113707,1), (1441835521,109049095942264,0), (1446496380,56555238958457,1), (1446700500,73559092224857,0),
  (1450152720,12837746189507,0), (1452109680,19723262276957,0), (1454355000,80656162830482,1), (1458573361,123272353340614,0), (1472351461,22712322143989,0), (1509705421,66757834179514,0),
  (1511558820,83784188756507,1), (1515119580,44115001398707,1), (1523041380,1416459637832,1), (1536309180,97791038938832,0), (1541241961,24350107668364,0), (1555632421,25813196070139,0),
  (1565260200,113424005062607,0), (1579616521,112324666991014,1), (1580449320,21548338830257,0), (1580569200,1508660896982,1), (1587168961,109514954935864,0), (1595758320,35742480041507,0),
  (1610132461,25987893192739,0), (1612854180,42652259618207,1), (1615099500,103585160171732,1), (1630043881,58506861349414,1), (1631565061,65731488584239,1), (1649459700,65382296347607,0),
  (1654528561,108313912217989,1), (1656994320,92519044886507,0), (1657114200,72479366953232,0), (1666338480,30187758569207,0), (1668209580,59946928134332,0), (1672303320,106713186097757,1),
  (1675970881,17562223240039,0), (1677492061,24786850474864,0), (1689399180,113622965674457,0), (1700455561,67369274108614,1), (1723419061,109951697742364,0), (1726004700,10243517026982,0),
  (1726626661,49842369338239,1), (1742883480,101158464625457,0), (1749079861,7405526639989,1), (1749590161,92424792971989,0), (1756332720,44501599660757,0), (1758289680,51387115748207,1),
  (1768189500,119417086907357,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 33175576142827, [
  (14955959,103617793045826,0), (19806239,25186757287751,1), (22950540,97660535982127,1), (60882959,70862082558326,0), (63957600,123168857771077,0), (67006559,49680056443076,0),
  (83846459,54484227314576,0), (95840939,35413818006626,1), (115382999,33673432584851,1), (131134140,21812868586627,0), (134623739,69406966445876,1), (160731540,27235758434002,0),
  (166028940,4599656070127,0), (172638659,125673304774076,0), (173003040,12400367864002,1), (202065840,119606862008752,1), (220388159,65595172284701,0), (243351659,49217317040951,1),
  (248639220,122486938182727,0), (253047359,120770346839201,0), (266315159,32839461797201,0), (268915140,77497576415377,1), (276010859,104392491595451,1), (283203540,62721111462127,1),
  (288500940,40085009098252,1), (291878640,44741865927877,1), (295475040,47885720892127,0), (345806688,75378619066687,0), (362483100,75673077564202,1), (364409399,13000939743851,0),
  (371402939,91098525835376,0), (386420220,52062160634602,0), (388495559,72609053784326,0), (408022920,14708518934227,1), (413908499,72980285169851,1), (423331920,34907873734852,1),
  (426281940,95769716927002,1), (433256040,103570428720877,1), (449245440,63014006439502,1), (456219540,70814718233377,1), (506551188,18056125713562,1), (541877159,88524169625951,0),
  (558778500,76849856792827,1), (564062940,25344939378877,0), (566420040,121135461831502,1), (574536359,17589858803576,1), (581742000,44094146305327,0), (594000540,389940685252,1),
  (595167059,51317841967451,0), (607754340,87397080029377,1), (617007899,85063502816351,1), (622736100,40733653044202,0), (623063340,107596434830002,1), (631364220,123032866690852,0),
  (639820739,87422607214001,1), (646673220,17122736114602,0), (657933959,23366302351451,0), (662934899,52307792328851,1), (666506999,18933362865476,1), (674603640,45287794436002,0),
  (680897459,6988447107701,1), (685747739,54666896726501,1), (685898399,35929937085101,0), (704201040,50710684283377,1), (708711239,38289041482751,0), (709498440,28074581919502,0),
  (716472540,35875293713377,0), (731825399,3174226597601,1), (735397499,95909282511101,0), (745208100,76219006072327,1), (746726159,94555379810951,0), (768171600,43463295584827,0),
  (768498840,110326077370627,0), (769145220,52608089142727,0), (794475659,34477247321576,0), (806056920,35453802242977,1), (812384640,100972502264752,0), (826673040,86196037311502,1),
  (835348140,68216791777252,1), (838944540,71360646741502,1), (840402659,1721536834076,0), (841995000,9154721785327,0), (863366159,111453166967201,1), (873061859,56896711388576,0),
  (882989100,5794228524202,0), (896025359,40518856144826,0), (906279840,39901299822502,1), (909293159,78697456479701,1), (916656059,74246839308701,0), (929889720,75537086483977,0),
  (938496899,107992500157601,1), (945490439,59980600872251,1), (961309739,110351604555251,1), (962583059,41491128821201,0), (969751440,119244642776377,0), (976725540,935869193377,0),
  (979776000,64839429614077,1), (984273239,93973749311501,1), (1034604887,10981595813156,0), (1043733600,28723225865452,0), (1052361720,111022439512102,0), (1067670720,5112308935852,1),
  (1068215159,117484377152201,1), (1079733359,35605499571701,1), (1091178659,101106521908451,1), (1092223440,28620510427627,1), (1095601140,33277367257252,1), (1114142159,84728666664701,1),
  (1125211500,67569072154702,0), (1130495940,16064154740752,1), (1148623859,112581419217326,0), (1161891659,24650534175326,1), (1166532840,4961875302502,1), (1171587359,96203563973576,0),
  (1175125439,22311533811626,0), (1189169100,31452868406077,1), (1209057959,8626232632076,0), (1224720000,9700650293452,1), (1227054420,23443375064227,0), (1233382140,88962075086002,1),
  (1236871739,39926827007126,1), (1238145059,97175836649951,0), (1240594499,113924923279226,0), (1244015939,99287453457251,0), (1254984959,101980007521451,1), (1259835239,23548971763376,1),
  (1259942040,59350219562752,0), (1261108559,80797981406201,1), (1270634040,41429899645252,1), (1284072059,64420126162451,1), (1289942939,66531742969751,1), (1305912899,98165787011351,1),
  (1320813659,63437454847826,1), (1328725739,100524891409001,1), (1349526420,58928728092352,0), (1351839899,65410076523851,0), (1366740659,30681744360326,0), (1367785440,13880440708252,1),
  (1368563159,3359322358451,0), (1370142540,109670963160877,1), (1382414040,94835572590877,0), (1401222359,58534496912951,1), (1426458600,29269154373577,1), (1426785840,96131936159377,1),
  (1447149359,25778786425451,1), (1460417159,63957386760326,1), (1461656459,80688795704576,1), (1478326140,33823295765377,0), (1493076359,119132561314826,0), (1493635140,54022650566002,0),
  (1507583459,47933085217076,1), (1507923540,39246185612752,1), (1510270920,81857725433602,1), (1516156499,43500145731101,0), (1523245500,88314355463452,0), (1530546959,31555229973326,1),
  (1542541439,12484820665376,0), (1543158540,117764569932127,0), (1559634059,120104833991201,1), (1572221340,98861578700002,1), (1576473959,124909004862701,1), (1581324239,46477969104626,0),
  (1582597559,103726978747451,1), (1587203100,52198151714827,1), (1595831220,8387879984602,1), (1604438399,11363154219476,1), (1616107140,89508003594127,0), (1642302659,86366452189076,0),
  (1651001940,72294791077627,1), (1657976040,80095502871502,0), (1688229659,53610741701576,0), (1709675100,87683504742952,0), (1710002340,28436801151877,1), (1732965840,121790576041252,1),
  (1735979159,119642094589076,1), (1749212939,117303094225376,1), (1768189500,33175576142827,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 116659842565067, [
  (14158919,44244692011921,1), (17084639,115807427205871,0), (30618000,104103486878192,0), (52285619,113743990755796,1), (61236000,91547131191317,1), (87885000,40917316956317,0),
  (98212619,72799352646421,0), (105969179,24968736287896,0), (106012919,88464901170046,0), (118503000,28360961269442,0), (121176119,115381776280171,0), (122026500,99478981367567,1),
  (127008000,73915662336317,0), (152644500,86922625680692,0), (162850500,40700678659442,1), (172935000,118135871494442,1), (178159500,97477243504442,1), (179455500,81599100598817,1),
  (190066619,117019561804546,1), (193468500,28144322972567,1), (194764500,12266180066942,1), (203553000,105579515807567,1), (225382500,125819309756942,1), (235993619,76074923695171,1),
  (239395500,72364532130692,1), (249771719,25958686649296,1), (289677179,113409154604146,1), (300631500,47251820756942,0), (318662219,27596472173671,0), (335604179,72464516494771,1),
  (364589219,112761319441171,1), (387552719,29234257698046,1), (408985319,119421647240296,0), (409374000,98239810309442,1), (424683000,28906889777567,1), (431948819,35894585497171,1),
  (434092079,120579015677521,1), (442300619,14255019298921,0), (443515500,30691989343817,0), (454912319,78477009130921,1), (463806000,61905235157567,1), (477875819,121059432764671,0),
  (479115000,118681800002567,0), (484339500,98023172012567,1), (489622439,92478082291996,0), (494424000,49348879470692,0), (499648500,28690251480692,0), (500839319,37532371021546,1),
  (516253500,69588673420067,1), (520060500,62355842815067,1), (525946079,38689739458771,1), (535549439,51533444182621,0), (548297219,75092252380546,1), (557118119,101057652090796,0),
  (560884500,3577540106942,1), (579595500,2910294152567,1), (580081619,17530590347671,1), (592693319,81752580179671,1), (603045119,60113013981421,1), (610213500,116463423842567,1),
  (625522500,47130503310692,1), (627403439,95753653340746,1), (637099139,4438011548371,1), (638620319,40807942070296,0), (639981000,86740649511317,0), (640763579,125492372250646,0),
  (648972119,19168375872046,1), (655290000,17407728979442,1), (656140500,34574147623817,1), (660062639,47020435182121,0), (669627000,54565529659442,1), (671935619,61750799505796,1),
  (686690579,84547734141271,0), (700245000,42009173972567,0), (715554000,98785738817567,1), (728953139,48658220706496,1), (730863000,29452818285692,1), (740826119,63388585030171,0),
  (754677000,5674598820692,1), (761481000,16896462598817,0), (769986000,62451163665692,1), (780313500,18681562165067,1), (785295000,119227728510692,1), (786753119,22443946920796,0),
  (794917919,104842756413796,0), (795622500,75458127010067,0), (815913000,106671372823817,0), (817881419,21315694670671,0), (831222000,37338452291942,1), (832680119,107608794188296,1),
  (834074939,100667009913871,1), (846531000,94115017136942,1), (863764679,42984377056021,1), (863808419,106480541938171,1), (864958500,45689136508817,1), (867064500,4123468615067,1),
  (880001939,59722371804496,1), (882373500,60900033460067,1), (883669500,45021890554442,0), (898978500,101798455399442,0), (912991500,48343677773192,0), (915543000,99842933706317,1),
  (916393500,117009352350692,0), (928300500,105120242618192,0), (955618679,87204586214146,1), (961470000,17953657487567,0), (977629500,91896640976942,0), (991116000,111888023012567,0),
  (992938500,22563720445067,1), (1001545679,46259948104771,1), (1051877327,109746784511401,1), (1062679619,95728349987671,0), (1070479919,111393898511296,0), (1082970000,74218955951942,0),
  (1093399679,90480157262896,1), (1108606619,54783711878296,1), (1109902500,71347776390692,0), (1122384719,4667474832421,1), (1125211500,2014855858817,0), (1140520500,58791420703817,1),
  (1154533619,13839073768921,1), (1162290179,92117942787271,1), (1168311719,89832322099921,1), (1191275219,6305260356796,0), (1200460619,99003921036421,0), (1201756500,33678709330067,0),
  (1203862500,118222526813192,0), (1214238719,48887683990546,0), (1219171500,48889606281317,0), (1221723000,100388862214442,0), (1234480500,105666171126317,1), (1237032000,31055941682567,0),
  (1249789500,36333250594442,1), (1252341000,87832506527567,1), (1258634819,55548011789671,1), (1268500500,35666004640067,0), (1282959000,75276150840692,1), (1298268000,5943230308817,0),
  (1300071179,95393513836021,1), (1314427500,79886213798192,1), (1352019719,52163255039296,1), (1364607000,83829030801317,0), (1394894639,22453652316496,1), (1396415819,58823582838421,0),
  (1398559079,17398527641896,1), (1440821639,107618499583996,1), (1446700500,59337349211942,1), (1452694619,122348863907671,0), (1465306319,60461368362796,0), (1477052939,31880017890121,0),
  (1477318500,46780993525067,0), (1486748639,66673861474621,0), (1498621619,81404225798296,1), (1500016439,74462441523871,1), (1522979939,117044865157621,0), (1544548619,40459587688921,0),
  (1555639139,68311646998996,0), (1573830000,19045514503817,1), (1598640419,81913759072546,1), (1601566139,27367008889621,1), (1603087319,63736939411546,1), (1619757000,63265723661942,1),
  (1621603919,124496182706296,1), (1628194079,64894307848771,0), (1640169000,96931314996317,0), (1670456639,29004794413996,0), (1686096000,15042038777567,0), (1687392000,125273381248817,1),
  (1690494419,24482853796,0), (1693420139,71587218047746,0), (1702701000,55940460716942,1), (1713457919,42606906487546,1), (1736421419,85189330121296,0), (1752880500,59883277720067,1),
  (1768189500,116659842565067,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 179224101432083, [
  (3973439,107165453995954,0), (5331719,49172389691779,0), (5597280,232321756442483,1), (8999280,2364537075608,1), (9155279,66865569971554,0), (9338519,75204417713779,0),
  (10221239,188849453392954,1), (14330639,125016642225829,1), (17962679,88131170327554,1), (20880839,217654259047579,1), (24532200,11092948617458,1), (30406320,174613499285933,1),
  (31767120,34989250396808,1), (38911320,195237465148433,1), (43830720,148938298609808,0), (44241239,230097385117954,0), (47302920,88542815086433,1), (48442320,165414555782183,0),
  (48777120,76237182121808,0), (52335720,169562264472308,0), (56601839,22757781646954,0), (60910920,121541160466433,1), (62069519,139138711887529,0), (67061639,188950936399579,1),
  (68611439,185536524273454,0), (74448720,223184575714808,1), (76545000,126632988482708,1), (77039280,167356263975608,1), (79962239,35200907717329,1), (82600679,166502240605054,1),
  (85621439,206160490135954,0), (93343320,89024040956558,1), (93783719,156417012176779,0), (102631439,226784455998454,1), (103549439,174962649712204,1), (110353439,183212236057204,1),
  (112988639,6428838516454,0), (113024880,233444616806108,1), (115456320,142646352199058,0), (120559439,195586615574704,0), (122700719,191477754143029,1), (124987320,112823442832808,0),
  (126342839,107316041683204,1), (126592200,20373733255583,0), (132352920,56575667999558,0), (132466320,183894283924058,1), (133492320,133447408695308,1), (133827120,44270035034933,1),
  (135097200,40997699118083,1), (135137880,48860122336733,1), (135331679,230436534778804,0), (138930120,56644414552433,0), (144600239,113571977994829,0), (147100320,166445754075308,0),
  (148705200,73996044498083,1), (150338279,238044486630304,0), (151404239,121821564339829,0), (154465920,110197979242058,0), (155940120,97892346277433,0), (156720719,232725685868029,1),
  (159498720,191217428627933,0), (160727519,20550908178154,0), (161610239,134195943857329,0), (162063839,150626369994454,0), (162970920,130821945104558,1), (164110320,207693685800308,0),
  (167269439,66948720564079,0), (167531519,28800494523154,1), (169351679,33477660791929,1), (170100000,115289807258333,0), (171475920,151445910967058,0), (173290439,21314104036579,0),
  (178605000,135913773120833,0), (183708000,148288152638333,0), (190980839,185687111960704,0), (192707280,209635393993733,1), (194636639,105423874656454,0), (196448519,63861236489404,0),
  (197331239,177506272168579,0), (197784839,193936698305704,0), (201212280,230259359856233,0), (201440639,113673461001454,0), (205072679,76787989103179,0), (206315280,4426933661858,1),
  (209011439,64624432347829,0), (210372120,229885727797433,0), (211682880,234475815099233,1), (213458519,84485202351904,1), (214976279,78208751195929,1), (220000439,130883014737829,1),
  (220187880,16892975249858,1), (222619320,164301516354683,0), (226701839,228997440271954,0), (230357639,148734202967704,0), (231124320,184925482217183,1), (231986279,98832717058429,0),
  (232169519,107171564800654,0), (233505839,237247026616954,1), (240655320,155102572850933,1), (240990120,65925199190558,1), (242260200,62652863273708,1), (249160320,175726538713433,0),
  (249179519,127795530663154,0), (249495120,86549165053058,1), (250062239,3233760630454,0), (250697279,121519079507179,0), (255721439,174193343049079,1), (256525920,119478763880183,0),
  (258156720,192248626921058,0), (263883719,124449865089904,1), (266189519,148419496525654,1), (266661720,212872592783558,0), (269710679,155159059380679,1), (270133920,152477109260183,1),
  (272731439,194817308911579,0), (275166720,233496558646058,0), (277263000,136944971413958,0), (277757280,177668246906858,0), (279432839,54724928733829,0), (283088639,212668497141454,1),
  (283671720,15913718796683,1), (285783239,46544088941704,1), (286720679,175783025243179,0), (288227880,181884702149858,1), (290659439,163619468487829,1), (294273000,178192903138958,0),
  (303428279,185453373680929,0), (305237880,223132633874858,1), (308375280,13707718299983,1), (308452439,238127637222829,1), (309810719,180134572918654,0), (310340880,235507013392358,1),
  (313742880,5549794025483,1), (315153839,98035257045079,1), (316174320,152958335130308,0), (317535120,13334086241183,1), (318845880,17924173542983,0), (321504239,89854417252954,1),
  (324679320,173582300992808,0), (325462439,20544797373454,1), (326380439,206929796799079,0), (327350880,38548139405483,1), (330827519,226790566803154,0), (333070920,66887650930808,0),
  (335819639,38395985603329,1), (339313320,156133771144058,1), (340918200,63684061566833,0), (342715320,164383357489058,0), (343390439,227553762661579,0), (344173439,43231159822204,0),
  (345531719,223444901229904,0), (346678920,99885996310808,1), (347818320,176757737006558,0), (351711720,180905445696683,1), (352829639,59019951465829,0), (356323320,197381702869058,1),
  (356658120,108204329208683,1), (358162679,24196876153804,1), (363688920,141133928035808,1), (364828320,218005668731558,1), (365319720,213903791076683,1), (367431239,145539125081704,1),
  (371540639,81706313914579,1), (373352519,40143675747529,1), (375172679,44820842016304,0), (379111439,32657285260954,0), (379323000,146225756052083,1), (379551719,26486027243029,1),
  (381782880,170541520925483,0), (387828000,166849721914583,0), (388550639,102330279777079,0), (390100439,98915867650954,0), (390834720,37568882952308,0), (392931000,179224101432083,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1, [
  (50331648,336306354311656,1), (100663296,78660889983586,0), (150994944,1788023351950291,1), (201326592,139661722504396,1), (251658240,467225664305401,1), (301989888,1380591789529681,1),
  (352321536,1488393351646111,1), (402653184,968382292988566,0), (452984832,698321508213421,0), (503316480,1412987640614551,0), (553648128,2067600183376456,0), (603979776,651910593309886,1),
  (654311424,150863934606841,0), (704643072,423290641127446,0), (754974720,1779982036908076,0), (805306368,136456414972606,1), (855638016,649184822161786,1), (905969664,422025636192616,0),
  (956301312,1341416503180846,1), (1006632960,360458557559101,1), (1056964608,961440346519381,0), (1107296256,1363202168729311,1), (1157627904,574117102119016,1), (1207959552,251533950947371,0),
  (1258291200,1325125835908876,0), (1308622848,1190940430983031,1), (1358954496,1736658740993086,0), (1409286144,490124462913541,0), (1459617792,233615191613896,0), (1509949440,1472818728531151,0),
  (1533718919,1056997683654413,1), (1557850439,1422151873905263,0), (1560157319,1813985619233288,0), (1563293639,1262728617788138,1), (1588468439,1329344027524013,1), (1588734119,441048211766663,0),
  (1590775319,1721177772852038,1), (1594857719,2137575643615913,0), (1594954919,871381990891913,0), (1645286567,526931320854803,1), (1695618215,1150432268798768,1), (1745949863,141531341406683,1),
  (1796281511,1230125064920798,1), (1846613159,966024269447738,0), (1896944807,1497262365612878,1), (1947276455,1893938283625343,0), (1997608103,902877689744258,1), (2047939751,51988839229373,1),
  (2052358679,1065253162561088,0), (2053181639,1921664327095013,1), (2078356439,1988279736830888,0), (2080255079,2124087569941838,1), (2083482119,2106138827079788,0), (2083799639,1828856480713763,1),
  (2108974439,1895471890449638,0), (2111281319,143444384370788,1), (2113594679,879637469798588,1), (2114417639,1736048634332513,0), (2141491079,1938471877179338,1), (2144212679,786829623417338,1),
  (2145981719,467034408753413,0), (2170210439,1709856197687138,1), (2175336119,1827715287936038,0), (2176696919,1251894161055038,1), (2203135319,2008882096633913,1), (2205448679,601213930654838,0),
  (2207314919,1159086314673788,1), (2236572119,1642099595173538,0), (2236889639,1364817248807513,0), (2237835719,188610869609663,0), (2288167367,1412612803415678,0), (2338499015,2045394535997768,0),
  (2388830663,655981438442558,1), (2439162311,194684127389798,1), (2489493959,1304139458359238,1), (2539825607,1259968906960628,0), (2590157255,1665925609611218,1), (2640488903,294352845567008,1),
  (2690820551,37434211892123,1), (2697202919,1818022023980663,0), (2721600119,1294880398474163,0), (2723233079,175122795935588,1), (2723641319,431148708152663,0), (2725954679,1167341793580463,0),
  (2726777639,2023752958114388,0), (2727723719,847546578916538,0), (2751952439,2090368367850263,0), (2752218119,1202072552092913,0), (2754259319,338340861771413,1), (2757078119,64366206692288,0),
  (2758341719,754738732535288,1), (2758438919,1632406331218163,0), (2784877319,245533015390163,1), (2787696119,2115419611717913,0), (2788013639,1838137265351888,1), (2788959719,661930886154038,1),
  (2789056919,1539598484836913,1), (2813454119,1016456859330413,1), (2818314119,2022611765336663,1), (2819674919,1446790638455663,1), (2844072119,923649012949163,1), (2846113319,59917322627663,1),
  (2848426679,796110408055463,0), (2876323079,1854944815436213,0), (2876731319,2110970727653288,0), (2879044679,703302561674213,1), (2880813719,383507347010288,0), (2880910919,1261174945693163,0),
  (2931242567,1696310185258553,0), (2981574215,370846359196268,0), (3031905863,2090496115412933,0), (3082237511,645435632718923,1), (3132569159,1355817224248988,1), (3182900807,522779978609753,1),
  (3233232455,1114352374022843,0), (3283564103,707981212343633,1), (3333895751,1611160658434373,1), (3338820119,444878376855413,0), (3339137639,167596030489388,0), (3340180919,2012918501381288,0),
  (3369438119,352070530474163,0), (3369755639,74788184108138,0), (3370701719,1042443056317163,0), (3395196119,1396969029493538,0), (3396829079,277211426954963,0), (3400056119,259262684092913,0),
  (3401319719,949635209935913,1), (3425814119,1304161183112288,1), (3427447079,184403580573713,1), (3427855319,440429492790788,1), (3430168679,1176622578218588,1), (3430991639,2033033742752513,1),
  (3456432119,1211353336731038,1), (3461292119,73646991330413,0), (3486784439,2006841306107138,0), (3487050119,1118545490349788,0), (3491910119,2124700396356038,1), (3492227639,1847418049990013,1),
  (3517402439,1914033459725888,1), (3519709319,162005953647038,1), (3522022679,898199039074838,0), (3522528119,2031892549974788,0), (3523791719,578403824410913,1), (3523888919,1456071423093788,1),
  (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 763988925584231, [
  (8300880,1243826115341156,0), (28991520,506870925270056,0), (30209879,825201457985578,1), (59609520,414063078888806,1), (61236000,578373232821731,1), (69536880,1058210422578656,0),
  (91854000,485565386440481,0), (100154880,965402576197406,0), (102050399,1164831035247553,1), (108115679,1445570351129578,0), (120845520,228447386126306,1), (153090000,299949693677981,0),
  (169351679,1352762504748328,0), (219683327,1599242399943043,0), (224522399,979215342485053,1), (265492080,893012456020031,1), (285077999,2126114084098678,0), (285758399,886407496103803,0),
  (336090047,1539385758448393,1), (346313999,2033306237717428,1), (346994399,793599649722553,1), (378376920,1496408807352806,0), (407549999,1940498391336178,0), (420720480,2028685867642781,0),
  (433550999,1271545327181803,0), (451338480,1935878021261531,0), (466550280,1426966932200156,1), (469466399,607983956960053,1), (482636880,792897833161781,0), (497168280,1334159085818906,1),
  (510095999,83604893501803,1), (513254880,700089986780531,0), (530021999,1754882698573678,1), (543872880,607282140399281,0), (571331999,2134658298527428,0), (589702799,820499193768928,1),
  (591257999,1662074852192428,1), (605108880,421666447636781,1), (632567999,2041850452146178,1), (635726880,328858601255531,1), (650938799,727691347387678,0), (651278880,1438722592741781,0),
  (652493999,1569267005811178,1), (666344880,236050754874281,0), (673596000,866077556603606,1), (681896880,1345914746360531,0), (693803999,1949042605764928,0), (702587520,608959556289431,1),
  (712174799,634883501006428,1), (712514880,1253106899979281,0), (732259559,944965809842728,1), (743132880,1160299053598031,1), (793464528,83980075429961,0), (796068000,494846171078606,1),
  (816616080,1366332472564406,0), (817296599,975797656713553,1), (826686000,402038324697356,0), (854731559,759350117080228,0), (868264920,11483265252806,1), (878532599,882989810332303,0),
  (895882799,356459961862678,1), (898882920,2062536670278431,1), (908470080,1087908933420656,1), (929500920,1969728823897181,1), (939768599,790181963951053,1), (941226480,450952479161531,0),
  (991558128,534731580759086,1), (1002462480,265336786399031,0), (1017674280,1900286948744531,1), (1033080480,172528940017781,1), (1051972920,1598497438372181,1), (1062240599,604566271188553,0),
  (1063698480,79721093636531,1), (1066335959,1105626503911603,1), (1109528280,1621863409600781,0), (1123476599,511758424807303,1), (1124934480,2037966652280906,0), (1127571959,1012818657530353,0),
  (1177903607,1765410674990818,1), (1193693879,1205713628148703,0), (1244025527,2101848448012168,0), (1271599679,1826082521292703,1), (1310780999,1643513282916178,0), (1311461399,403806694921303,0),
  (1361793047,2031267344269018,1), (1363861800,965278832402231,1), (1377810000,875358341241731,0), (1387824959,1690315936113478,0), (1388006399,1359727512648178,0), (1398358080,1746844642727531,0),
  (1425097800,779663139639731,0), (1428976080,1654036796346281,0), (1433933399,218191002158803,0), (1437419520,525432494546306,1), (1449060959,1597508089732228,0), (1455307679,1547658982148953,1),
  (1459594080,1561228949965031,0), (1468037520,432624648165056,1), (1469664000,596934802097981,1), (1494488999,1365089743772428,0), (1499873879,741674396242453,0), (1541860920,113571896272181,0),
  (1551448080,1282805410821281,1), (1584204480,645848956562156,1), (1603096920,2071817454916556,0), (1616960999,1179474051009928,0), (1630034280,44130021119531,0), (1660652280,2095183426145156,0),
  (1691270280,2002375579763906,1), (1741601928,146470691993336,1), (1752506280,1816759887001406,1), (1755422399,802880434360678,0), (1767912480,89001878274656,1), (1783124280,1723952040620156,0),
  (1833455928,842529539852711,1), (1860349799,2110528258468303,1), (1875658799,1015395671169553,1), (1925990447,1872551195552893,0), (1936894799,922587824788303,1), (1941670559,183941469516478,1),
  (1956979559,1232670133624603,1), (2006839800,1160175309802856,1), (2018215559,1139862287243353,0), (2026707599,214773316387303,1), (2041336080,1941741120128156,1), (2052358679,1714713105635203,1),
  (2071954080,1848933273746906,1), (2087943599,121965470006053,0), (2107347959,1671754366837228,1), (2140687559,954246594480853,1), (2154220920,401276220054056,0), (2159929800,696136077896606,0),
  (2168583959,1578946520455978,0), (2174830679,1529097412872703,0), (2181838799,551356439263303,1), (2184838920,308468373672806,1), (2194426080,1477701888221906,1), (2225724599,985078441351678,0),
  (2236066679,1436289566491453,0), (2246074920,122852680910306,0), (2263159559,768630901718353,1), (2291055959,1393330827693478,1), (2307310920,2081098239554681,0), (2334248280,53410805757656,0),
  (2358538679,1250673873728953,0), (2381195880,482801775014906,0), (2409432599,706654902207928,0), (2426102280,1918848518020781,1), (2476433928,1427218972054586,0), (2526765576,1562336705544416,0),
  (2540885879,1307802259168078,1), (2591217527,60075827624668,0), (2597417399,598703172321928,0), (2602121879,1214994412786828,1), (2652453527,1721336277849043,0), (2657972999,1745601913935553,1),
  (2658653399,505895325940678,1), (2680435800,1262263940822231,0), (2699282999,2125377513889303,1), (2711053800,1169456094440981,0), (2719208999,1652794067554303,0), (2760518999,2032569667508053,0),
  (2763677880,310297031979281,0), (2780444999,1559986221173053,1), (2830776647,1173516604047643,1), (2855531880,31873492835531,1), (2882990999,1846953974745553,1), (2916767880,1990119051479906,1),
  (2921446559,842877178823353,1), (2944226999,1754146128364303,1), (2962597799,439987023605803,1), (2982682559,750069332442103,1), (3033014207,8455023164443,0), (3043918559,657261486060853,0),
  (3044864520,2084604313751306,0), (3075482520,1991796467370056,1), (3125814168,1291658626533986,0), (3128955599,688093332931678,1), (3146305799,161563484462053,1), (3196637447,434029576643518,0),
  (3246969095,1173924906186433,1), (3288862559,286030100535853,1), (3312663599,409669793787928,0), (3314121480,1833789390242156,0), (3364453128,1722672014439086,1), (3375357480,1648173697479656,1),
  (3399550679,1816801736654578,1), (3437273880,412385662998656,1), (3444116879,1010817150748078,1), (3454539959,1773842997856603,0), (3467891880,319577816617406,0), (3498509880,226769970236156,0),
  (3514061880,1336633961722406,0), (3536379000,763988925584231,1)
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

private def list_0 : List ℕ := [1564845, 1572293, 1573005, 1573973, 1581743, 1581825, 1582455, 1583715, 1583745, 1724919, 1725173, 1732943, 1733529, 1734525, 1734623, 1742393, 1743105, 1743819, 1744073, 1752429]
private def rows_ok_0 : PLift (checkRows orbitTable list_0 [
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,10,32),(18,73,24),(8,14,149),(16,30,138),(20,110,86),(15,97,26),(5,128,42),(6,3,62),(9,167,98),(10,87,15),(19,172,140),(21,6,163),(12,82,45),(11,63,25),(17,68,127),(22,20,8),(24,184,84),(23,0,31),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,63,69),(18,151,140),(8,74,61),(16,14,129),(20,47,31),(14,10,30),(4,29,21),(3,20,13),(9,67,9),(10,88,24),(19,44,28),(21,168,150),(12,21,5),(11,27,12),(17,18,70),(22,118,110),(24,175,74),(23,0,32),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,35,72),(18,156,146),(8,52,39),(16,73,8),(20,26,7),(15,65,7),(5,40,15),(6,82,66),(9,27,138),(10,31,150),(19,157,131),(21,65,36),(12,129,119),(11,14,2),(17,38,100),(22,144,138),(24,27,124),(23,0,33),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,43,60),(18,1,150),(8,35,29),(16,160,101),(20,116,98),(14,18,0),(4,9,3),(3,19,17),(9,30,142),(10,4,120),(19,24,8),(21,95,70),(12,101,95),(11,69,59),(17,136,17),(22,169,164),(24,22,120),(23,0,34),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,45,7),(18,49,77),(8,90,103),(16,6,136),(20,109,92),(14,33,9),(4,17,24),(3,15,23),(9,43,163),(10,170,114),(19,50,35),(21,171,155),(12,40,56),(11,19,36),(17,87,145),(22,28,33),(24,176,78),(23,0,35),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,28,3),(18,53,82),(8,105,118),(16,84,29),(20,129,105),(15,30,80),(5,117,14),(6,49,77),(9,34,155),(10,171,116),(19,115,93),(21,28,11),(12,57,71),(11,125,142),(17,2,61),(22,32,36),(24,146,25),(23,0,36),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,21,13),(18,57,90),(8,69,88),(16,67,16),(20,79,57),(15,9,60),(5,125,29),(6,58,100),(9,171,121),(10,117,58),(19,166,141),(21,68,42),(12,143,161),(11,4,26),(17,116,172),(22,45,57),(24,30,128),(23,0,37),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,5,29),(18,70,96),(8,170,17),(16,44,168),(20,174,159),(15,79,29),(5,0,41),(6,96,2),(9,99,51),(10,7,134),(19,58,42),(21,142,124),(12,157,6),(11,122,145),(17,160,43),(22,86,98),(24,16,116),(23,0,38),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,73,7),(18,21,45),(8,36,65),(16,19,144),(20,39,23),(15,83,33),(5,18,64),(6,81,133),(9,114,61),(10,71,22),(19,9,161),(21,10,172),(12,117,135),(11,48,68),(17,36,103),(22,15,24),(24,186,93),(23,0,39),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,91,22),(18,79,18),(8,108,8),(16,23,107),(20,102,136),(13,8,2),(5,49,93),(6,86,134),(9,95,8),(10,53,143),(19,92,128),(21,56,93),(12,164,72),(11,147,52),(17,57,13),(22,170,30),(24,0,126),(23,0,49),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,71,42),(18,100,48),(8,87,156),(16,90,169),(20,100,134),(14,31,20),(4,32,8),(3,14,25),(9,129,39),(10,74,162),(19,80,108),(21,117,143),(12,67,137),(11,118,23),(17,58,16),(22,133,6),(24,59,169),(23,0,50),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,74,86),(18,148,129),(8,129,53),(16,115,33),(20,97,131),(14,1,35),(4,0,28),(3,6,32),(9,141,56),(10,61,158),(19,105,150),(21,18,45),(12,1,110),(11,77,171),(17,14,144),(22,4,41),(24,2,129),(23,0,51),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,87,13),(18,121,102),(8,47,146),(16,37,126),(20,36,69),(13,20,13),(5,127,91),(6,80,56),(9,2,93),(10,91,8),(19,109,153),(21,12,37),(12,66,156),(11,120,50),(17,159,121),(22,49,106),(24,86,189),(23,0,52),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,11,18),(18,112,99),(8,45,148),(16,131,48),(20,48,88),(15,49,37),(5,95,71),(6,4,107),(9,12,100),(10,125,42),(19,171,29),(21,13,38),(12,22,125),(11,172,106),(17,63,26),(22,148,25),(24,163,83),(23,0,53),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,54,76),(18,154,144),(8,100,24),(16,85,0),(20,164,11),(14,8,3),(4,18,11),(3,4,36),(9,102,25),(10,159,73),(19,87,122),(21,119,146),(12,86,14),(11,110,47),(17,134,91),(22,38,97),(24,62,172),(23,0,54),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,59,24),(18,41,64),(8,141,99),(16,111,40),(20,155,8),(14,14,13),(4,22,31),(3,34,7),(9,116,44),(10,147,68),(19,112,162),(21,21,52),(12,25,145),(11,70,18),(17,85,46),(22,81,151),(24,4,133),(23,0,55),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,31,29),(18,50,76),(8,128,80),(16,166,97),(20,120,161),(15,77,74),(5,19,48),(6,6,43),(9,74,173),(10,92,20),(19,63,85),(21,102,135),(12,133,96),(11,57,7),(17,114,72),(22,108,7),(24,69,178),(23,0,56),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,64,88),(18,28,43),(8,133,94),(16,11,119),(20,32,68),(13,5,4),(5,79,116),(6,34,75),(9,45,150),(10,45,151),(19,102,148),(21,60,105),(12,31,158),(11,128,94),(17,27,166),(22,167,51),(24,5,134),(23,0,57),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,39,18),(18,54,86),(8,113,70),(16,79,2),(20,29,65),(14,24,22),(4,1,16),(3,33,8),(9,76,3),(10,60,167),(19,89,133),(21,120,152),(12,105,64),(11,102,64),(17,28,169),(22,128,23),(24,64,174),(23,0,58),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,57,82),(18,83,132),(8,77,59),(16,25,140),(20,153,9),(13,14,18),(5,16,112),(6,31,125),(9,124,57),(10,81,13),(19,124,0),(21,14,51),(12,103,88),(11,104,92),(17,131,96),(22,44,127),(24,91,3),(23,0,59),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_1 : List ℕ := [1753269, 1753815, 1761293, 1762875, 1763295, 1771455, 1772169, 1772745, 1781775, 1781873, 1782165, 1923945, 1931475, 1931979, 1932105, 1932819, 1933073, 1933365, 1940843, 1940925]
private def rows_ok_1 : PLift (checkRows orbitTable list_1 [
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,46,29),(18,89,141),(8,143,132),(16,3,122),(20,90,132),(13,21,22),(5,27,126),(6,7,105),(9,18,128),(10,128,59),(19,104,159),(21,61,110),(12,51,36),(11,123,109),(17,101,64),(22,73,158),(24,7,139),(23,0,60),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,1,82),(18,113,16),(8,73,57),(16,142,77),(20,87,130),(15,93,102),(5,110,81),(6,16,110),(9,153,85),(10,66,5),(19,137,10),(21,165,26),(12,167,149),(11,161,150),(17,52,23),(22,48,134),(24,55,171),(23,0,61),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,26,90),(18,153,93),(8,165,0),(16,102,43),(20,82,124),(14,11,17),(4,30,36),(3,21,26),(9,60,11),(10,135,75),(19,127,6),(21,23,62),(12,69,76),(11,53,61),(17,51,25),(22,76,2),(24,11,142),(23,0,62),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,59,24),(18,122,64),(8,92,104),(16,120,60),(20,40,83),(15,84,104),(5,70,99),(6,59,88),(9,103,50),(10,12,138),(19,14,46),(21,16,57),(12,83,99),(11,154,163),(17,109,81),(22,47,150),(24,166,100),(23,0,63),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,53,90),(18,127,68),(8,127,140),(16,110,54),(20,13,46),(15,39,55),(5,74,106),(6,108,14),(9,133,82),(10,39,161),(19,75,117),(21,34,88),(12,138,151),(11,82,93),(17,4,156),(22,61,163),(24,24,153),(23,0,64),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,80,38),(18,61,33),(8,163,25),(16,155,109),(20,107,156),(15,10,36),(5,130,80),(6,63,18),(9,168,122),(10,164,118),(19,70,106),(21,106,144),(12,20,59),(11,32,73),(17,153,132),(22,17,122),(24,75,183),(23,0,65),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,16,3),(18,36,3),(8,169,34),(16,171,130),(20,19,63),(13,15,23),(5,50,10),(6,89,50),(9,137,92),(10,112,65),(19,121,2),(21,69,115),(12,97,130),(11,108,148),(17,66,42),(22,70,9),(24,12,145),(23,0,66),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,36,32),(18,27,155),(8,139,3),(16,104,58),(20,66,111),(15,85,6),(5,22,118),(6,85,52),(9,111,62),(10,123,72),(19,79,129),(21,35,94),(12,154,27),(11,72,107),(17,79,55),(22,154,82),(24,26,157),(23,0,67),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,26,90),(18,84,93),(8,115,7),(16,108,71),(20,158,18),(15,70,3),(5,98,120),(6,5,26),(9,52,15),(10,2,141),(19,20,61),(21,22,72),(12,118,9),(11,139,30),(17,75,59),(22,42,1),(24,168,106),(23,0,68),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,70,60),(18,117,133),(8,162,58),(16,57,24),(20,72,121),(14,16,32),(4,20,23),(3,5,11),(9,146,110),(10,35,1),(19,107,173),(21,126,166),(12,3,77),(11,75,141),(17,139,129),(22,124,68),(24,71,182),(23,0,69),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,49,88),(18,123,139),(8,114,4),(16,124,94),(20,73,122),(15,23,57),(5,86,104),(6,72,91),(9,68,33),(10,139,103),(19,151,30),(21,167,32),(12,54,120),(11,140,35),(17,95,77),(22,136,80),(24,63,179),(23,0,70),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,68,18),(18,119,55),(8,5,134),(16,34,135),(20,44,149),(15,1,64),(5,103,135),(6,68,84),(9,35,134),(10,14,119),(19,169,71),(21,71,159),(12,127,84),(11,121,78),(17,3,54),(22,121,94),(24,66,9),(23,0,80),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,4,47),(18,46,12),(8,86,55),(16,93,21),(20,12,108),(15,101,63),(5,17,90),(6,128,74),(9,105,37),(10,17,127),(19,103,41),(21,96,4),(12,90,62),(11,20,167),(17,39,98),(22,46,35),(24,193,159),(23,0,81),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,35,72),(18,23,146),(8,153,136),(16,116,45),(20,119,35),(13,1,24),(5,73,21),(6,60,1),(9,148,80),(10,46,155),(19,43,135),(21,39,145),(12,124,102),(11,133,113),(17,94,149),(22,101,89),(24,122,80),(23,0,82),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,89,56),(18,52,22),(8,46,19),(16,78,5),(20,150,61),(15,78,50),(5,23,101),(6,10,90),(9,66,1),(10,140,70),(19,155,69),(21,130,33),(12,173,147),(11,85,56),(17,151,31),(22,71,53),(24,107,56),(23,0,83),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,27,22),(18,30,152),(8,54,32),(16,100,35),(20,56,166),(13,6,27),(5,85,33),(6,38,119),(9,38,151),(10,90,26),(19,38,114),(21,103,8),(12,81,55),(11,155,132),(17,62,124),(22,126,113),(24,45,187),(23,0,84),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,2,42),(18,56,32),(8,30,11),(16,162,98),(20,52,162),(14,25,12),(4,2,27),(3,35,24),(9,71,7),(10,110,44),(19,23,100),(21,147,63),(12,141,123),(11,126,103),(17,65,125),(22,91,78),(24,102,51),(23,0,85),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,78,72),(18,65,37),(8,150,135),(16,50,163),(20,53,163),(15,46,14),(5,35,124),(6,46,130),(9,169,104),(10,30,145),(19,53,142),(21,15,118),(12,19,169),(11,17,170),(17,22,74),(22,104,93),(24,90,36),(23,0,86),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,6,86),(18,101,103),(8,79,81),(16,10,133),(20,43,157),(14,36,27),(4,10,12),(3,28,31),(9,83,28),(10,97,40),(19,47,139),(21,49,154),(12,92,94),(11,89,91),(17,21,80),(22,129,131),(24,48,190),(23,0,87),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,84,82),(18,104,105),(8,98,101),(16,89,28),(20,64,171),(15,43,18),(5,94,100),(6,102,104),(9,78,24),(10,98,41),(19,111,49),(21,98,7),(12,107,109),(11,9,11),(17,117,170),(22,139,141),(24,1,162),(23,0,88),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_2 : List ℕ := [1941555, 1942425, 1942815, 1942845, 1951005, 1951875, 1951973, 1952265, 1952295, 1959825, 1961325, 1961745, 1969275, 1969905, 1970619, 1979229, 1979355, 1980069, 1980615, 1980645]
private def rows_ok_2 : PLift (checkRows orbitTable list_2 [
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,75,88),(18,107,110),(8,66,68),(16,72,13),(20,22,125),(15,22,0),(5,102,111),(6,114,122),(9,42,158),(10,47,166),(19,164,72),(21,132,40),(12,23,26),(11,74,80),(17,47,108),(22,159,162),(24,108,60),(23,0,89),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,39,18),(18,75,86),(8,168,1),(16,32,148),(20,15,112),(15,40,16),(5,133,11),(6,87,103),(9,123,65),(10,157,101),(19,78,21),(21,41,148),(12,108,113),(11,5,13),(17,71,138),(22,102,107),(24,188,156),(23,0,90),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,62,13),(18,115,128),(8,164,171),(16,47,165),(20,113,33),(15,94,67),(5,115,134),(6,19,32),(9,143,87),(10,115,54),(19,57,152),(21,17,123),(12,37,44),(11,8,16),(17,93,152),(22,19,21),(24,92,41),(23,0,91),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,33,86),(18,80,91),(8,31,37),(16,22,143),(20,169,84),(15,99,71),(5,1,13),(6,9,25),(9,156,101),(10,3,126),(19,4,82),(21,74,169),(12,162,170),(11,105,114),(17,148,33),(22,116,120),(24,68,15),(23,0,92),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,61,29),(18,2,44),(8,76,107),(16,64,18),(20,77,4),(15,66,56),(5,47,123),(6,93,27),(9,16,139),(10,130,78),(19,167,76),(21,134,48),(12,42,78),(11,67,97),(17,123,7),(22,65,79),(24,109,65),(23,0,93),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,23,51),(18,126,8),(8,9,40),(16,27,154),(20,67,175),(15,86,69),(5,77,20),(6,64,0),(9,97,53),(10,56,11),(19,81,27),(21,43,153),(12,122,152),(11,173,37),(17,146,35),(22,18,31),(24,191,161),(23,0,94),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,68,18),(18,5,55),(8,63,96),(16,153,105),(20,172,93),(14,19,15),(4,13,33),(3,22,3),(9,21,149),(10,95,51),(19,32,119),(21,151,76),(12,8,43),(11,111,144),(17,34,102),(22,87,103),(24,105,58),(23,0,95),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,44,47),(18,10,63),(8,6,38),(16,42,170),(20,173,94),(15,34,21),(5,61,8),(6,121,73),(9,117,70),(10,21,152),(19,60,165),(21,20,128),(12,60,98),(11,1,41),(17,165,53),(22,100,119),(24,97,49),(23,0,96),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,19,24),(18,131,13),(8,43,84),(16,17,145),(20,37,145),(15,41,27),(5,83,28),(6,113,65),(9,131,84),(10,84,38),(19,13,90),(21,75,173),(12,10,46),(11,100,129),(17,44,112),(22,26,37),(24,70,18),(23,0,97),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,52,56),(18,58,134),(8,124,2),(16,74,39),(20,3,103),(15,31,25),(5,129,122),(6,51,47),(9,26,159),(10,85,48),(19,126,62),(21,101,19),(12,139,24),(11,169,54),(17,83,150),(22,135,166),(24,6,167),(23,0,98),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,6,86),(18,25,103),(8,22,89),(16,20,158),(20,127,42),(15,28,24),(5,25,31),(6,35,44),(9,72,32),(10,144,107),(19,88,34),(21,46,156),(12,140,28),(11,164,55),(17,41,115),(22,99,130),(24,192,164),(23,0,99),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,0,60),(18,29,106),(8,64,123),(16,9,151),(20,95,20),(15,88,82),(5,30,36),(6,92,99),(9,106,64),(10,168,132),(19,16,96),(21,77,1),(12,29,100),(11,95,152),(17,122,10),(22,112,145),(24,73,21),(23,0,100),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,34,88),(18,109,74),(8,138,41),(16,69,41),(20,45,168),(15,75,81),(5,69,131),(6,23,78),(9,170,144),(10,169,137),(19,136,66),(21,104,24),(12,155,74),(11,162,79),(17,157,49),(22,39,85),(24,8,170),(23,0,101),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,28,3),(18,116,82),(8,105,12),(16,56,29),(20,10,117),(15,58,61),(5,78,6),(6,39,101),(9,135,108),(10,113,83),(19,3,91),(21,137,58),(12,87,165),(11,49,130),(17,89,163),(22,58,105),(24,111,72),(23,0,102),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,58,66),(18,94,47),(8,112,18),(16,82,49),(20,101,30),(13,29,0),(5,5,67),(6,70,131),(9,107,77),(10,62,33),(19,52,156),(21,107,27),(12,146,70),(11,124,40),(17,1,76),(22,117,165),(24,54,10),(23,0,103),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,52,56),(18,142,134),(8,49,161),(16,95,68),(20,34,154),(13,9,12),(5,75,66),(6,61,54),(9,14,165),(10,102,80),(19,65,7),(21,50,164),(12,48,153),(11,101,39),(17,105,5),(22,11,56),(24,132,101),(23,0,104),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,12,38),(18,11,4),(8,116,50),(16,52,36),(20,60,1),(15,2,15),(5,26,12),(6,12,135),(9,112,90),(10,19,172),(19,11,98),(21,138,64),(12,106,39),(11,44,153),(17,162,60),(22,152,29),(24,114,76),(23,0,105),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,41,3),(18,145,143),(8,126,67),(16,76,53),(20,165,91),(13,11,17),(5,87,82),(6,40,33),(9,81,58),(10,148,129),(19,56,168),(21,109,30),(12,172,115),(11,116,60),(17,73,154),(22,27,83),(24,57,13),(23,0,106),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,89,56),(18,26,22),(8,46,160),(16,31,5),(20,160,89),(15,68,90),(5,37,34),(6,48,45),(9,36,20),(10,89,67),(19,67,17),(21,25,141),(12,116,61),(11,156,98),(17,32,111),(22,13,64),(24,103,61),(23,0,107),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,67,32),(18,138,136),(8,91,27),(16,1,161),(20,25,142),(15,72,92),(5,55,52),(6,37,36),(9,55,31),(10,154,136),(19,22,116),(21,80,9),(12,73,12),(11,83,15),(17,86,164),(22,109,171),(24,77,28),(23,0,108),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_3 : List ℕ := [2121975, 2122073, 2122395, 2131425, 2131523, 2131815, 2139375, 2139879, 2140875, 2141265, 2148825, 2149329, 2149455, 2150169, 2150423, 2158275, 2159775, 2167643, 2167725, 2169225]
private def rows_ok_3 : PLift (checkRows orbitTable list_3 [
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,20,7),(18,14,97),(8,85,82),(16,121,59),(20,170,146),(15,100,38),(5,54,51),(6,115,109),(9,147,86),(10,124,57),(19,12,160),(21,79,54),(12,128,126),(11,43,42),(17,40,15),(22,160,67),(24,29,17),(23,0,118),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,63,69),(18,60,140),(8,131,130),(16,70,7),(20,85,62),(14,26,5),(4,5,4),(3,0,37),(9,63,10),(10,156,96),(19,94,77),(21,174,157),(12,16,15),(11,151,149),(17,107,78),(22,50,143),(24,131,121),(23,0,119),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,15,76),(18,17,98),(8,117,119),(16,114,51),(20,138,114),(15,51,98),(5,59,60),(6,41,42),(9,4,119),(10,146,86),(19,74,64),(21,108,85),(12,17,18),(11,134,135),(17,119,88),(22,173,77),(24,104,89),(23,0,120),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,2,42),(18,78,32),(8,97,121),(16,117,61),(20,38,21),(15,42,96),(5,2,63),(6,94,20),(9,118,69),(10,28,153),(19,15,170),(21,81,59),(12,142,171),(11,33,62),(17,118,90),(22,66,172),(24,32,20),(23,0,121),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,45,7),(18,111,77),(8,142,166),(16,63,15),(20,143,126),(14,6,23),(4,26,7),(3,29,9),(9,40,164),(10,55,9),(19,101,84),(21,0,160),(12,34,65),(11,143,165),(17,0,155),(22,142,62),(24,136,123),(23,0,122),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,25,38),(18,118,85),(8,95,120),(16,134,86),(20,144,128),(15,95,44),(5,119,45),(6,21,79),(9,136,89),(10,163,111),(19,143,123),(21,44,29),(12,85,112),(11,38,66),(17,137,110),(22,157,75),(24,125,117),(23,0,123),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,30,47),(18,0,149),(8,28,83),(16,164,123),(20,152,137),(15,91,48),(5,46,32),(6,76,57),(9,48,5),(10,52,6),(19,45,37),(21,127,112),(12,163,41),(11,29,84),(17,48,29),(22,14,125),(24,42,31),(23,0,124),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,65,72),(18,135,124),(8,110,155),(16,12,147),(20,76,59),(13,28,19),(5,105,89),(6,8,126),(9,88,47),(10,77,34),(19,138,120),(21,82,66),(12,33,89),(11,146,21),(17,104,82),(22,55,5),(24,158,151),(23,0,125),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,83,76),(18,130,120),(8,109,157),(16,113,65),(20,96,81),(15,89,47),(5,84,68),(6,69,55),(9,91,54),(10,109,64),(19,18,5),(21,83,67),(12,166,47),(11,24,86),(17,11,168),(22,156,90),(24,34,23),(23,0,126),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,9,72),(18,15,7),(8,106,152),(16,127,91),(20,16,6),(15,35,103),(5,65,58),(6,124,112),(9,113,73),(10,63,27),(19,149,134),(21,47,31),(12,104,150),(11,28,90),(17,30,8),(22,59,10),(24,127,119),(23,0,127),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,17,82),(18,62,92),(8,42,122),(16,159,125),(20,24,14),(15,32,105),(5,132,39),(6,53,97),(9,22,162),(10,133,100),(19,51,40),(21,129,116),(12,11,93),(11,22,99),(17,126,106),(22,95,40),(24,46,35),(23,0,128),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,48,13),(18,34,59),(8,125,23),(16,4,152),(20,135,123),(13,10,3),(5,53,97),(6,111,29),(9,59,29),(10,160,131),(19,144,132),(21,86,73),(12,53,131),(11,138,45),(17,173,161),(22,147,96),(24,160,154),(23,0,129),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,8,88),(18,66,95),(8,10,93),(16,146,118),(20,167,151),(15,11,87),(5,3,44),(6,71,106),(9,157,125),(10,79,49),(19,73,68),(21,158,149),(12,111,7),(11,87,159),(17,56,37),(22,114,63),(24,144,138),(23,0,130),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,37,56),(18,39,71),(8,16,102),(16,167,141),(20,74,58),(13,16,7),(5,62,113),(6,98,11),(9,127,96),(10,29,173),(19,130,113),(21,136,122),(12,0,91),(11,157,65),(17,143,133),(22,0,123),(24,87,82),(23,0,131),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,15,76),(18,72,98),(8,167,78),(16,55,26),(20,70,55),(14,2,29),(4,34,15),(3,16,27),(9,160,130),(10,50,16),(19,110,99),(21,3,170),(12,79,148),(11,127,34),(17,147,135),(22,137,88),(24,140,130),(23,0,132),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,91,22),(18,114,18),(8,60,158),(16,156,132),(20,78,71),(15,76,54),(5,76,43),(6,24,129),(9,166,145),(10,37,10),(19,55,48),(21,131,121),(12,30,134),(11,10,115),(17,19,6),(22,12,149),(24,50,39),(23,0,133),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,50,51),(18,87,147),(8,137,71),(16,103,80),(20,27,17),(15,73,53),(5,108,88),(6,13,123),(9,41,19),(10,94,69),(19,25,19),(21,87,78),(12,32,136),(11,6,117),(17,158,142),(22,153,115),(24,38,33),(23,0,134),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,0,60),(18,6,106),(8,56,13),(16,81,62),(20,118,115),(14,28,21),(4,25,35),(3,2,10),(9,152,132),(10,121,105),(19,154,147),(21,99,91),(12,35,160),(11,81,31),(17,171,167),(22,84,60),(24,94,88),(23,0,135),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,79,56),(18,9,108),(8,75,26),(16,149,139),(20,140,133),(15,20,5),(5,24,57),(6,132,30),(9,140,126),(10,122,106),(19,59,54),(21,133,125),(12,50,4),(11,3,136),(17,92,84),(22,92,72),(24,52,47),(23,0,136),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,33,86),(18,137,91),(8,145,111),(16,99,87),(20,80,75),(15,17,4),(5,56,96),(6,117,28),(9,13,172),(10,0,165),(19,31,26),(21,89,84),(12,52,13),(11,0,137),(17,50,45),(22,54,34),(24,40,37),(23,0,137),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_4 : List ℕ := [2169323, 2177093, 2177805, 2178519, 2178675, 2179065, 2179095]
private def rows_ok_4 : PLift (checkRows orbitTable list_4 [
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,77,51),(18,19,125),(8,20,154),(16,46,38),(20,5,2),(14,37,34),(4,6,19),(3,1,12),(9,109,94),(10,32,23),(19,125,118),(21,5,2),(12,114,80),(11,112,76),(17,120,113),(22,132,111),(24,143,141),(23,0,138),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,81,90),(18,69,40),(8,72,51),(16,75,66),(20,0,176),(14,7,4),(4,14,37),(3,30,18),(9,120,115),(10,25,18),(19,163,158),(21,100,97),(12,58,38),(11,71,51),(17,69,67),(22,3,168),(24,98,95),(23,0,139),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,55,3),(18,81,51),(8,48,33),(16,137,128),(20,148,147),(15,52,45),(5,109,72),(6,118,83),(9,79,75),(10,149,142),(19,86,83),(21,162,161),(12,159,144),(11,58,46),(17,99,97),(22,22,16),(24,148,147),(23,0,140),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,85,66),(18,42,31),(8,62,44),(16,157,150),(20,54,51),(13,26,25),(5,38,9),(6,17,116),(9,49,46),(10,99,93),(19,146,145),(21,140,139),(12,68,49),(11,131,119),(17,12,9),(22,74,69),(24,99,96),(23,0,141),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,19,24),(18,35,13),(8,159,147),(16,96,92),(20,141,139),(15,62,59),(5,4,107),(6,95,67),(9,161,154),(10,82,76),(19,36,33),(21,92,90),(12,75,63),(11,166,158),(17,130,128),(22,146,140),(24,44,43),(23,0,142),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,40,22),(18,88,67),(8,151,144),(16,112,106),(20,50,49),(15,12,8),(5,121,92),(6,22,127),(9,6,0),(10,43,36),(19,1,174),(21,55,53),(12,2,168),(11,168,160),(17,141,140),(22,52,43),(24,137,135),(23,0,143),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,14,90),(18,38,20),(8,21,15),(16,88,83),(20,106,104),(15,19,13),(5,7,114),(6,15,120),(9,23,17),(10,108,104),(19,97,95),(21,114,113),(12,132,121),(11,96,88),(17,24,20),(22,161,155),(24,113,112),(23,0,144),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rows_ok_0.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_1.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_2.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_3.down) (checkRows_sound orbitTable_ok rows_ok_4.down))))

end A249609CertH2

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 :=
  A249609CertH2.all_rows
