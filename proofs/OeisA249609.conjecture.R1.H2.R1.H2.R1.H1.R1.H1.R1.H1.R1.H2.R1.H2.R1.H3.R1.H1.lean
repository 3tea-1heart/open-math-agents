import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Tactic

/-!
# Shared-orbit binary long-division parity certificate for `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1`

Verifies all 87 column-22 residue rows in `H1` via folded `2^22`-bit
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
private def orb3 : Orbit := (359286283125, 112572163859, [
  (283500,310101851984,0), (2476861,278017178518,1), (3610861,61823267893,0), (4819500,237000313859,1), (5103000,75243718859,0), (5607961,281888276518,1),
  (6476400,337545171734,0), (11340000,109461460109,1), (15246961,61028310268,1), (17514961,347213055268,1), (17785861,54046508518,1), (17860500,341208889484,1),
  (22396500,268107351359,1), (27424861,192472825393,0), (28917000,140568497609,1), (30826861,262463659768,0), (30839461,232117016518,1), (30857400,79356760484,1),
  (41599861,184696066018,1), (41630400,40472963609,0), (41883361,220469159143,0), (43017361,4275248518,1), (44151361,147367621018,1), (46210500,333432130109,0),
  (46494000,171675535109,0), (48434400,110463797984,0), (52731000,205893276359,0), (53790361,285793937893,0), (54653461,3480290893,1), (54671400,144681539234,1),
  (54924361,69600027268,1), (56058361,212692399768,0), (58055461,73471125268,0), (58968000,240111017609,1), (59490900,269109689234,1), (65488500,112572163859,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 252392858603, [
  (5595361,5880429556,1), (5953500,350380026728,1), (7396200,141064227728,0), (10489500,253948210478,1), (10514700,209499710228,0), (12399361,75871263931,1),
  (15025500,157516394228,0), (16166761,318886353556,0), (16468200,307486878353,0), (20702761,126022721056,1), (21187861,330948971431,1), (22138200,7303966478,0),
  (23455861,234517155181,0), (26674200,270158433353,1), (29491261,21814145431,0), (31185000,218175117353,1), (33945361,237627858931,1), (34512361,33876763306,1),
  (35721000,121743301103,1), (36295261,91804979806,1), (36780361,296731230181,0), (37138500,316162285478,1), (39048361,200299413931,1), (40257000,25311484853,0),
  (47344500,278833840478,0), (47351761,250450871056,1), (50746500,26866836728,1), (51805861,106978301431,0), (51880500,182402024228,0), (57834000,280389192353,0),
  (57859200,235940692103,0), (58326361,99201542056,0), (60594361,2769725806,1), (62377261,60697942306,0), (62862361,265624192681,1), (65488500,252392858603,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 73202168078, [
  (162540,253581509528,1), (301381,41455359331,0), (396900,271353996953,0), (1192500,322305349328,1), (1417500,267621152453,1), (1549800,213909667703,0),
  (1931461,8873947006,1), (2551381,265154459956,0), (2569381,304309826206,1), (4668300,282345150203,0), (4819381,168722643706,1), (4837381,207878009956,1),
  (6085800,117477851453,1), (6350400,10054881953,1), (6386940,292914630278,0), (6588781,137403288331,1), (6862500,22122437453,0), (7034461,330831785131,0),
  (7105381,111446193706,0), (7702261,130778970631,0), (7804440,128047331528,1), (8269261,286314158131,1), (8840700,245540093453,1), (8856781,40971472081,1),
  (9468900,78490364453,1), (9974700,41788997828,0), (10621800,21046035203,1), (10652040,255136861403,0), (10886400,272909348828,1), (10922940,196482814028,1),
  (11392200,236207982203,1), (12340440,31615515278,0), (12700681,31229537956,0), (13040881,268265163706,0), (14004900,341344831328,1), (14510700,304643464703,1),
  (15025500,337611986828,1), (15188040,158705045153,1), (15377281,33194712706,0), (15458940,100050997778,1), (15667981,342196222831,0), (15934500,188545088078,0),
  (16322040,314240232653,0), (16490761,26570395006,0), (17078281,140513992081,0), (17352000,23677789328,0), (17523961,333942488881,0), (17935981,245764406581,0),
  (18010440,90718886528,1), (18161881,270092084956,0), (18502981,42013310956,1), (19693800,187468685828,1), (19791961,237510672631,1), (19913281,199617363331,1),
  (20429881,173660268706,0), (20464200,43344349703,1), (20922181,130772057956,0), (21026761,192993045631,1), (21888000,286532256203,0), (22275540,52941117653,1),
  (22546440,353573353403,0), (23190181,34340241706,0), (23294761,96561229381,0), (23963940,188706054653,1), (25394040,121376600153,1), (25458181,297194708581,0),
  (26312461,229733913256,0), (26424000,190100439953,0), (26781300,81704758328,1), (27082440,257141537153,0), (28580461,133302097006,0), (28651381,273202788706,1),
  (28992481,45124014706,0), (29030400,246468366953,0), (29536200,209767000328,0), (29930040,24944783903,1), (30402781,202728067081,0), (30848461,36870280756,0),
  (31260481,307978481581,0), (31516261,196103749381,1), (31618440,160709720903,0), (32083261,351638936881,0), (33116461,299724747631,1), (34351261,255207120631,0),
  (35721000,301838893703,0), (35853300,248127408953,1), (35883540,122931952028,1), (36117900,140704439453,0), (36619261,158775304381,0), (39689881,33407030581,1),
  (39707881,72562396831,1), (40419540,26500135778,0), (41159700,7571256578,1), (41674500,40539778703,0), (41975881,335416863706,1), (42316981,107338089706,1),
  (42572761,354749640631,0), (43727281,264942142081,1), (44225881,199829681206,1), (46643940,65833256528,0), (46852981,273760740331,0), (47004181,99665020456,0),
  (47108761,161886008131,0), (47119500,154327346828,0), (47571181,255200207956,1), (47675761,317421195631,1), (48263281,72078509581,0), (49376761,65454191881,0),
  (49461300,318118243328,1), (50179381,36517734331,1), (50231700,173993907203,0), (51880500,3211333703,1), (52107181,62336575456,1), (52394461,198626875756,1),
  (52447381,299372201206,0), (53731440,319355612153,1), (54662461,102195059506,0), (55074481,14016977206,1), (55679400,308682441953,0), (56191500,320749997453,1),
  (56548800,212354315828,1), (56579040,87158858903,0), (56983381,106508568706,1), (58060681,258310911706,1), (58267440,222923795903,0), (58752781,75189213331,1),
  (59303700,340416557828,1), (59319781,230724400831,1), (59610481,180439627831,1), (60952500,169633984328,1), (61349400,8499530078,1), (62145000,59450882453,1),
  (62370000,4766685578,0), (62701261,127668266881,0), (62803440,126491979653,0), (63839700,243984741578,1), (64864681,328301746081,1), (65488500,73202168078,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 345814390693, [
  (12420,274839981418,1), (295920,310613074543,1), (1326600,7927774318,1), (1553519,297873659084,0), (1610100,43700867443,0), (2347319,60526962959,0),
  (2949599,125672012159,0), (3878100,329885612443,0), (4236419,18320144459,1), (4367099,35461603409,0), (4519919,215849832584,1), (4936619,355629058709,1),
  (5937419,125639423834,1), (6139019,242152560959,1), (7507019,134561712209,1), (9470099,357419441534,0), (9783900,255016404568,1), (10224720,349877068543,1),
  (10756919,250067573834,1), (10773000,268046796943,1), (10917900,38822493943,0), (11290799,140949023909,1), (11457119,228090204959,1), (11623500,16079793193,1),
  (11919420,340164760168,0), (11967300,248799934693,0), (12051900,181914866443,0), (12202920,16651570168,0), (12659519,114613707209,1), (12776220,312548623543,0),
  (12943019,312143395334,1), (13041000,194945258818,1), (13101300,32606024068,0), (13185900,325007238943,0), (13336920,159743942668,0), (13687319,57416259209,1),
  (14027519,7022858459,0), (14311019,204552546584,1), (14470920,302836315168,0), (15423599,194107494659,1), (15707099,32350899659,1), (16011900,208257095818,0),
  (16919100,179016480568,1), (17145900,351349468318,1), (17277419,122528720084,0), (17694119,262307946209,0), (17811299,13410170159,0), (18094799,210939858284,0),
  (18847019,131451008459,1), (19413900,278247930193,1), (20526599,156779049659,0), (22227599,264098329034,0), (22415220,91688657293,1), (23549220,234781029793,1),
  (23716019,273259598459,1), (23931119,296525687459,1), (23958900,247239645193,0), (23999519,111503003459,1), (24214619,134769092459,0), (24331799,245157599534,1),
  (24683220,18587119168,0), (24948000,260270037568,0), (25008300,97930802818,1), (25367519,3912154709,1), (25817220,161679491668,1), (26161319,125851741709,0),
  (26444819,323381429834,1), (26763599,190996790909,0), (27216000,187168499443,1), (27276300,24829264693,1), (27511920,151967183293,0), (28750619,61667554334,0),
  (30186900,200480336443,0), (30236519,145720744709,1), (30568799,279375340784,0), (31264319,88523296709,0), (31604519,38129895959,0), (33000599,225214532159,1),
  (35388299,44517207659,0), (35456220,300105808543,1), (35671799,242046895784,1), (36590220,83911897918,1), (37150920,290393500168,1), (37217819,284497632959,0),
  (38049300,306347954068,1), (39123000,252493278193,1), (39183300,90154043443,0), (39418920,217291962043,0), (39466800,125927136568,1), (39599100,166573665568,1),
  (39804599,295205366534,1), (40257000,36299367568,0), (40552920,1098051418,1), (41091419,187853498834,0), (41374919,26096903834,1), (41508119,327632724959,1),
  (43001100,236564499943,1), (43511400,85384297693,0), (43738319,156958779209,1), (44021819,354488467334,0), (45779400,12282759568,0), (46041599,329423107784,0),
  (47611919,60314645084,0), (47813519,176827782209,0), (48028619,200093871209,1), (48097019,15071187209,1), (48429299,148725783284,1), (48557819,281386929209,0),
  (49465019,266766621584,1), (50191920,139524368293,0), (50765220,76135138543,0), (50861099,94564974659,0), (51030000,317818056943,1), (51373800,191251915318,1),
  (51458400,124366847068,0), (51899220,219227511043,0), (52431419,184742795084,1), (52459920,66422830168,0), (52592400,267459219568,0), (52743420,102195923293,1),
  (53593920,209515202668,0), (53641800,118150377193,1), (53774100,158796906193,0), (54334019,49288928459,0), (54908100,301889278693,1), (56042100,85695368068,1),
  (57381599,326312404034,1), (57686400,77607538318,1), (58820400,220699910818,1), (58951919,57203941334,1), (59085119,358739762459,1), (59202299,109841986409,0),
  (59485799,307371674534,0), (62231400,46599253318,1), (63365400,189691625818,0), (63618599,1243862159,1), (65205000,310041297568,1), (65488500,345814390693,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 244608569549, [
  (6480,494060347124,0), (6599,637543521787,0), (22680,588341333924,0), (51840,122828961599,0), (74520,466561725974,0), (74639,623794211212,0),
  (97200,810294490349,0), (158760,533344091624,1), (165359,252562825687,0), (187920,67831719299,1), (210600,411564483674,0), (226800,505845470474,1),
  (233399,238813515112,1), (255960,40333098149,0), (294840,478346849324,0), (301320,727798626899,0), (317520,822079613699,0), (324119,926279043862,0),
  (369360,700300005749,0), (385560,794580992549,0), (392159,912529733287,1), (414720,329068620224,0), (453600,767082371399,0), (482760,301569999074,1),
  (482879,541298347762,0), (521640,739583750249,1), (550919,527549037187,0), (589680,712085129099,1), (596160,961536906674,0), (618840,246572756774,0),
  (641520,590305521149,1), (641639,156317651662,1), (657720,684586507949,0), (664200,934038285524,1), (680400,1028319272324,1), (709560,562806899999,1),
  (709679,142568341087,1), (725760,657087886799,0), (732240,906539664374,1), (748440,1000820651174,1), (777600,535308278849,0), (793800,629589265649,0),
  (800399,830033869837,0), (822960,164076893324,0), (845640,507809657699,1), (868439,816284559262,0), (884520,945823408874,1), (891000,136578272174,0),
  (913680,480311036549,0), (936360,824043800924,1), (959159,445053173737,0), (975240,203360637824,1), (1004400,796545179774,0), (1020600,890826166574,1),
  (1027199,431303863162,0), (1043280,175862016674,0), (1049760,425313794249,0), (1072440,769046558624,1), (1088640,863327545424,1), (1111320,148363395524,0),
  (1117800,397815173099,1), (1117919,60072477637,0), (1179360,120864774374,0), (1185959,46323167062,0), (1253880,342817930799,0), (1276560,686550695174,1),
  (1276679,733788695812,1), (1321920,315319309649,0), (1338120,409600296449,0), (1344600,659052074024,0), (1344719,720039385237,0), (1367280,1002784838399,1),
  (1389960,287820688499,1), (1435320,975286217249,1), (1435439,348807999712,1), (1474200,354603054149,0), (1503360,947787596099,1), (1503479,335058689137,1),
  (1526040,232823446199,1), (1542240,327104432999,0), (1548720,576556210574,0), (1594199,1022524217887,0), (1639440,892790353799,0), (1662120,177826203899,1),
  (1662239,1008774907312,0), (1678320,272107190699,0), (1684800,521558968274,0), (1746360,244608569549,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 188010281687, [
  (500580,168199542662,0), (3327361,56897216524,1), (3708180,700529831537,1), (4291261,817775353774,0), (4582980,257787810662,1), (4923061,537545384524,0),
  (5103000,299995616687,0), (5773561,574873829524,1), (8811180,812515166537,0), (10808640,178838149487,1), (11945761,75872509399,1), (12067261,851104322524,1),
  (12577561,873501389524,0), (13428061,910829834524,1), (19483740,369213218987,0), (19721761,109201478149,0), (20232061,131598545149,1), (21082561,168926990149,1),
  (21301261,486485404399,1), (21568680,14619654662,1), (22443480,649736483162,0), (22963500,691944289187,1), (23566140,458801486987,0), (24586740,481198553987,1),
  (26290861,1064765231524,1), (26525880,739324751162,1), (28669140,570786821987,1), (28842361,98891717149,1), (29689740,593183888987,0), (31264380,227391791162,0),
  (31774680,238590324662,1), (32244361,248205497149,1), (35030761,781113488149,1), (36221580,952096887662,1), (36391561,840839000149,1), (36731880,963295421162,0),
  (36877680,350575659662,0), (42447240,873147226487,1), (42563761,341837680024,0), (42685261,39210643774,0), (43195561,61607710774,0), (45927000,118019447312,0),
  (47553361,920117507149,0), (51030000,230004782312,0), (51632640,1074720829487,0), (51919261,752450575024,1), (54227880,731325798662,0), (54252061,546877495774,1),
  (54592380,277385244287,0), (55612980,299782311287,0), (57994261,711122653774,0), (59185080,378172045787,1), (59573761,10547730649,0), (60307740,187237049612,0),
  (61906561,882833500774,0), (63097261,935093323774,1), (65410740,299222384612,0), (65648761,1047078658774,0), (68200261,81205144399,1), (68370480,579745648787,0),
  (68710561,103602211399,1), (68890500,621953454812,1), (69561061,140930656399,0), (70513740,411207719612,1), (71952300,689144655812,0), (72088380,45415621787,0),
  (74596140,500795987612,0), (74769361,1036768897774,0), (75616740,523193054612,1), (77045580,770120718287,1), (77215561,476886661399,1), (77701680,168599490287,1),
  (78406261,529146484399,1), (78576480,803716318787,1), (79699140,612781322612,0), (80722861,220209163399,1), (80957761,641131819399,0), (81648000,901916792312,1),
  (82294380,269386291787,1), (82423861,294866053399,0), (82537261,1018415745649,1), (83387761,1055744190649,1), (88374240,803156392112,0), (90313380,1061282589287,0),
  (92524561,70939822024,0), (92743261,388498236274,1), (93477240,915141727112,1), (95416380,95409074912,0), (95562180,560548162787,1), (97732861,966778063399,0),
  (97846261,612468906274,0), (98696761,649797351274,1), (98818261,347170315024,0), (101369761,459155650024,0), (103686361,150218329024,1), (110215080,420166546412,1),
  (111340861,486174334024,0), (113041861,560831224024,0), (113422680,952496835287,1), (114005761,243850511899,0), (114637561,1041479392024,1), (114817500,551962620437,1),
  (116440740,341216885237,0), (116678761,53208810649,1), (118015380,1053283636787,1), (118525680,1064482170287,1), (121543740,453202220237,1), (121660261,579806516899,1),
  (122292061,299576547649,0), (122982300,731139156437,1), (123142561,336904992649,0), (123247861,1008772564024,0), (123361261,654463406899,1), (124503480,733725484412,0),
  (125626140,542790488237,1), (128075580,812115218912,1), (128085300,843124491437,0), (129946561,635532552649,1), (132678000,943911292937,1), (133348561,784846332649,0),
  (134301240,733165557737,1), (137260980,1013688821912,0), (138451561,1008817002649,0), (139642261,1061076825649,1), (140833080,14219707037,0), (140842800,45228979562,0),
  (143486640,934739160737,0), (144745261,207188646274,1), (146081880,591344129912,0), (147296761,319173981274,0), (152278261,845771687524,1), (152399761,543144651274,1),
  (152910061,565541718274,0), (153760561,602870163274,0), (153979261,920428577524,0), (154951261,655129986274,1), (155641500,369986451062,0), (161347140,248828983862,0),
  (161520361,532834890274,0), (161633761,178525733149,0), (162367740,271226050862,0), (162605761,991085991274,1), (163806300,549162987062,1), (163942380,983292802412,0),
  (164306880,529352248037,0), (164922361,682148670274,1), (168219061,159594878899,0), (168899580,630139049537,1), (168909300,661148322062,0), (169174861,868790895274,0),
  (170260261,249183146899,0), (176829361,126888050899,1), (176942761,850437743149,1), (177064380,809315585537,1), (178084980,831712652537,0), (180466261,697124486899,1),
  (181802880,297382625537,0), (183187980,943697987537,0), (183708000,985905793562,1), (184310640,752762991362,0), (184483861,462844055899,1), (185447761,145863343774,1),
  (185569261,921095156899,1), (186760080,1022087722037,1), (186905880,409367960537,0), (186930061,980820668899,0), (187270380,1033286255537,1), (187416180,420566494037,0),
  (188120761,1033080491899,1), (191362500,76024946687,0), (193223761,179192312524,1), (196465500,188010281687,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 2414917280476, [
  (2230319,2746845233213,0), (6732180,1357734242026,1), (7333319,801100037588,1), (7615739,1303517206688,0), (8731800,2510726955976,1), (10304280,3160698135526,1),
  (24592680,671824065151,0), (25086899,2694665399738,0), (37180199,2513044739363,0), (41602799,395588696738,0), (42283199,567299543738,0), (44452800,1138906602226,1),
  (49756140,1947399244876,1), (50254139,2363333974313,0), (50708819,2046936889463,0), (51808799,2971251401738,1), (54122040,1995304082626,0), (55357139,417588778688,1),
  (60914819,1389023046338,0), (66017819,2676854398838,1), (71442000,2904853121101,1), (71653680,2867980912651,0), (71982540,1309393905751,0), (78400980,884285131276,1),
  (78668399,49011860363,0), (85477140,575578891126,0), (89514180,2182070735776,0), (95864699,1155222552488,1), (96034680,1161759905776,1), (97225380,1762747870276,1),
  (105390299,325597862363,0), (106070699,497308709363,1), (107703540,3171150100126,0), (110493299,1613429214863,1), (114121980,2746041325651,1), (114778739,2479363224188,0),
  (119144639,347597944313,0), (119599319,31200859463,0), (125235180,810250382026,0), (125564040,2485239923251,1), (130087739,3109280733563,0), (143095680,124340205151,0),
  (149842980,1374220971901,1), (154549199,3030976913738,1), (156919140,1065514731751,0), (159652199,1085231718113,0), (160956180,2672006576401,1), (162520139,1593434796188,0),
  (168667380,2252683710901,1), (173180819,619123868213,1), (174779640,379604554876,1), (177829139,2223352305563,0), (178605000,2022968607976,0), (178816680,1986096399526,1),
  (185563980,2400618151,0), (188772239,1751458546688,0), (188909280,2768749463026,1), (190134119,1664009257838,1), (192640140,2927270926126,0), (196465500,1337058431101,0),
  (204388380,880863357151,1), (212553299,1501443879863,0), (214326000,651148254226,1), (217656299,2789275232363,1), (226307639,1523443961813,0), (227862299,2131361389238,0),
  (232147739,2997295398563,0), (233509619,2909846109713,1), (238612619,964100914088,1), (239145480,1178246635651,0), (240918300,61047752851,0), (242353739,2339381555438,0),
  (242490780,711018932401,0), (243715619,2251932266588,0), (246221640,869540395501,1), (248818619,306187070963,1), (250258680,2476032240151,0), (257005980,492336458776,0),
  (264474299,1670310654863,0), (265624499,1960583753363,0), (269577299,2958142007363,1), (275830499,1302669910238,1), (276340799,1431453045488,0), (278211780,2572775126776,0),
  (285768000,1141084094851,0), (292194119,1552023922838,0), (292500180,83901056401,0), (296072280,1886864949901,1), (297297119,2839855275338,1), (303628500,455173917976,1),
  (312952799,970402311113,1), (313932780,1200954773026,1), (318055799,2258233663613,0), (321060899,3016623237863,0), (321489000,3002840289226,0), (322029540,1407381073876,0),
  (328221180,1945657250776,0), (334514999,3178424271488,0), (335524140,673566059251,0), (353384640,3221232430501,1), (356888819,1710980884463,0), (361084619,2769864440963,1),
  (364168980,2844028493776,0), (365132880,1174824861526,0), (366187619,824119245338,1), (369539399,2316714894113,0), (371637299,2846156672363,1), (375070500,945109758601,1),
  (376740299,900411476738,1), (379745399,1658801050988,1), (381802680,3121503268276,0), (381843299,2188242829238,1), (382993380,488914684651,1), (386946299,242497633613,1),
  (389105640,1849412076751,0), (392931000,259199581726,0), (399663180,2435593091401,0), (401662800,355009257226,1), (403235280,1004980436776,0), (415573319,353158697588,0),
  (424826640,477591723001,1), (429192540,525496560751,0), (433326899,2246724059738,1), (435424799,2776165837988,0), (435610980,100387786276,1), (436574880,1664760702151,1),
  (436574999,3066438936488,0), (442687140,3025258094251,1), (443532899,1588810216613,1), (446512500,1435045599226,0), (451883999,462779897738,0), (455244300,1530855274726,1),
  (455626199,1407189556238,1), (469154819,941081706338,0), (472295880,292940348401,0), (473350619,1999965262838,1), (474257819,2228913058838,0), (478408140,1653437740501,1),
  (479360819,283167863213,0), (490965300,159034920976,0), (497114399,2176733225363,1), (500362499,2996448102113,1), (502217399,230988029738,0), (505465499,1050702906488,0),
  (509207699,1995112564988,0), (510398280,123095923651,0), (510568499,2338534258988,1), (518495040,329522224501,0), (519413699,1337198721863,0), (522281639,1845401799938,0),
  (527384639,3133233152438,0), (531989640,2829283758001,0), (532487639,1187487956813,0), (535815000,1239071262976,0), (536026680,1202199054526,0), (536355540,2877188595751,1),
  (538045319,2158922224463,0), (542773980,2452079821276,1), (543737880,782876189026,0), (546119280,1984852118026,1), (550695899,2764656234113,0), (553887180,516288877651,0),
  (554216040,2191278418876,1), (559046999,1638625915238,0), (560407680,2729554595776,1), (561598380,96966012151,1), (572076540,1505368242001,1), (575863139,2433324808688,0),
  (578494980,1080259467526,1), (580966139,487579613063,1), (581420819,171182528213,0), (585571140,771553227376,1), (586069139,1775410965563,0), (589396500,2414917280476,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 1813977036349, [
  (5783519,876284711387,0), (7201019,1112698196387,1), (8482439,1222941537287,0), (12373020,2892780947149,1), (14288400,2441094912349,1), (16700159,2015776971062,0),
  (17026200,2898546118099,0), (30788219,1425012852887,0), (32602619,951563742137,0), (33044760,1652655939874,0), (41504519,1660182056387,0), (44203439,2006838882287,1),
  (52421159,2799674316062,1), (55298700,2730568115599,1), (55748520,2486834107774,0), (56542320,725242574149,0), (57977759,2562327619937,0), (59365019,2052130728887,1),
  (60401700,2492599278724,0), (60782519,2288544213887,0), (62766900,1797179236099,0), (66509219,2208910197887,0), (68890500,218186012599,1), (78643019,2680492886387,1),
  (81523260,1008740263624,0), (82702739,1055274605162,0), (88142159,349995112937,1), (93698759,112648416812,0), (94021020,2318856105274,1), (95086019,2836028073887,1),
  (97467419,1810429047512,0), (97784939,3182684899787,0), (100148400,1824731183599,1), (102230219,2992807542887,1), (103777200,2086652439349,1), (106002659,741943785437,1),
  (107038260,3052472627374,0), (107435160,554888586499,0), (111559259,504597089312,0), (112538160,316919749624,0), (114137100,48341587849,0), (115645439,341057024162,1),
  (120090719,151179667262,0), (121905119,2911307104637,1), (129292200,896808254974,0), (130535820,2125059261649,1), (133505939,733005696662,0), (134395200,658839418099,1),
  (136284239,2231120622662,0), (139765619,69679229012,0), (151366439,1124954369162,1), (154144739,2623069295162,1), (155516760,2408556951124,1), (155641500,2639868881974,0),
  (155811719,935077012262,0), (157512600,2875971296599,1), (157626119,461627901512,0), (160744500,2401900045099,0), (167945519,1406659700762,0), (168014520,485096244649,1),
  (173117520,247127407774,1), (175032900,3029017921099,0), (185806019,1798608373262,0), (186769919,536595861887,0), (193789260,2240578948624,0), (195305159,2701687147937,1),
  (195785100,2707993294099,1), (199289160,2738602618999,0), (200888100,2470024457224,0), (204947939,2300800386662,0), (207726239,565338764537,0), (209393219,2110923029762,1),
  (211390020,79149405274,1), (217286820,1313165582899,1), (229068119,2029422591512,0), (239387519,2974454390762,1), (246928619,2421371264012,0), (255789900,2650623029224,1),
  (257248019,132826515137,1), (264789119,2813319936512,0), (267782760,406819087999,1), (268179660,1142811595249,0), (273282660,904842758374,1), (273691019,288361702637,0),
  (292401900,789311221099,0), (292969019,916723860137,1), (294250439,1026967201037,0), (302468159,1819802634812,1), (306055260,238841085499,0), (311555160,736864755874,0),
  (311793419,46660021262,1), (312110939,1418915873537,0), (313154100,468286594099,0), (316556219,1229038516637,0), (318370619,755589405887,1), (320328659,2211751307312,1),
  (323656020,1310988090274,1), (328309200,1316753261224,1), (328759020,1073019253399,1), (329552820,2545004267899,0), (330674400,621333218599,1), (343745759,2366353283687,0),
  (347004000,1799978869474,1), (347831939,2202813218537,0), (349430760,3066470794249,1), (350610239,467351596412,1), (356049659,2995648652312,0), (356529600,62339754724,1),
  (362993519,2248105065137,1), (368055900,648885166099,0), (373158900,410916329224,1), (374049900,215386379224,0), (379152900,3210994090474,1), (380048760,1638657772999,0),
  (383235419,1614454711262,1), (385276500,1632000866974,0), (386331239,1251248941412,1), (387998219,2796833206637,1), (389812619,2323384095887,0), (401095919,2006403383762,0),
  (401413439,145082687912,1), (410407020,499094411524,1), (411431400,242938326724,0), (415510020,261125574649,1), (418956419,2398352056262,1), (423424260,1232710933624,1),
  (423719219,347154003512,1), (423821160,1968703440874,0), (425420100,1700125279099,0), (427491659,1329866794187,1), (428652000,1226054027599,1), (428924160,1730734603999,1),
  (433755000,988085190724,0), (437134439,928980032912,0), (445678200,2310623109349,1), (450908759,1484468770562,0), (452024820,67328731024,1), (454677419,3182249401262,0),
  (457773239,2819043631412,1), (461254619,657602237762,0), (466799760,826764094249,1), (467196660,1562756601499,1), (470156519,1366220552012,0), (471574019,1602634037012,1),
  (471902760,588795257374,1), (473898600,1056209602849,0), (481073159,2505712811687,0), (484400520,1898911099024,1), (486629759,2268366115562,0), (489053700,1904676269974,1),
  (493494239,369364428287,1), (495400320,2894958439774,0), (496521900,971287390474,0), (498933659,2897661484187,1), (510175260,420817254874,1), (523697400,1474777011724,1),
  (528800400,1236808174849,0), (532429200,1498729430599,0), (532879020,1254995422774,1), (542789100,2693995127224,1), (544297439,47095519787,1), (546293160,2724604452124,1),
  (547075739,1545210445787,1), (551124000,1981955038849,1), (559459019,92387366387,0), (561840419,2300364888137,0), (564936239,1937159118287,0), (567072900,1068830172349,0),
  (570375659,1231879626062,0), (572175900,830861335474,0), (579065760,2058602779249,0), (579700919,2692313560637,0), (580018439,830992864787,0), (589396500,1813977036349,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 3891853007528, [
  (3260279,7633368338839,1), (4084200,11505710258528,0), (6426000,488224654403,1), (11455319,6803826600814,0), (12079019,5958648391939,1), (13439700,162529034153,1),
  (15877919,810744756064,1), (16744439,3995860489864,1), (17805600,2342199151778,1), (20270279,12607383635089,1), (22795200,2831512851653,0), (23691179,12642430897339,0),
  (24286500,8131223768153,0), (25211639,11204812740364,1), (25373279,5692289198839,1), (26083919,992720925439,0), (26310600,7316214448028,1), (26453700,6928383754778,1),
  (29625779,13941875543839,1), (30449700,10110559626653,0), (31941000,1398105501278,1), (32791500,13105239064403,1), (33046679,13976922806089,1), (33525119,250566262189,0),
  (34020000,9775749150653,0), (34192019,4017569251939,0), (34728779,7026781107589,0), (35809200,9597367572278,1), (37969139,7929241691614,0), (38671319,11959818066439,0),
  (39062819,2087851587064,0), (39295019,11114639857564,0), (41296500,4067089318778,1), (42383279,10666304495089,0), (43375500,12444732968153,0), (43463700,2864249305403,1),
  (43774319,5044723630189,1), (44165819,9184922192689,1), (44171100,947048519903,1), (44314200,559217826653,0), (45804179,10701351757339,0), (47486279,3751210058839,0),
  (48196919,13063806827314,1), (48310200,3741393698528,0), (50056679,4938773060464,1), (50535119,5224581558439,0), (50652000,6736073136278,1), (51738779,12000796403839,1),
  (51880500,3406583222528,0), (52676100,5921063816153,0), (55889100,11225332160528,1), (59157000,11710088432528,1), (60473700,12812279897903,0), (60741119,5406557727814,1),
  (61324200,10507248419153,1), (64334639,225583854739,1), (64394100,2187182414903,0), (65244600,13894315978028,1), (66811500,4976970165653,1), (67662000,2671938686903,0),
  (70536600,13564062929903,0), (71176439,295678379239,0), (72169679,2997693920464,1), (74600100,2551134753653,0), (77017500,5340922504403,1), (77751119,10380573024064,1),
  (78191100,6830944663028,1), (78334200,6443113969778,0), (78418019,135410971939,0), (79184700,4138082491028,0), (83105100,7525150049903,0), (83521019,7232481577564,0),
  (87546600,9499928480528,0), (87689700,9112097787278,0), (87784200,8855983178528,1), (88000319,1162565350189,1), (88391819,5302763912689,1), (88397100,7194897001778,1),
  (91550639,5381575320364,1), (91610100,12499165346153,0), (92252819,9412151695189,1), (92422919,9181648547314,0), (92644319,13552350257689,0), (96289200,13829998474778,0),
  (96675419,3419069850439,1), (96902100,12168912298028,1), (99056700,6329499218528,0), (99385679,8153685386089,0), (99907200,4024467739778,1), (100757700,1719436261028,0),
  (101608200,13426569824153,0), (101778419,10516140456064,1), (102532500,6250803351278,1), (104967119,1524399447814,0), (106170779,8300614293214,0), (107769600,10740062375528,0),
  (108620100,8435030896778,1), (110113319,13233651252064,1), (110737019,12388473043189,1), (111037500,11224818647528,1), (113663639,3440496180364,0), (113912100,8104777848653,1),
  (114149700,7460832546653,1), (114535919,7240569407314,0), (114757319,11611271117689,1), (117125100,13409046193028,1), (117975600,11104014714278,1), (119468819,555978118939,0),
  (119860319,4696176681439,1), (121498679,6212606246089,0), (122654700,12434847842903,1), (123891419,8575061316064,0), (125630100,4370896447403,1), (126480600,2065864968653,1),
  (126601679,13309676851714,1), (127123200,324285629153,1), (128283779,6359535153214,1), (131159700,3396698097278,1), (132010200,1091666618528,0), (133927200,9908363882903,1),
  (134985600,7039880264903,0), (135628200,5298300925403,0), (135776639,1499417040364,0), (136478700,2993269446653,0), (140879639,8596487645989,0), (141581819,12627064020814,1),
  (141973319,2755097541439,1), (142432200,870214137278,1), (142618439,1569511564864,1), (143490600,12013895561153,1), (145293779,11333550449464,0), (145982639,1681393209739,0),
  (149020200,11039697211028,1), (149193119,11654406209689,1), (149860019,1409244157564,1), (150396779,4418456013214,0), (152638200,1234166476028,0), (154296119,4739311773439,1),
  (154339200,10636268560403,0), (158375700,13708681028528,1), (159628439,6543526861114,0), (160292700,8513213251028,0), (160744500,2618019821903,1), (161143200,6208181772278,1),
  (162844200,1598118814778,1), (162992639,6655408505989,1), (164086319,814018401439,1), (164731439,13640597466739,0), (166529700,5621814115403,0), (168095639,13752479111614,0),
  (168983939,7878018769864,0), (170827679,9427518571714,1), (171306119,9713327069689,1), (173220419,11789973641689,0), (175385700,9644546579153,1), (175930679,2512424135464,0),
  (176409119,2798232633439,0), (177076019,6565235623189,1), (177612779,9574447478839,0), (177754500,12566050414403,1), (178153200,2144047322903,1), (179854200,11546149407278,0),
  (183539700,1557679666028,1), (184390200,13264813229153,0), (185105639,4714329365989,1), (185764619,4132724542189,0), (186431519,7899727531939,0), (186658200,7118062619153,1),
  (188048700,3349519090403,0), (191302319,5970009867064,0), (192044700,6531694962278,1), (194461139,6048821274739,0), (194622779,536297733214,0), (196465500,3891853007528,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 2300243584337, [
  (1512000,10617228510587,1), (5386500,5656692930587,0), (6237000,12086517581837,1), (7582500,6392942194337,0), (9639000,9781486103087,0), (10059361,8350182518074,1),
  (10638000,9771857734337,0), (11394000,13930350197462,1), (11488500,2189517343712,1), (11977081,1392132719374,0), (12190381,7775548633249,0), (14458500,13522107362462,0),
  (15162361,1435088081824,0), (15309000,5939766971837,0), (16834381,4151430635749,0), (17080081,8489203324999,1), (19788181,11491906403374,0), (19845000,2866391666837,1),
  (20223000,11951720419337,0), (20983561,2888201493574,0), (21545881,9110040541999,0), (21937381,11248501241374,0), (22680000,945532101212,0), (24891181,4576811967124,0),
  (27144000,145093712462,1), (27994500,6574918363712,1), (32172361,6409103378074,0), (34090081,13463218621249,0), (34681500,9161419155587,0), (35788921,12228707693599,0),
  (35834281,3759941162374,0), (39193081,6548124184999,0), (39406500,10630708226837,0), (39682321,2282025072724,1), (41130000,10296549962,0), (41527861,7743595286824,1),
  (41602500,11366957490587,1), (42453000,3784617099962,0), (43658881,7168961401999,1), (43659000,743336357462,0), (43807500,8316048379337,1), (44050381,9307422101374,1),
  (44658000,733707988712,1), (45144421,13563199602349,1), (46040281,3941917331749,1), (48548581,7882616093749,0), (52107181,9732803432749,1), (53581500,1026410398712,0),
  (54243000,2913570673712,0), (56700000,5919547397462,1), (57901921,10287628553599,0), (58117500,11965200135587,1), (61164000,5119109008712,0), (61795321,340945932724,1),
  (62154421,4525049856724,1), (63369000,2068199897462,1), (66163381,7366342961374,0), (68153281,2000838191749,0), (68743861,12899586752449,1), (72954000,4248062582462,1),
  (73449000,6136827585587,1), (75415561,13200184424824,0), (76261500,13683863957462,0), (78805321,5314961228974,1), (80725500,12883425568712,0), (81081000,3412320174962,0),
  (81501361,9624015703699,0), (81931500,9842144826212,0), (82836000,7561184269337,0), (83686500,13991008920587,1), (83908321,12412031834599,0), (84267421,2583970716724,1),
  (85900500,7152941434337,0), (86751000,13582766085587,0), (87412500,1457761318712,0), (91230181,12765739588999,1), (91665000,5582554491212,0), (92774581,4000457813749,0),
  (93379381,12522334426999,0), (93861000,6318803754962,1), (94333500,3663299653712,1), (94972500,1006190824337,0), (96390000,7051843562462,0), (102397500,1313335787462,0),
  (106974000,9222077878712,1), (107866861,1920357866824,1), (109784581,8974473109999,0), (109997881,1345723981999,0), (111124321,3555858258349,1), (111483421,7739962182349,1),
  (111699000,10691366949962,1), (112379281,12130844953624,1), (112572000,7653295663712,1), (113683500,2340682733087,0), (113895000,11427616213712,0), (114250500,1956510819962,0),
  (114534000,8770507384337,1), (116100000,8376707102462,0), (116631781,6368266256749,0), (116856000,12535199565587,0), (116950500,794366711837,0), (118446181,3909566012749,1),
  (119990581,9156449279374,1), (121734781,13465336862374,1), (124834500,4126745136212,0), (125685000,10556569787462,1), (127030500,4862994399962,1), (127801681,5244057921499,1),
  (128134321,8529873554599,1), (128142000,13562546511212,1), (133237321,1614779118349,0), (133596421,5798883042349,0), (133812000,9720827379962,0), (134492281,10189765813624,0),
  (134662500,2138486989337,0), (135082861,7076349332449,0), (135661500,2128858620587,0), (136417500,6287351083712,1), (137000581,118299533749,0), (137213881,6501715447624,0),
  (137605381,8640176146999,0), (138631500,13461448639337,0), (138699421,12895953647974,0), (140143500,7766268523712,0), (142316881,13598786053249,0), (142708381,1725081710749,0),
  (143847781,11524257722374,0), (145246500,4308721305587,1), (146857561,461852568574,0), (148270500,6930526116212,1), (149914681,3302978781499,0), (150247321,6588794414599,1),
  (155350321,13685865020224,1), (157195861,5135270192449,1), (158193000,7213600157462,0), (158854500,9100760432462,1), (159043500,13643424808712,0), (159602821,7923286323349,1),
  (163867561,5435867864824,1), (164216581,5274290999374,1), (164430000,2987709113087,0), (164452500,7531978217462,1), (164705821,1008191887099,0), (165775500,11306298767462,0),
  (166414500,8649189938087,0), (166626000,3723958376837,1), (168736500,12413882119337,0), (168970561,12532938470449,0), (169587000,4831541728712,0), (172027681,1361899641499,0),
  (172360321,4647715274599,1), (173223061,6770359773574,0), (173839500,8956334901212,1), (177130681,8458970247124,1), (177463321,11744785880224,1), (177565500,10435252341212,1),
  (177754500,965751675587,1), (179308861,3194191052449,0), (181715821,5982207183349,1), (182290500,11904541412462,0), (182925421,9013795367974,0), (184411861,10291261658074,1),
  (185337000,5058450285587,0), (185976000,2401341456212,0), (186542881,9716627773249,0), (186934381,11855088472624,0), (187542000,2007541174337,1), (188028421,2098700931724,1),
  (188298000,6166033637462,0), (189514861,3376167221824,0), (190795381,3954049076374,0), (191186881,6092509775749,1), (193176781,727005006124,0), (196465500,2300243584337,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 17235031578997, [
  (1530900,7954246940872,0), (3061800,23895359378122,1), (4592700,14614574739997,1), (5579280,18161896868347,0), (6531959,7404703601411,0), (15070979,21596418463736,1),
  (29495459,853561503911,1), (38272500,12212489304247,0), (39259080,15759811432597,0), (39803400,2931704666122,1), (40789980,6479026794472,0), (42320880,22420139231722,0),
  (58582559,962747205536,1), (62528879,16464690487361,0), (71952300,9810403868497,0), (72938880,13357725996847,0), (73891559,5002618165661,0), (76000680,20018053795972,1),
  (77531580,10737269157847,1), (85492379,9913548389861,1), (88554179,632763751736,0), (102978659,5111803867286,1), (111211380,8335183722097,0), (129003959,14501774207036,0),
  (155913779,23452575391361,1), (163806300,7845061239247,1), (170338259,2709718431536,0), (178877279,16901433293861,1), (181939079,7620648655736,0), (193301759,21380473409411,0),
  (194424300,24004545079747,0), (195955200,14723760441622,1), (196363559,12099688771286,0), (200003580,24931410369097,1), (222388859,21489659111036,0), (223273379,21050489955611,1),
  (236745180,3967755657097,1), (248414159,5657732375411,1), (266784959,416818697411,1), (267363180,20127239497597,0), (270424980,1565670221347,1), (271955880,17506782658597,1),
  (275323979,14608533559736,0), (278385779,5327748921611,1), (292810259,9806789037161,0), (304104780,24385481860972,1), (315773759,3255646939661,0), (353637900,17235031578997,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 16227901940366, [
  (8498401,20202479422357,1), (15547140,11418878371016,0), (41334300,4435846164866,1), (45682261,15614253605182,1), (47213161,6333468967057,1), (48744061,22274581404307,0),
  (59943240,15567935032766,1), (70421400,4545031866491,0), (80892961,3931383531307,0), (82423861,19872495968557,0), (111755700,17974873166366,1), (114572761,1529298095557,0),
  (114817500,8694088528241,1), (119165461,24130738331932,0), (130970401,9174723558232,1), (150266340,6614707499516,1), (163119301,16053422760607,1), (163806300,11532916770491,1),
  (166868100,2252132132366,0), (167712001,13432965921607,0), (176291640,16004677839266,1), (198330001,4370552686732,1), (201391801,11030880485857,0), (234227700,25071943771991,0),
  (238575661,6442654668682,1), (240106561,22383767105932,1), (241637461,13102982467807,0), (249774840,20262920202641,0), (257191200,18520801674491,0), (260253000,9240017036366,0),
  (278379061,17361224831182,1), (304649100,13389073698116,1), (310527961,24239924033557,0), (317134440,17860834766891,0), (327612600,6837931600616,1), (353637900,16227901940366,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 14910450660337, [
  (272160,21107345814787,0), (1803060,11826561176662,1), (3061800,21570778459462,0), (5618160,5913202225162,1), (7149060,21854314662412,0), (10210860,3292745386162,0),
  (17831459,8623701301331,1), (20893259,24564813738581,0), (21233340,2048028387637,0), (22220039,11295111467756,0), (22764240,17989140824887,0), (24295140,8708356186762,1),
  (24693779,17688887506406,1), (27755579,8408102868281,1), (28241579,7335310022156,1), (31303379,23276422459406,1), (35210700,3227580586462,1), (50719079,1856960770781,1),
  (53780879,17798073208031,0), (57328679,7444495723781,1), (60993119,20037593265806,1), (70421400,16766607587962,1), (71038620,1094473260112,0), (72943859,18122857342706,1),
  (74100420,7754801059237,1), (80292179,893353626281,0), (106249320,14633500261612,0), (107780220,5352715623487,1), (114278159,6330801567206,0), (118666739,9002211733631,0),
  (121140479,15395987772281,1), (131151960,1545774160162,1), (134213760,8206101959287,1), (137241659,25001556545081,1), (141460020,2950630187737,1), (142990920,18891742624987,1),
  (144103979,8844845674781,1), (147165779,24785958112031,1), (148298040,13621712759887,0), (150713579,14432380627781,1), (156423960,7677504514912,0), (157682700,17421721797712,0),
  (157954860,23618616952162,0), (160001039,22432053033506,1), (160744500,24082049596837,0), (177341519,20474336072306,1), (178916040,4559299525012,1), (180403319,11193551434181,1),
  (183508740,1938842686012,0), (189088139,22541238735131,1), (193165560,11935746878287,1), (195712319,15233422394306,0), (195955200,12399179522962,0), (197486100,3118394884837,0),
  (201573360,3401931087787,0), (207663059,13318686471206,0), (210724859,4037901833081,1), (214525379,22383872676281,0), (215657640,8817541888387,1), (218073179,12030295192031,0),
  (221737619,24623392734056,0), (224799419,15342608095931,0), (230422439,10749182959631,0), (231165900,716309449087,0), (231783120,10266072196612,0), (236750159,13427872172831,0),
  (247160279,12139480893656,0), (247762919,8791465998431,1), (256447739,20139153299381,0), (259713659,6876730075331,0), (292159019,12940522660181,1), (300673620,21403013762362,1),
  (303735420,2841444486112,0), (304449840,191871460012,1), (307511640,6852199259137,1), (307910279,4149860504906,0), (311458079,19018180096031,1), (318184319,22330492999931,0),
  (318699360,7568318813287,0), (319958100,17312536096087,0), (320230260,23509431250537,1), (323807339,17737067863631,0), (326869139,8456283225506,0), (327107160,24256400098162,1),
  (328638060,14975615460037,1), (344209619,6498566264306,0), (349832639,1905141128006,0), (350848260,14447018015662,0), (352379160,5166233377537,0), (353637900,14910450660337,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 40296487120579, [
  (4226461,24789745810208,0), (6002100,1461039469579,0), (9015181,40800991285433,1), (11880961,8957819074583,0), (15309000,24464560384954,0), (19535461,35162387464583,0),
  (22963500,37566844579954,1), (34019881,22712560049558,0), (35278621,29637359881508,0), (36231300,7031243358829,0), (38272500,21734917844329,1), (39171600,30213274230829,0),
  (39633181,19509779468558,0), (45927000,34837202039329,0), (48988800,14856218641954,1), (50587621,40010001535883,1), (51540300,33235811748829,0), (57807961,40075744037708,1),
  (59194800,4301600818204,1), (61236000,19005275303704,1), (62135100,27483631690204,1), (65896621,8346148064633,1), (66849300,17403885013204,1), (67068000,6968851529329,0),
  (69789600,40585915885204,1), (81111661,11493353701208,0), (82158300,1571958277579,0), (87601381,37998558277058,0), (94915800,9396933560704,1), (96420661,21865995355583,0),
  (96514621,29091431373383,0), (97686000,17341493183704,1), (100237500,35721086290579,1), (102570300,22499217755704,0), (105340500,30443777378704,0), (110224800,35601501950704,1),
  (111823621,39464073027758,1), (115546500,19889159554954,0), (119478121,23632146292133,1), (119648221,12070593664508,1), (123201000,32991443749954,1), (123371100,6192419873329,0),
  (125485081,33307039319933,1), (127132621,7800219556508,0), (128304000,27714134838079,0), (133188300,32871859410079,1), (134787121,34004787946508,0), (137051881,3778372902683,1),
  (140794081,1643185848683,1), (142611721,6611308583258,1), (143613000,11882208102454,0), (148448581,27847754238683,0), (148497300,17039932674454,1), (150266221,32815876973258,0),
  (153819000,1327590278704,1), (157920721,16983950237633,1), (160744500,21188989336204,1), (167669881,24523656211433,1), (168399000,34291273531204,0), (175324381,8691729475808,1),
  (179066581,6556542421808,0), (180986281,38216929680308,0), (190633381,19064371130183,1), (196295281,6553076209058,1), (203949781,32757644599058,0), (205942381,29437012784558,0),
  (209684581,27301825730558,0), (212673600,18930751729579,0), (226913281,27298359517808,0), (242222281,37671001172183,0), (244944000,39204630104329,1), (250946100,369182453329,0),
  (258600600,13471466648329,1), (261613681,22785350517308,0), (264479461,32978673432083,0), (265185781,32211716090933,0), (266255100,26573750843329,1), (273909600,39676035038329,0),
  (275562000,7540776633079,1), (279788461,1314819960833,1), (280494781,547862619683,1), (284577181,17326065436058,1), (289218600,23844108302704,1), (295097461,11687461615208,0),
  (296484300,32143954732579,1), (301927381,15069560935808,1), (302751961,37892030005208,1), (304138800,3209743801954,0), (307540681,11866780354808,0), (311793300,16312027996954,1),
  (312182100,21114465762079,0), (315195181,38071348744808,1), (317236381,25442202590183,1), (319447800,29414312191954,1), (321489000,2081491551829,0), (324890881,9610275854558,0),
  (329143500,15183775746829,0), (330504181,6407495273558,1), (334756800,13582385456329,0), (334975500,3147351972454,1), (345813181,16780136927933,1), (347854381,4150990773308,0),
  (348678961,26973459842708,0), (349113121,11075790605258,1), (356673661,30054922977458,1), (364422121,21448432259633,0), (365374800,23955027110704,0), (365593500,13519993626829,1),
  (370817881,40728200817683,0), (372076621,5616505524008,1), (378132300,31780002393829,1), (379731121,31821073914008,1), (380683800,8123100375079,0), (383624100,31305131247079,1),
  (385786800,2845791463204,1), (386126881,9064347346433,0), (387555721,4427594550758,0), (391108500,29169944193079,0), (393441300,15948075658204,0), (395040121,157220442758,0),
  (395992800,34327668765079,1), (396211500,23892635281204,1), (398933100,15473204511454,1), (401047081,9832113470558,0), (402864721,14800236205133,1), (403866000,36994919476204,0),
  (406417500,13338017457454,0), (410255161,3304426079333,1), (416356081,20204755124933,1), (416404800,13218433117579,1), (417909661,29508994469333,0), (419175000,21162992740579,0),
  (421726500,39542585847454,1), (425828221,9340951123883,0), (429381000,10608374916829,1), (433482721,35545519513883,0), (436306500,30469773974329,1), (439319581,14745470043683,0),
  (440873161,24049709388083,1), (441137221,19713592778258,1), (443231881,1048730362058,0), (446974081,40950038433683,1), (448621621,15443218670258,0), (451615500,14637847238704,0),
  (459999000,20981016571204,0), (473849881,21794013670808,0), (474579000,11908204698079,1), (477592081,19658826616808,0), (481504381,5962086935183,1), (487064221,8795022615758,0),
  (489888000,38112773088079,1), (496813381,16334728589558,0), (511199100,25481893827079,1), (512851500,35383130547454,0), (520506000,6448919616829,1), (528160500,19551203811829,0),
  (535815000,32653488006829,0), (543469500,3719277076204,1), (547695961,35708315972708,0), (548402281,34941358631558,1), (552484681,9683066322308,0), (556056781,19109431895933,0),
  (557126100,20022608745829,1), (558778500,29923845466204,0), (564780600,33124892940829,0), (566433000,989634535579,0), (570659461,30249030891458,0), (572046300,41424739370704,0),
  (580089600,17292966205204,1), (581742000,27194202925579,0), (585968461,40621672545833,1), (589396500,40296487120579,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 53631058107916, [
  (6294240,27641134201816,0), (8069879,36722048547983,0), (11547479,43044968680358,1), (27423479,43230055553483,0), (29370600,52483519494541,1), (45927000,11510573981041,0),
  (47673479,12615175825358,1), (61686360,54568277596891,1), (62427240,25023476996191,0), (62982479,14756895357233,1), (75569760,8484668015266,0), (85503600,49865862288916,0),
  (86882879,39604115572358,0), (87703679,39389314071983,1), (93762479,34187239752233,1), (102060000,8892916775416,0), (102105360,45227056428766,0), (108354240,37873794187441,0),
  (112266000,48395743696666,1), (115891560,46932122031391,1), (118560240,22405819790566,1), (124558679,22149793889483,0), (125919479,17453875508483,1), (126097560,31464147634516,1),
  (129661679,4540099960733,0), (147692160,5454531492391,1), (148939679,47956192199483,0), (149733479,45216906477233,1), (161159879,3168442548608,0), (172024560,44314464825766,1),
  (180513479,9676449554108,0), (182230560,28846490428891,1), (182732760,38468741461516,1), (195660479,51642065072858,1), (214371360,39991742017516,1), (215278679,38913376398233,1),
  (228331440,52712473215691,0), (228659760,51319058652766,0), (241749479,18243327681608,0), (248799600,22261477211416,0), (281856240,49772236031191,0), (282411479,27131274874733,0),
  (284464440,50094816010066,0), (294726600,35111794402666,0), (309146879,42195331796108,1), (321534360,15005014145641,1), (326723879,36510520692983,0), (327042360,37196552505016,0),
  (327783240,7651751904316,1), (335320560,16710079748266,0), (345526560,1242105351391,1), (348750479,18088459073483,0), (360657479,31969974557858,1), (363265679,22969464327608,0),
  (368368679,5359770398858,1), (370382879,50762209923608,0), (373860479,2114328737858,0), (383175360,34578895299391,1), (383916240,5034094698691,0), (405223679,43091051534483,1),
  (423254160,27585633321766,0), (430398479,11187362804108,0), (435096479,10681206865358,1), (468228600,47010236246416,0), (474579000,21505265129791,0), (474710879,20566608622358,0),
  (484785000,6037290732916,0), (491974679,18580261336358,1), (494015760,33947333560891,0), (516355679,44386659646358,1), (521847479,41141217985358,0), (523472879,17208603924233,0),
  (530712000,18887607924166,1), (540918000,3419633527291,1), (542826479,23716610929733,1), (544543560,1956011862016,0), (546471360,6974510221891,1), (547212240,32400510939316,1),
  (553210679,27147139463858,1), (563076479,48072532519733,1), (570288600,2272094913916,0), (574983479,6983246685983,0), (586845000,16269950718541,0), (586890360,52604090371891,1),
  (588186479,32098402184108,1), (592398360,19824827413141,0), (597051000,801976321666,1), (598003679,37485563376983,1), (602285879,20090670948608,0), (632477160,12831565435516,0),
  (643023360,49986433166266,0), (648531360,17207170207516,0), (656809560,51691498768891,0), (657311760,6342948483391,1), (664342679,28442747575733,1), (667189440,47239189967566,0),
  (669834479,25197305914733,0), (678404160,25681882626766,0), (706300679,48564334782608,0), (722970479,46010135933483,0), (723650760,43228118199016,0), (726372479,34270339980983,0),
  (728073479,28400442004733,0), (733584600,29638511154541,1), (736173479,16154490113483,1), (737798879,47192677370483,0), (751093679,3931957377608,0), (755375879,41507866267358,1),
  (758210879,31724702973608,1), (769577760,1107634072141,1), (793051679,24053544584483,1), (796068000,1515882832291,0), (797814479,7617830250983,0), (802362240,30496760244316,1),
  (806274000,41018709753541,1), (811827360,44573586448141,1), (812329679,12498835505108,1), (812568240,15028785847441,1), (813123479,9759549782858,1), (817432679,49859942894483,1),
  (824549879,22681887172358,1), (841700160,53048298867391,1), (843903479,29189894177858,0), (854287679,32620422711983,1), (857754360,2453102321266,0), (862452360,19764390883141,0),
  (876060479,12456529934108,1), (876238560,21469456485766,1), (876412440,32485122081316,0), (878668679,3456019703858,0), (884160479,210578042858,1), (897833160,50430641661766,1),
  (908379360,32614708074391,1), (920626679,23577606910733,1), (937296479,21023408061608,1), (942399479,3413714132858,1), (950499479,46138563559733,0), (953966160,47812984456141,1),
  (965658240,2892375166816,1), (966213479,31176745101608,0), (971478479,28713956504108,0), (978472440,42717782066941,0), (978800760,41324367504016,1), (988678440,27249807670066,1),
  (998940600,12266786062666,0), (1007377679,54037618030733,1), (1015497000,26264641867291,0), (1021050360,29819518561891,0), (1024047479,51483419181608,1), (1026655679,42482908951358,0),
  (1027449479,39743623229108,1), (1031758679,24873215022608,1), (1031997240,39777544882441,1), (1032552479,22133929300358,0), (1033772879,15304853229233,0), (1038875879,52665960618608,0),
  (1051349879,9620042126108,0), (1058229479,4203166305983,0), (1071630000,23646984661666,0), (1085461560,6715388599516,1), (1093788479,30700807427858,1), (1098891479,13091113499108,0),
  (1103589479,12584957560358,1), (1107056160,35676573775516,0), (1117602360,17860640188141,1), (1119465479,12770044433483,0), (1120523879,45764864349233,0), (1125626879,28155170420483,0),
  (1142096760,13719982426516,0), (1152030600,130375382041,1), (1162236600,39633202303291,0), (1165230479,4048297697858,0), (1173395160,17590942173016,1), (1178793000,53631058107916,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 41632001550452, [
  (826081,24398292146854,1), (1701000,69474355464827,1), (1944000,62108653371077,0), (2186881,53065604695729,1), (2449321,14923052973454,1), (3887881,29348043953854,0),
  (4228081,56365439233729,1), (5170921,72257678071204,0), (5851321,46890200060329,1), (6804000,73599148637327,1), (6871921,48540117329329,1), (7047000,66233446543577,1),
  (7552321,23172639318454,0), (8572921,24822556587454,1), (10273921,1104995845579,1), (10449000,42515885801702,1), (10954321,55139786405329,1), (11907000,77723941809827,0),
  (12655321,31422225663454,0), (13608000,26164027153577,1), (14356321,7704664921579,1), (17010000,2446466411702,0), (18711000,30288820326077,1), (18954000,22923118232327,1),
  (23813881,12406929138229,0), (23814000,34413613498577,0), (25515000,62255967412952,0), (26023561,24549534563179,0), (26875681,17356680945229,1), (27216000,10696052756702,1),
  (27384361,53216847112054,0), (28576681,73041388773979,1), (29160000,31172704577327,1), (31126561,32799120908179,1), (32318881,52623662570104,0), (32487361,61466433457054,0),
  (32999281,27256184559229,1), (34019881,28906101828229,0), (34188361,37748872715179,0), (34263000,35297497749827,1), (34700281,3538623817354,1), (34846081,26460688733104,1),
  (35721000,70505553757952,0), (35889361,14031311973304,1), (36401281,59223331646104,1), (37422000,18945639101702,1), (37590361,69716019802054,0), (37907881,31410440540104,1),
  (39608881,7692879798229,1), (40824000,74630346930452,0), (41309881,63377587626979,0), (42768000,15704730180452,1), (43010881,39660026885104,0), (43205281,43755357249229,0),
  (43273321,1517475162829,0), (43351081,66677422164979,1), (44226000,50912786188577,0), (45052081,42959861423104,1), (45927000,78755140102952,1), (46170000,71389438009202,0),
  (47628000,27195225446702,1), (47695921,35134539518704,0), (47871000,19829523352952,1), (48376321,9767061507829,0), (49396921,11416978776829,1), (50155081,51209447768104,0),
  (51030000,3477664704827,1), (51273000,75514231181702,1), (51778321,41734208594704,1), (52731000,31320018619202,0), (53479321,18016647852829,0), (54675000,51796670439827,1),
  (56200921,75351272950579,0), (56376000,236755783577,0), (58582321,26266234197829,1), (59535000,63287165706077,0), (59778000,55921463612327,0), (61236000,11727251049827,1),
  (64881000,60046256784827,0), (65146561,34861517494429,1), (68039881,30968498414479,1), (68040000,43694398136702,0), (68548561,66828664581304,1), (69740881,7250937672604,0),
  (69984000,64171049957327,1), (71442000,19976837394827,0), (72802681,12200689479604,0), (73142881,39218084759479,1), (73143000,47819191309202,0), (73386000,40453489215452,1),
  (74844000,75661545223577,0), (76204681,44167836566479,1), (76544881,71185231846354,1), (77225281,45817753835479,1), (78246000,51943984481702,1), (78414361,56310441991429,1),
  (78489000,44578282387952,1), (79606681,76134983653354,1), (79946881,23750110362604,0), (81816361,8875320507679,1), (82328281,54067340180479,1), (82474081,76989405096229,1),
  (83008681,28699862169604,1), (83349000,56068777654202,0), (83517361,64560028336429,0), (83592000,48703075560452,0), (83834881,26254449074479,0), (85117921,69164083191829,0),
  (85218361,40842467594554,1), (85535881,2536888332604,0), (85730281,6632218696729,1), (86751000,32351216912327,1), (86994000,24985514818577,1), (87577081,5836722870604,1),
  (88452000,60193570826702,1), (89132281,38599365783604,0), (90153000,8633656170452,0), (90220921,77413669536829,1), (90901321,52046191525954,0), (90979081,37803869957479,0),
  (91921921,53696108794954,0), (92097000,29110307991077,0), (93555000,64318363999202,0), (98658000,68443157171702,0), (99406321,12860656387204,0), (100359000,16883242515452,0),
  (104509321,21110242732204,0), (105462000,21008035687952,0), (105705000,13642333594202,1), (107163000,48850389602327,1), (108864000,76692743516702,0), (109107000,69327041422952,1),
  (110808000,17767126766702,1), (113967000,1415268118577,0), (114135361,34655277835804,0), (115668000,29257622032952,0), (116176561,37955112373804,1), (117369000,57099975947327,0),
  (118049281,32412176024854,1), (118729681,7044698013979,1), (120430681,62729405842729,0), (120939361,19187303438929,1), (121279561,46204698718804,1), (122472000,61224769119827,0),
  (122640361,74872011267679,0), (122715000,53859067026077,0), (124416000,2299152369827,0), (124658881,12848871263854,1), (126700081,16148705801854,1), (127234681,47261431445854,0),
  (127818000,57983860198577,0), (129276000,13789647636077,1), (130977000,41632001550452,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 51598670266382, [
  (11856780,404672136107,1), (17265960,72678327565082,1), (22300801,117238023564139,1), (51805861,108695888863039,1), (53871480,95408364294482,0), (61525980,102505434900107,1),
  (69060600,3532698062132,0), (72621360,89972996081207,0), (74769361,25168827119914,1), (80543160,47274454320332,0), (84199500,3556961551382,0), (91854000,10654032157007,1),
  (93810960,17539548244457,0), (97732861,67751250753664,0), (120696361,110333674387414,0), (130892641,49572004743739,1), (138070980,47366655579482,1), (145605600,74503404118382,0),
  (145725480,54463726185107,0), (160744500,74527667607632,1), (164946780,16236598871732,0), (166623361,69389036278039,1), (182024701,119166970959514,0), (183045301,36986532869764,0),
  (228972301,122151380137264,1), (229805100,26461695403382,0), (235513861,71026821802414,0), (237289500,19388888287007,1), (241491780,87207304927982,0), (246900960,33371474980082,0),
  (249146280,94304375533607,1), (251935801,38624318394139,0), (254555460,40468545585707,0), (259488241,35814606338989,0), (274899301,81206742027889,1), (291160980,63198582315107,1),
  (291637141,95429999426239,1), (305415241,120979453606489,0), (319805701,122442542008264,1), (320826301,40262103918514,0), (321489000,97456664948882,1), (323445960,104342181036332,0),
  (333345780,46262666818607,0), (342769201,38915480265139,0), (365732701,81497903898889,1), (367705980,8059802994482,1), (371253661,112553783653789,1), (374305741,122617239130864,1),
  (386455860,2624434781207,1), (398034000,42317885628257,1), (402236280,110136302269232,0), (405688500,49414956233882,0), (415299960,63397542926957,1), (417180661,71609145544414,0),
  (420232741,81672601021489,1), (434623201,83135689423264,1), (444250980,79030509050732,0), (461129760,43835971272332,0), (474579000,113288591684507,0), (480550201,42191051313889,1),
  (489123241,83310386545864,0), (491844960,8258763606332,0), (510555841,123053981937364,1), (512086741,125892810179614,1), (528450480,30988800335732,0), (535985100,58125548874632,1),
  (536104980,38085870941357,0), (558013741,84948172070239,1), (562980780,6955814233607,0), (602409841,41164705718614,0), (605617441,107164862691364,0), (612649980,109056576997607,0),
  (614219760,59667898007957,1), (635323500,10108103648882,0), (639525780,77926520289857,0), (673997641,23783381883739,0), (697471441,25275586472614,1), (698419260,11626189292957,0),
  (704384100,88151616821507,1), (719924641,108948229151239,1), (720434941,67858010106364,0), (740190841,44440276767364,0), (765851641,68003591041864,0), (785777760,28567304108582,0),
  (788815141,110586014675614,1), (789325441,69495795630739,1), (798024960,39922617077582,0), (800270280,100855517631107,0), (805679460,47019687683207,0), (832564861,43184467888039,1),
  (835252441,28551157521364,0), (851509260,27458116028582,1), (857474100,103983543557132,0), (859163760,34555186634207,1), (876815280,45716738310482,1), (880669141,28696738456864,1),
  (931000789,7393697356159,1), (935708760,105525892690457,0), (938867760,44399230844207,1), (963804301,97584597271639,1), (970345861,46460038936789,0), (986767801,14057535528514,0),
  (993309361,89042462570539,0), (1003505641,28280792926864,0), (1009731301,56639959162264,1), (1012253760,50387113369832,1), (1015412760,115369936900457,0), (1032694801,99222382796014,0),
  (1039236361,48097824461164,0), (1049432641,113445640194364,0), (1078621801,58277744686639,1), (1085163361,7153186351789,1), (1106085661,87987000788164,0), (1118323141,115083425718739,0),
  (1144518660,24891385487207,0), (1169455201,58568906557639,1), (1170475801,102497953844764,0), (1172998260,73316110711082,1), (1174976161,89624786312539,0), (1176157260,12189448864832,0),
  (1183811760,19286519470457,0), (1187213641,116721211243114,1), (1192418701,101151330191389,1), (1197939661,6097724569414,1), (1200991741,16161180046489,1), (1210177141,33194149499989,0),
  (1215382201,17624268448264,1), (1216402801,61553315735389,1), (1223955241,58743603680239,1), (1249543260,18177331390457,1), (1256104141,118358996767489,1), (1260356760,90257225526707,1),
  (1262329801,20608677626014,1), (1284272701,19262053972639,0), (1289686860,83421853983707,0), (1305263160,47820382828457,0), (1355594808,89223659885417,0), (1358684161,51955719251914,0),
  (1360205341,59180346486739,1), (1366231860,28283074663082,0), (1373886360,35380145268707,0), (1374153660,111694018279082,1), (1406132341,18235708377364,0), (1409339941,84235865350114,0),
  (1452059341,103400555644864,0), (1458353160,63652309564082,0), (1462009500,19934816795132,0), (1475022841,19873493901739,0), (1489991760,50950372941707,1), (1497646260,58047443547332,1),
  (1501193941,2346589131364,1), (1526976360,51212072004332,1), (1534630860,58309142609957,0), (1538554500,90905522851382,0), (1542552660,15610600849082,0), (1543913341,21511279426114,1),
  (1569574141,45074593700614,0), (1592425980,8605731502607,0), (1593047941,46566798289489,0), (1612803841,23149064950489,1), (1615501141,4129955591239,1), (1616011441,89149221923239,1),
  (1619097660,86581306905332,1), (1638464641,46712379224989,0), (1661938441,48204583813864,1), (1668970980,79576437558857,1), (1680066360,67043998739957,1), (1687720860,74141069345582,1),
  (1687988160,24345456979082,0), (1695642660,31442527584707,0), (1705177861,21893256071164,0), (1730318641,90932588383114,0), (1745515980,24437658238232,0), (1753170480,31534728843857,0),
  (1756611360,11905219419332,1), (1768189500,51598670266382,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 109234220354377, [
  (646380,51516232126477,0), (8845319,114208806103451,1), (20363519,32329928522951,1), (23609880,18760521638977,0), (28576800,79681290447877,0), (40508100,95223788418877,1),
  (56594819,54130673614076,1), (66290519,125683703412326,1), (99508500,51365798493127,1), (122144760,77856791596702,1), (122472000,18610088005627,0), (123118380,87001585154602,0),
  (131725559,50670006804476,0), (138719099,2658107519126,0), (149688119,5350661583326,0), (154538399,53029111202126,0), (166357800,9256512899752,1), (180646200,120589533323377,1),
  (181224659,110649352230476,1), (182993580,37091587767352,0), (201252600,118152785760127,0), (223579559,111268071206351,0), (236962260,40187724536077,0), (237289500,107050506321877,1),
  (260899380,16576807606477,1), (261443819,60161883799076,1), (311775467,50979264599231,0), (318427200,50164755775252,0), (318440160,79033570825327,1), (323724600,27528653411377,0),
  (355120319,93437526199076,1), (378083819,77059670955326,0), (382397760,42917367076702,0), (387779519,22503215376701,1), (406334880,19306450147102,0), (407136899,125091674274626,0),
  (408410219,56231198540576,0), (414281099,58342815347876,1), (421643880,39505804947727,0), (430100399,108713819030876,1), (431373719,39853343296826,0), (433823159,56602429926101,1),
  (443246580,2152163247352,1), (453063899,92335963787126,1), (454337219,23475488053076,1), (456786659,40224574682351,0), (476178059,57221148901976,0), (479184660,101962568166577,1),
  (491443200,58258362546502,0), (541774848,28428767367937,0), (544115880,74991157975852,0), (545068559,8087583170726,1), (587355300,123355571097877,0), (607718819,39390603894701,1),
  (613915200,93743715574627,0), (642650760,7977942556702,0), (642978000,74840724342502,1), (676609319,116366523540326,0), (686305019,61810067961701,1), (703499580,93322224104227,0),
  (716474160,99778854134077,1), (728625899,21911186239001,0), (735770099,81271812689126,0), (751589399,5533330995251,0), (751740059,112905856730726,1), (758733599,64893957445376,1),
  (769702619,67586511509576,0), (774659700,116672712915877,1), (775826219,46404485394326,1), (778275659,63153572023601,1), (780431760,63662650385452,0), (780759000,4415946794377,0),
  (797516399,98887105884626,0), (797667059,80150146243226,1), (803395260,30906939897952,1), (804368880,40051733455852,0), (820630559,63772290999476,0), (847608300,88416146577877,0),
  (867194100,51003579260752,0), (874168200,58804291054627,1), (882503100,71202934061377,1), (904421819,106019878481576,1), (938903519,7763145657326,0), (941176260,86591647726702,0),
  (941503500,27344944135627,0), (949804380,42781375996477,0), (952171319,45941745992201,0), (976374119,46295299692701,0), (988368599,27224890384751,1), (993043800,91145789118502,1),
  (1004975100,106688287089502,0), (1007794019,84739065302951,0), (1007910659,25484504962976,1), (1022301119,13539589205201,1), (1022641200,96568678965877,1), (1034912700,81733288395877,0),
  (1050114899,44840183580251,1), (1050265559,26103223938851,0), (1053837659,118838279852351,1), (1063648260,122077000754827,1), (1086611760,89321290267327,0), (1096041899,12084473092751,0),
  (1097315219,69333482735576,1), (1124497080,81311796925477,0), (1130824800,20721011570377,1), (1134056819,68350811420951,0), (1145113200,5944546617127,1), (1147460580,48556086437977,1),
  (1160435160,55012716467827,1), (1202947319,19217245689701,0), (1214465519,63447853486076,0), (1224392760,18896512719202,1), (1225366380,28041306277102,0), (1227733319,101626453820951,1),
  (1237429019,47069998242326,1), (1246969080,116797149953602,0), (1248329880,121395081166477,0), (1250696819,85248598577201,0), (1259943660,123253779983452,0), (1263930599,82909598213501,1),
  (1265228100,71748862569502,1), (1274899619,85602152277701,0), (1288191600,38993152082002,1), (1295165700,46793863875877,1), (1297863119,69224297033951,1), (1302713399,116902746652751,1),
  (1305857700,28873543958377,1), (1318129200,14038153388377,1), (1320826619,52846441790201,1), (1325827559,81787931767601,1), (1329399659,48413502304226,0), (1343790119,36468586546451,0),
  (1346864760,54381865747327,0), (1347838380,63526659305227,1), (1352363159,32035647060476,1), (1370801880,30770948817727,0), (1371754559,49032221280101,1), (1372877219,125018190564326,0),
  (1384750080,46372372405477,1), (1394718059,32654366036351,1), (1405366200,97114607474002,0), (1407713580,13616661917977,0), (1428329700,64358896986502,0), (1478661348,100586651291062,1),
  (1484973000,50819869985002,1), (1503295319,31201676272826,1), (1512991019,102754706071076,0), (1513549800,21266940078502,0), (1535954519,86376850827326,0), (1545494580,69301369746727,1),
  (1555418700,11854439355877,0), (1566110700,120043604815252,0), (1571408100,97407502451377,0), (1578382200,105208214245252,1), (1602512219,87349123503701,0), (1607117760,19442441227327,1),
  (1624202399,13722258617126,0), (1624353059,121094784352601,0), (1631054880,121941009674602,1), (1642315619,75775439131451,0), (1647165899,123453888750251,1), (1647316559,104716929108851,0),
  (1648439219,54593413016201,0), (1650888659,71342499645476,1), (1651330800,76951647907252,0), (1670280059,88339073865101,0), (1671402719,38215557772451,0), (1674294300,44195937419752,0),
  (1680941160,111243352804702,0), (1686225600,59738435390752,0), (1690930080,72031012287352,0), (1696815659,38586789157976,0), (1708144319,37232886457826,1), (1731107819,20855031214076,0),
  (1745226000,15880445465002,1), (1754071319,4477175970326,1), (1768189500,109234220354377,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 64275588872896, [
  (6021540,61989968185546,1), (6701821,115371566826317,1), (21160321,28872227650067,0), (22010821,46038646294442,0), (37319821,102815211139442,0), (38170440,71161567122046,0),
  (45927000,23330950763521,1), (50806321,122806593175067,1), (66115321,53473672643192,1), (116446969,43740532839077,0), (142271640,112870505142796,1), (169592821,82266346553192,0),
  (188198640,71925867033421,1), (215519821,377070334442,1), (230828821,57153635179442,0), (232934821,15587967285692,1), (234125640,30981228924046,1), (246137821,113930200024442,1),
  (257089140,73563652557796,1), (263552821,3031611598817,0), (266104321,54530867531942,1), (266954821,71697286176317,1), (267440940,51924086359546,1), (278861821,59808176443817,0),
  (282263821,2364365644442,1), (296722321,41974511845067,0), (297572821,59140930489442,1), (305159400,117303444628771,0), (312881821,115917495334442,1), (313367940,10979448250171,1),
  (314762760,4037663975746,1), (324458460,38831507560246,1), (325979640,75201438082171,0), (328122900,33776382885646,0), (336331440,53561871883921,0), (342649321,86194721003192,1),
  (351086400,76358806519396,0), (378370321,50527391805692,0), (383653260,5675449500121,0), (394870140,76839223606546,1), (406616760,48257873133871,0), (419976900,77996592043771,1),
  (428185440,97782081042046,1), (439275960,125634140352121,0), (462239460,42107078608996,0), (482277240,13126767048796,0), (485202960,84689502242746,1), (508166460,1162440499621,0),
  (521699821,922998842567,1), (537008821,57699563687567,1), (552317821,114476128532567,0), (554093460,86327287767121,1), (567361260,94115867816371,0), (574131240,57346976206921,1),
  (587593321,111853360885067,1), (597094740,99929399840671,1), (622983960,87965073291496,0), (633520321,29964084666317,1), (653932321,63629676000692,1), (664016821,14955383458817,1),
  (665985240,101567185365046,0), (669241321,120406240845692,0), (674344321,97295267335067,1), (679325821,71731948303817,1), (681148440,2374575098296,0), (688905000,80653444116646,1),
  (689653321,27962346803192,1), (711868500,123235867750396,1), (711912240,60622547255671,1), (716464321,22638821721317,1), (730477321,95293529471942,0), (734832000,39708806007271,1),
  (747082321,10082466034442,1), (757795500,82291229641021,1), (797261821,14025283037567,0), (803722500,41346591531646,1), (809744040,39060970844296,1), (812570821,70801847882567,0),
  (841892940,48232569780796,1), (855671040,124225818111796,1), (858497821,115022057040692,0), (895576500,85566800689771,1), (924561540,125863603636171,0), (931073821,108612451963817,0),
  (934597321,53620986685067,1), (941503500,44622162580396,0), (954887821,84834232498817,1), (970196821,15501311966942,1), (970488540,84918965526796,1), (975421321,120952169353817,0),
  (980524321,97841195843192,0), (985505821,72277876811942,1), (987430500,3677524471021,0), (995833321,28508275311317,0), (1039379040,86556751051171,0), (1060811640,50634655216546,0),
  (1062342540,3029689308046,1), (1082584321,13950181761317,1), (1085918400,51792023653771,0), (1108269540,88194536575546,1), (1116604321,70059500651942,1), (1131913321,726580120067,1),
  (1140053940,30632874542671,1), (1152665640,94854864374671,0), (1160708821,77494527000692,1), (1185980940,115797721810171,0), (1191326821,64938171313817,0), (1220034960,60122719377121,0),
  (1221944821,52381815626942,0), (1223699400,55067594702521,1), (1231907940,74853083700796,1), (1246662900,97650018336271,0), (1254871440,117435507334546,0), (1269626400,14122956593146,1),
  (1271395321,41610559506317,0), (1276376821,16047240475067,0), (1281601321,121498097861942,1), (1285999740,116307255084421,1), (1290446640,98130435423421,1), (1296910321,52165177330067,1),
  (1302013321,29054203819442,0), (1306994821,3490884788192,1), (1327528321,39608821643192,0), (1328824321,23730678737567,0), (1338516900,15760742117521,1), (1342837321,96385386488192,0),
  (1346725440,35546231115796,0), (1348120260,28604446841371,0), (1357815960,63398290425871,1), (1373455321,83829030801317,0), (1377853740,34417978865671,1), (1380779460,105980714059621,1),
  (1384443900,100925589385021,1), (1388764321,14496110269442,1), (1390060321,124727452740692,1), (1392166321,83161784846942,1), (1394047260,113769294108871,1), (1426706460,65036075950246,0),
  (1434691321,58716319427567,1), (1468711321,114825638318192,0), (1469707740,78638188023796,0), (1472633460,24091437840871,0), (1482197821,8707534976942,1), (1492671240,121220611657546,0),
  (1512815821,122260664666942,1), (1515591000,100306870409146,1), (1538598240,80275973548171,1), (1543433821,109704308980067,0), (1553761440,107192848658296,0), (1558742821,40371388448192,0),
  (1577575321,42156488014442,0), (1582556821,16593168983192,1), (1599688440,66248210548921,1), (1608193321,29600132327567,1), (1613174821,4036813296317,1), (1623502321,86376697172567,1),
  (1646911321,12387497513192,0), (1650313321,81053172090692,1), (1665622321,11720251558817,1), (1668578940,67885996073296,0), (1676335500,20055379714771,1), (1692838321,56607706671317,0),
  (1713655321,14374792823192,1), (1722262500,105220226982271,1), (1725562321,2485683090692,0), (1728113821,53984939023817,0), (1728964321,71151357668192,0), (1737469440,69523781597671,0),
  (1743422821,110761503868817,1), (1744273321,1818437136317,0), (1745226000,21693165239146,0), (1751247540,19407544551796,0), (1758731821,41428583336942,1), (1760432940,112106205231421,1),
  (1768189500,64275588872896,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 67507204465054, [
  (4721760,109227850582204,1), (4909201,211789452650483,1), (11768641,78793899159683,1), (12103441,227823331211183,1), (15189840,83454004058779,1), (18476521,236925374811833,0),
  (21731760,129851816444704,0), (23090040,71858752140529,0), (24237241,34920503843933,0), (25711441,22614870879308,1), (26981521,19342534962458,0), (32088960,147703004674579,0),
  (33900840,106140366507529,0), (34216441,43238836741808,0), (44106840,118514746025029,1), (49098960,168326970537079,0), (50910840,126764332370029,1), (56669760,119277941883454,1),
  (57452760,173162144755954,0), (59888041,190186230334808,0), (65386321,101884229447708,1), (67846201,126199994321108,1), (69438600,141111847076554,1), (70489321,114258608965208,0),
  (74360160,45444144095704,1), (75380760,141964304332204,1), (78994321,134882574827708,0), (81413521,151335916482458,1), (81454201,159198339701108,1), (84819960,211637298848329,0),
  (87287641,76649661439058,1), (88452000,174751826950054,1), (92390760,162588270194704,1), (93096601,208604195700608,1), (93173760,216472473067204,1), (96818641,46826752072808,0),
  (97720560,57887270166079,1), (100895641,109648006819058,1), (103379760,228846852584704,1), (103526521,204958227724958,1), (105159600,184422175387804,1), (107163000,197438189398804,1),
  (112031521,225582193587458,1), (114320041,83972806142933,0), (116431560,80573632614829,1), (117369000,209812568916304,0), (124173000,218062155261304,0), (126297241,44201288482058,1),
  (128552040,199727340488029,0), (130746960,29115200965204,1), (136433041,137595117385433,0), (139905241,77199633862058,0), (141931321,49293116498333,0), (147034321,61667496015833,1),
  (147263040,222413702936779,1), (147528601,102390771508733,0), (149568840,8176528660654,1), (151086600,1900077504679,1), (153090000,14916091515679,1), (155539321,82291461878333,0),
  (156033601,123014737371233,1), (156110760,54574341046579,1), (163832760,11002121105329,1), (164044321,102915427740833,0), (166504201,127231192614233,0), (168096600,22524043367179,1),
  (169162560,144507926788579,0), (170100000,35540057378179,0), (172337641,44682514352183,0), (172549321,123539393603333,1), (173271960,80675115621454,1), (174038760,23376500622829,1),
  (179822160,173312732443204,1), (180842760,31626086967829,1), (183514201,168479124339233,1), (185289840,51486856971904,1), (186172560,165131892651079,1), (188576521,172991080638083,1),
  (188617201,180853503856733,1), (188811000,58226419826929,1), (198533160,195999094891954,1), (199994040,48141191398654,0), (203817600,65834371678429,1), (203981641,68481916228433,1),
  (205586521,214239012363083,1), (205627201,222101435581733,0), (205821000,78850385689429,1), (210200040,60515570916154,1), (210689521,226613391880583,0), (212486641,89105882090933,1),
  (212821441,238135314142433,0), (215089560,200192634617329,1), (217924441,12302887948058,0), (221010840,94797185283154,1), (221893560,208442220962329,1), (226094641,122104227470933,0),
  (226769760,87310794796579,0), (227552760,141194997669079,1), (229988041,126251936161058,1), (233460241,65856452637683,1), (234599641,142728193333433,0), (234934441,53550819673058,0),
  (238493041,146875902023558,1), (239538600,109144699989679,0), (240589321,50324314791458,0), (241965241,86480418500183,1), (246998041,167499867886058,1), (250810560,5296157216704,0),
  (251554201,95264045527358,0), (258552000,142784679863179,1), (260606041,200498213266058,1), (266937840,150481893111904,0), (270995641,45713712645308,1), (271207321,124570591896458,1),
  (271929960,200294117623954,1), (273626521,141023933551208,1), (273667201,148886356769858,0), (273741840,158731479456904,1), (279712321,145194557758958,1), (282172201,169510322632358,0),
  (285309601,198292212769358,0), (285465600,164829407818429,1), (286985160,65036911665079,0), (288005641,86961644370308,0), (289031641,36514769141558,0), (289366441,185544201193058,1),
  (297191160,77411291182579,1), (298211760,173931451419079,1), (301613641,119959989750308,1), (303541560,69230451390454,0), (303995160,85660877527579,0), (309462840,202041807768154,1),
  (310005241,13265339688308,1), (310118641,140583955612808,0), (311144641,90137080384058,1), (311283000,206718974036929,1), (316004760,10232814442204,0), (318510241,33889305550808,0),
  (319649641,110761046246558,1), (319984441,21583672586183,1), (327015241,54513271413308,1), (327990600,216389322474679,0), (329994000,229405336485679,1), (332912160,120721619493829,1),
  (334144321,38981133567083,1), (336567960,40458382189579,1), (337151041,147907100316683,0), (338196600,228763701992179,1), (338379840,237102549734404,0), (339262560,112540779701704,1),
  (340200000,3572910291304,1), (345656041,168531066179183,0), (347752321,71979478947083,1), (349128241,108135582655808,0), (349922160,141345585356329,1), (353577960,61082348052079,0),
  (354161041,189155032041683,1), (355389840,19519709885029,0), (356907600,13243258729054,0), (358717201,116919209682983,1), (361854601,145701099819983,1), (361931760,65917522270954,1),
  (364762321,113227410672083,0), (367222201,137543175545483,0), (368633160,164031947805079,0), (372288960,83768710500829,1), (375921000,46883238602554,1), (378864601,186949031544983,1),
  (380300040,28548423829279,1), (386663641,87992842663433,0), (388024441,186575399486183,1), (389294521,183303063569333,1), (389298960,104392676363329,0), (392931000,67507204465054,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1, [
  (50331648,336306354311656,1), (100663296,78660889983586,0), (123424679,480563730359213,0), (125290919,1038436114378163,0), (151321079,1539398137739963,1), (154865639,1244167048511888,0),
  (155811719,67960669314038,0), (180306119,422486642490413,0), (182347319,1702616203575788,1), (185166119,1428641548496663,0), (186429719,2119014074339663,1), (186526919,852820421615663,1),
  (210924119,329678796109163,1), (212965319,1609808357194538,1), (215784119,1335833702115413,0), (243175079,1260974598596213,1), (243583319,1517000510813288,0), (246402119,1243025855734163,1),
  (246719639,965743509368138,1), (247762919,667204728853163,0), (273793079,1168166752214963,0), (276514679,16524498452963,1), (277337639,872935662986888,0), (302778119,51255256965413,1),
  (304819319,1331384818050788,1), (307955639,780127816605638,0), (308901719,1747782688814663,0), (359233367,1802405758216928,1), (409565015,1070912148994643,1), (459896663,2020256780246933,0),
  (510228311,2143648901396048,0), (560559959,719450026157363,0), (610891607,1649761861761878,1), (661223255,691443222608093,0), (711554903,1658628187371383,1), (761886551,1986398985898373,0),
  (766402679,675460207759838,1), (768268919,1233332591778788,0), (794707319,1990320527357663,0), (797020679,582652361378588,1), (798789719,262857146714663,1), (823018439,1505678935648388,0),
  (824917079,1641486768759338,0), (827638679,489844514997338,1), (828144119,1623538025897288,1), (829504919,1047716899016288,1), (855943319,1804704834595163,1), (859079639,1253447833150013,1),
  (884520119,431767427128538,0), (886153079,1455871075996838,1), (888874679,304228822234838,0), (889380119,1437922333134788,1), (889697639,1160639986768763,1), (890740919,862101206253788,1),
  (919492679,211420975853588,1), (920315639,1067832140387513,0), (921358919,769293359872538,1), (945490439,1134447550123388,0), (947797319,1526281295451413,0), (950110679,118613129472338,1),
  (1000442327,576022252169228,1), (1050773975,52418218840943,1), (1101105623,624962993785358,0), (1151437271,761348213427848,0), (1201768919,519521301086288,1), (1252100567,1852619189985428,0),
  (1302432215,1102190126725643,1), (1352763863,1692575235181058,0), (1403095511,2033339132201423,1), (1409380679,870356685160463,1), (1410203639,1726767849694388,0), (1411149719,550561470496538,0),
  (1435644119,905087443672913,0), (1437277079,1929191092541213,1), (1437685319,41355753351413,1), (1439998679,777548838779213,0), (1440504119,1911242349679163,0), (1440821639,1633960003313138,0),
  (1441767719,457753624115288,1), (1441864919,1335421222798163,0), (1465996439,1700575413049013,0), (1470616679,684740992397963,0), (1472482919,1242613376416913,1), (1496614439,1607767566667763,1),
  (1496880119,719471750910413,1), (1498513079,1743575399778713,1), (1501234679,591933146016713,0), (1501740119,1725626656916663,0), (1503003719,272137931352788,1), (1527498119,626663904529163,0),
  (1529131079,1650767553397463,0), (1529539319,1906793465614538,0), (1532675639,1355536464169388,0), (1533621719,179330084971538,0), (1583953367,1793124973578803,1), (1634285015,1451424319157768,0),
  (1684616663,1426286563406933,0), (1734948311,770092774953548,1), (1785279959,1294858673721113,0), (1835611607,1640481077123753,1), (1885943255,1071955392771218,0), (1936274903,1064657970531383,1),
  (1986606551,612842859455873,0), (2036938199,1993541936073188,1), (2087269847,126522764957453,1), (2137601495,455341010962793,0), (2187933143,47977245546458,1), (2238264791,999932973941948,0),
  (2288596439,73011685884638,0), (2338928087,2007028017783653,0), (2389259735,144859853426243,1), (2439591383,461598705122783,0), (2489923031,255557344894898,1), (2540254679,364269105662963,0),
  (2590586327,791906146645478,1), (2640917975,608567398051568,0), (2691249623,704939777547233,0), (2741581271,465070288985348,1), (2791912919,1191508421891288,0), (2842244567,1312158334050428,1),
  (2892576215,1787956710102518,1), (2942907863,1246055940709808,1), (2993239511,27889234500173,1), (3043571159,352361448426488,0), (3093902807,1891978806481628,1), (3108679679,7243713814838,1),
  (3109502639,863654878348763,0), (3134677439,930270288084638,0), (3134943119,41974472327288,0), (3139297679,2058297118840463,0), (3139803119,1048129378333538,0), (3141066719,1738501904176538,1),
  (3167194079,973270274814338,0), (3170421119,955321531952288,0), (3195913439,744654595322138,1), (3197812079,880462428433088,1), (3201356639,585231339205013,1), (3202399919,286692558690038,1),
  (3252731567,916724275656053,0), (3303063215,175949881795643,0), (3353394863,1505806683211058,1), (3403726511,1035228587520173,0), (3454058159,381334837245863,1), (3504389807,1887055320414128,1),
  (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 872471587742428, [
  (35235000,1448616805515553,1), (35915400,208910217520678,1), (86247048,1446577912067143,1), (92194081,1449859534307531,1), (97151400,116102371139428,1), (118933801,482678031219731,1),
  (122812081,1357051687926281,0), (137781000,1735584559088053,0), (157707000,1263001112753053,1), (180169801,297062338457231,1), (184048081,1171435995163781,1), (214666081,1078628148782531,0),
  (235696921,1960448039259056,0), (260253000,1549968866325553,0), (266314921,1867640192877806,1), (278623800,235809761567053,1), (294029881,1396148834639906,0), (321489000,1457161019944303,0),
  (324647881,1303340988258656,0), (354488281,1798198317725156,0), (358168921,1589216653734056,1), (401435881,83728035575531,1), (446342281,1519774778581406,1), (496673929,638352277813961,1),
  (506217600,391108224511678,1), (543652560,174660684878353,0), (593984208,17735807802568,0), (604888560,81852838497103,0), (628689600,205492531749178,0), (639031680,656703656888953,0),
  (666124560,2132906243522728,1), (694020960,613744918090978,0), (700267680,563895810507703,0), (731293801,770382355001606,1), (776812680,1519816628234578,0), (792529801,584766662239106,0),
  (812397600,2070930244012303,0), (816492960,428129225328478,0), (823147801,491958815857856,1), (838048680,1427008781853328,1), (875771881,1776661004803031,1), (893037960,1384050043055353,1),
  (899284680,1334200935472078,0), (906389881,1683853158421781,0), (937007881,1591045312040531,0), (943850880,528216349565578,0), (954273960,1291242196674103,0), (960520680,1241393089090828,0),
  (983177881,464240205738656,0), (1013795881,371432359357406,0), (1060938000,966016004333053,0), (1066322880,342600656803078,1), (1066731001,1849840728244856,1), (1095722521,1592722727930681,0),
  (1097349001,1757032881863606,0), (1105649881,93008820213656,1), (1122174000,873208157951803,0), (1122854400,1777362821363803,1), (1138163400,682230234065053,1), (1156958521,1407107035168181,1),
  (1163484000,1252983757905553,0), (1183410000,780400311570553,1), (1199399400,589422387683803,1), (1224720000,1160175911524303,1), (1275051648,653056094103268,1), (1325383296,1198054946245558,0),
  (1375714944,1612731429570298,1), (1408428000,881752372380553,1), (1426798800,1711454519028928,0), (1456833481,1063484265277781,0), (1503343800,523514085348928,1), (1508119560,1928728981483978,0),
  (1518749881,1971557482203656,1), (1564579800,430706238967678,0), (1579985881,1785941789441156,0), (1617855001,179299493382356,0), (1645900560,647980701422728,0), (1687051800,245090546205178,1),
  (1687391881,473520990376781,0), (1691827560,1650305442340228,1), (1707136560,555172855041478,1), (1741279680,1130023673433328,0), (1748287800,152282699823928,1), (1770945001,1859121512882981,0),
  (1792173600,586004701912303,0), (1822111081,493938716580656,0), (1872442729,392102125415711,1), (1890844560,276749315897728,1), (1916103481,1815227820965906,1), (1934995921,1097335067913431,0),
  (1975881600,307581162768553,1), (1977339481,1629612128203406,0), (2026849921,818911528769681,1), (2038575481,1443996435440906,1), (2041394400,385245125645053,0), (2047459680,665984441527078,1),
  (2092025880,2003861107027453,0), (2131109881,115400554578656,0), (2153261880,1911053260646203,0), (2163866400,199629432882553,1), (2168570880,815920673347453,0), (2192345881,2073646113223031,1),
  (2238515881,946841006921156,0), (2260833001,374195970782981,0), (2286338400,14013740120053,1), (2291042880,630304980584953,1), (2291451001,281388124401731,0), (2299751881,761225314158656,1),
  (2320442521,24270124087556,1), (2322069001,188580278020481,0), (2330369881,668417467777406,0), (2346894000,1160912481733678,0), (2352278880,537497134203703,0), (2373235081,967258733125031,1),
  (2383305001,2964585257981,0), (2403853081,874450886743781,0), (2413923001,2054017990283606,0), (2442914521,1796899989969431,1), (2444541001,1961210143902356,1), (2461210801,1958322788681606,1),
  (2469366000,975296788971178,1), (2491828801,1865514942300356,0), (2516737921,1477847238076556,1), (2526325081,503219501218781,1), (2529046800,40913284166428,1), (2559081481,2010124298366531,1),
  (2571912000,1262264542543678,0), (2590282800,2091966689192053,1), (2608591921,1199423698932806,1), (2620317481,1824508605604031,1), (2635529281,1315597516542656,1), (2639209921,1106615852551556,0),
  (2666147281,1222789670161406,1), (2669827921,1013808006170306,1), (2671603560,165379900240228,0), (2681553481,1638892912841531,0), (2696765281,1129981823780156,1), (2712171481,1546085066460281,0),
  (2758001281,944366131017656,1), (2808332929,647633062452086,1), (2817876600,103403900729803,0), (2835226800,1720735303667053,0), (2855311560,2030817612503353,1), (2879112600,10596054348553,0),
  (2903811001,569092448183606,1), (2916547560,1938009766122103,1), (2934429001,476284601802356,0), (2940348600,2061649459374178,0), (2963420521,219166601488181,1), (2965047001,383476755421106,0),
  (2977783560,1845201919740853,0), (2981716801,380589400200356,0), (2994038521,126358755106931,1), (2995665001,290668909039856,1), (3016213081,1162155210525656,0), (3027235680,1324920150833953,1),
  (3062820600,1876033766611678,1), (3073570801,102165861056606,1), (3088471680,1232112304452703,0), (3104188801,9358014675356,0), (3133037880,426127718546203,0), (3143460960,1189153565654728,0),
  (3149707680,1139304458071453,1), (3200039328,1775577308067418,0), (3220951921,1487128022714681,0), (3232677481,2112212929385906,1), (3247889281,1603301840324531,1), (3251569921,1394320176333431,1),
  (3263295481,2019405083004656,1), (3272179680,953688765308953,0), (3282187921,1301512329952181,0), (3309125281,1417686147562031,0), (3316745880,147704179402453,1), (3327350400,580141603045678,1),
  (3333415680,860880918927703,0), (3377981880,54896333021203,1), (3388404960,817922180129728,1), (3394651680,768073072546453,0), (3400979281,1139262608418281,0), (3433833000,585503834169928,1),
  (3449822400,394525910283178,0), (3495069000,492695987788678,1), (3536379000,872471587742428,1)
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

private def list_0 : List ℕ := [959469, 959723, 967493, 967575, 968919, 969075, 969465, 977529, 978525, 986393, 986979, 988073, 988395, 1129569, 1130145, 1138179, 1139273, 1139565, 1147125, 1147755]
private def rows_ok_0 : PLift (checkRows orbitTable list_0 [
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,61,67),(18,5,124),(8,48,15),(16,47,85),(20,117,77),(13,40,30),(5,97,21),(6,110,40),(9,138,15),(10,145,12),(19,100,67),(21,101,66),(12,138,105),(11,57,19),(17,0,107),(22,53,42),(24,53,30),(23,0,126),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,35,85),(18,31,147),(8,28,170),(16,103,153),(20,112,73),(14,12,3),(4,1,22),(3,14,34),(9,0,48),(10,159,36),(19,90,52),(21,157,108),(12,36,4),(11,21,172),(17,1,109),(22,22,13),(24,90,72),(23,0,127),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,40,37),(18,80,74),(8,76,65),(16,139,12),(20,109,66),(14,22,16),(4,8,3),(3,9,7),(9,12,67),(10,152,28),(19,113,79),(21,70,31),(12,152,142),(11,160,151),(17,129,66),(22,61,55),(24,54,32),(23,0,128),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,22,32),(18,81,76),(8,93,84),(16,28,79),(20,127,82),(15,4,77),(5,110,94),(6,42,15),(9,7,62),(10,153,30),(19,16,150),(21,98,65),(12,171,160),(11,90,81),(17,46,162),(22,69,63),(24,22,0),(23,0,129),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,44,9),(18,64,57),(8,63,57),(16,39,90),(20,4,140),(13,16,7),(5,44,32),(6,83,78),(9,115,171),(10,53,104),(19,105,72),(21,102,72),(12,159,156),(11,51,48),(17,67,14),(22,145,143),(24,55,33),(23,0,130),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,69,64),(18,48,40),(8,162,157),(16,152,33),(20,68,32),(15,88,76),(5,2,132),(6,17,14),(9,54,107),(10,33,86),(19,157,118),(21,60,23),(12,172,167),(11,84,83),(17,8,123),(22,36,35),(24,17,180),(23,0,131),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,1,62),(18,94,91),(8,156,155),(16,162,57),(20,0,138),(15,47,34),(5,124,119),(6,90,84),(9,73,127),(10,164,55),(19,125,89),(21,38,172),(12,99,96),(11,87,85),(17,33,140),(22,126,123),(24,86,69),(23,0,132),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,36,2),(18,118,134),(8,6,27),(16,56,111),(20,108,70),(13,31,28),(5,114,28),(6,80,132),(9,23,86),(10,83,151),(19,116,88),(21,63,28),(12,55,73),(11,17,45),(17,171,111),(22,28,41),(24,120,97),(23,0,133),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,56,6),(18,107,133),(8,4,30),(16,149,38),(20,128,87),(15,41,37),(5,91,4),(6,134,55),(9,27,91),(10,111,2),(19,161,130),(21,64,30),(12,15,41),(11,75,105),(17,77,31),(22,125,137),(24,19,182),(23,0,134),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,8,13),(18,28,97),(8,97,143),(16,128,25),(20,48,14),(14,17,21),(4,15,9),(3,29,20),(9,132,36),(10,137,39),(19,124,93),(21,73,41),(12,20,61),(11,143,8),(17,96,47),(22,56,82),(24,60,38),(23,0,135),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,22,32),(18,8,76),(8,17,67),(16,50,119),(20,171,135),(13,0,6),(5,67,38),(6,53,22),(9,167,68),(10,162,71),(19,127,95),(21,67,37),(12,72,122),(11,9,63),(17,64,25),(22,116,142),(24,122,99),(23,0,136),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,80,6),(18,39,122),(8,68,119),(16,87,163),(20,101,64),(14,25,29),(4,32,27),(3,28,24),(9,95,168),(10,61,130),(19,101,74),(21,162,129),(12,86,144),(11,3,56),(17,41,168),(22,109,132),(24,93,80),(23,0,137),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,33,13),(18,1,77),(8,53,106),(16,138,35),(20,153,115),(15,42,46),(5,39,23),(6,20,9),(9,35,106),(10,48,119),(19,81,49),(21,84,56),(12,87,147),(11,169,46),(17,51,3),(22,44,71),(24,70,58),(23,0,138),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,57,25),(18,55,43),(8,120,54),(16,143,168),(20,39,52),(13,46,17),(5,80,64),(6,25,10),(9,13,50),(10,25,70),(19,3,19),(21,136,146),(12,143,77),(11,96,27),(17,65,88),(22,21,80),(24,76,82),(23,0,3),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,76,55),(18,42,33),(8,86,20),(16,67,100),(20,81,92),(15,22,52),(5,45,31),(6,24,13),(9,158,25),(10,35,75),(19,144,153),(21,105,118),(12,46,153),(11,53,166),(17,76,97),(22,107,166),(24,89,95),(23,0,4),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,50,18),(18,108,128),(8,61,23),(16,150,15),(20,150,172),(13,15,36),(5,7,60),(6,18,75),(9,96,136),(10,68,106),(19,23,43),(21,85,99),(12,44,0),(11,67,23),(17,170,22),(22,85,159),(24,152,161),(23,0,5),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,17,78),(18,135,12),(8,112,78),(16,18,68),(20,84,102),(14,33,11),(4,17,30),(3,19,0),(9,21,65),(10,124,169),(19,171,12),(21,12,32),(12,59,25),(11,59,14),(17,139,167),(22,75,149),(24,123,135),(23,0,6),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,87,18),(18,139,18),(8,56,21),(16,81,137),(20,85,103),(15,59,7),(5,102,14),(6,3,66),(9,119,164),(10,58,94),(19,34,53),(21,59,77),(12,104,66),(11,128,92),(17,94,119),(22,91,165),(24,114,125),(23,0,7),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,4,25),(18,25,89),(8,171,154),(16,116,166),(20,95,110),(15,55,15),(5,34,133),(6,73,37),(9,29,83),(10,113,165),(19,104,121),(21,130,149),(12,21,2),(11,122,108),(17,17,42),(22,124,26),(24,49,61),(23,0,8),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,84,32),(18,29,95),(8,136,125),(16,101,156),(20,53,67),(15,35,82),(5,41,6),(6,85,56),(9,166,44),(10,69,115),(19,139,155),(21,166,11),(12,108,94),(11,2,167),(17,122,149),(22,141,45),(24,131,141),(23,0,9),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_1 : List ℕ := [1148625, 1149015, 1149045, 1156575, 1157205, 1158075, 1166529, 1166655, 1167525, 1167623, 1167945, 1175979, 1176819, 1177073, 1184925, 1185555, 1186523, 1186815, 1328019, 1328595]
private def rows_ok_1 : PLift (checkRows orbitTable list_1 [
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,52,55),(18,148,63),(8,82,66),(16,66,118),(20,49,58),(15,51,13),(5,72,46),(6,57,29),(9,77,124),(10,170,59),(19,76,94),(21,87,103),(12,22,7),(11,118,109),(17,148,4),(22,90,1),(24,41,51),(23,0,10),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,73,51),(18,37,115),(8,73,60),(16,76,144),(20,145,167),(15,9,56),(5,57,29),(6,123,99),(9,92,142),(10,133,8),(19,38,62),(21,62,80),(12,127,113),(11,120,112),(17,169,28),(22,4,81),(24,116,128),(23,0,11),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,47,27),(18,149,68),(8,113,99),(16,61,108),(20,21,34),(15,17,61),(5,77,56),(6,113,94),(9,103,161),(10,19,77),(19,151,168),(21,107,131),(12,78,69),(11,36,24),(17,50,71),(22,103,12),(24,92,100),(23,0,12),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,77,62),(18,84,23),(8,12,26),(16,109,170),(20,152,2),(15,5,60),(5,115,5),(6,44,77),(9,2,64),(10,21,84),(19,110,132),(21,134,153),(12,39,52),(11,116,126),(17,84,113),(22,31,128),(24,50,64),(23,0,13),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,72,67),(18,87,26),(8,151,164),(16,98,158),(20,105,132),(15,72,44),(5,118,13),(6,63,96),(9,135,28),(10,146,31),(19,143,163),(21,169,13),(12,131,145),(11,171,5),(17,26,53),(22,48,150),(24,133,144),(23,0,14),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,35,85),(18,49,147),(8,92,105),(16,63,127),(20,96,118),(15,89,58),(5,9,59),(6,21,74),(9,47,109),(10,78,144),(19,80,98),(21,88,106),(12,42,56),(11,111,127),(17,48,75),(22,3,98),(24,44,57),(23,0,15),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,4,25),(18,121,89),(8,101,138),(16,140,29),(20,142,164),(13,32,20),(5,117,87),(6,82,47),(9,17,89),(10,132,26),(19,39,69),(21,91,110),(12,90,135),(11,50,88),(17,40,68),(22,172,104),(24,158,173),(23,0,16),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,58,9),(18,140,126),(8,163,34),(16,92,164),(20,168,15),(15,27,87),(5,73,27),(6,26,131),(9,113,9),(10,56,120),(19,145,170),(21,173,17),(12,150,23),(11,163,26),(17,90,127),(22,138,67),(24,137,148),(23,0,17),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,20,27),(18,110,85),(8,100,144),(16,60,133),(20,154,7),(15,43,18),(5,95,68),(6,135,104),(9,22,93),(10,157,63),(19,83,106),(21,92,111),(12,57,98),(11,103,147),(17,116,158),(22,84,19),(24,45,62),(23,0,18),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,63,85),(18,142,129),(8,150,22),(16,4,73),(20,75,97),(14,9,35),(4,11,2),(3,2,27),(9,116,14),(10,15,88),(19,9,41),(21,14,45),(12,116,163),(11,33,79),(17,9,45),(22,164,94),(24,129,143),(23,0,19),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,15,6),(18,114,90),(8,135,9),(16,52,122),(20,123,149),(15,0,68),(5,98,75),(6,62,19),(9,55,123),(10,7,80),(19,159,8),(21,109,141),(12,119,169),(11,18,66),(17,24,57),(22,99,30),(24,94,105),(23,0,20),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,77,62),(18,11,23),(8,118,10),(16,134,36),(20,20,46),(13,1,43),(5,71,92),(6,54,79),(9,163,69),(10,40,117),(19,45,75),(21,94,114),(12,112,12),(11,39,110),(17,104,146),(22,78,23),(24,160,176),(23,0,21),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,68,9),(18,17,27),(8,14,87),(16,110,19),(20,136,162),(13,9,47),(5,82,100),(6,28,68),(9,59,134),(10,81,161),(19,32,65),(21,140,171),(12,64,136),(11,58,131),(17,74,120),(22,105,47),(24,84,96),(23,0,22),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,47,27),(18,44,68),(8,161,62),(16,171,78),(20,133,157),(14,26,18),(4,33,4),(3,31,4),(9,90,170),(10,99,6),(19,15,50),(21,15,48),(12,134,37),(11,22,101),(17,78,121),(22,65,17),(24,132,146),(23,0,23),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,30,67),(18,93,138),(8,51,145),(16,96,11),(20,143,174),(15,32,26),(5,90,37),(6,98,49),(9,97,10),(10,85,1),(19,122,149),(21,139,168),(12,88,18),(11,91,4),(17,126,172),(22,113,74),(24,56,68),(23,0,24),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,24,75),(18,98,144),(8,16,116),(16,82,0),(20,90,125),(15,23,10),(5,96,52),(6,114,72),(9,61,145),(10,41,125),(19,156,10),(21,3,33),(12,17,110),(11,149,69),(17,61,103),(22,133,95),(24,139,157),(23,0,25),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,28,64),(18,100,151),(8,2,102),(16,167,83),(20,10,40),(14,4,0),(4,18,7),(3,21,13),(9,63,150),(10,4,96),(19,22,59),(21,18,52),(12,158,81),(11,13,123),(17,153,29),(22,160,118),(24,134,151),(23,0,26),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,11,2),(18,111,2),(8,124,50),(16,65,154),(20,11,41),(15,74,70),(5,105,74),(6,5,108),(9,160,80),(10,103,22),(19,61,87),(21,71,95),(12,31,130),(11,89,7),(17,101,154),(22,171,131),(24,124,142),(23,0,27),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,7,82),(18,119,86),(8,55,38),(16,44,88),(20,113,22),(13,23,27),(5,20,116),(6,1,102),(9,152,38),(10,155,32),(19,102,174),(21,163,68),(12,34,19),(11,113,95),(17,6,117),(22,70,59),(24,104,156),(23,0,37),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,26,21),(18,102,79),(8,19,3),(16,148,24),(20,170,59),(15,64,71),(5,126,93),(6,137,103),(9,125,8),(10,158,44),(19,71,141),(21,143,46),(12,103,84),(11,68,54),(17,20,131),(22,157,146),(24,126,174),(23,0,38),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_2 : List ℕ := [1336755, 1337469, 1338015, 1345493, 1346079, 1346919, 1347075, 1347495, 1355655, 1356623, 1364475, 1364979, 1365819, 1365975, 1366073, 1366395, 1375269, 1375523, 1375845, 1383293]
private def rows_ok_2 : PLift (checkRows orbitTable list_2 [
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,53,62),(18,32,46),(8,59,70),(16,13,71),(20,78,160),(15,36,63),(5,48,69),(6,87,105),(9,159,46),(10,108,166),(19,63,136),(21,21,96),(12,154,164),(11,20,32),(17,164,100),(22,106,108),(24,167,25),(23,0,39),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,81,25),(18,9,22),(8,71,83),(16,37,94),(20,1,74),(13,41,5),(5,103,125),(6,118,136),(9,128,19),(10,65,121),(19,108,6),(21,167,74),(12,54,60),(11,106,117),(17,73,27),(22,163,167),(24,107,159),(23,0,40),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,39,75),(18,41,61),(8,169,5),(16,160,59),(20,175,69),(15,11,29),(5,62,88),(6,125,6),(9,88,144),(10,0,72),(19,129,33),(21,90,1),(12,173,5),(11,142,154),(17,38,151),(22,140,144),(24,155,16),(23,0,41),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,63,85),(18,83,129),(8,95,126),(16,131,21),(20,169,63),(14,23,34),(4,10,31),(3,10,30),(9,5,72),(10,74,136),(19,119,26),(21,124,39),(12,62,93),(11,25,62),(17,37,157),(22,168,8),(24,109,162),(23,0,42),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,74,18),(18,62,112),(8,13,45),(16,54,115),(20,104,19),(13,8,25),(5,47,122),(6,111,60),(9,40,102),(10,90,163),(19,123,31),(21,115,34),(12,123,157),(11,73,115),(17,5,124),(22,43,58),(24,6,46),(23,0,43),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,65,62),(18,69,123),(8,85,121),(16,31,99),(20,51,137),(13,18,33),(5,58,135),(6,88,41),(9,100,1),(10,141,42),(19,111,17),(21,170,76),(12,71,106),(11,97,136),(17,147,95),(22,64,87),(24,110,163),(23,0,44),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,3,21),(18,51,106),(8,11,47),(16,146,41),(20,124,31),(15,1,31),(5,12,104),(6,27,124),(9,42,112),(10,123,20),(19,164,78),(21,116,35),(12,79,117),(11,133,170),(17,86,39),(22,139,162),(24,73,112),(23,0,45),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,86,85),(18,56,113),(8,46,89),(16,142,32),(20,91,8),(15,53,78),(5,16,111),(6,86,45),(9,78,141),(10,150,50),(19,77,152),(21,145,54),(12,140,8),(11,55,94),(17,160,105),(22,152,173),(24,130,181),(23,0,46),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,22,32),(18,141,76),(8,93,148),(16,3,79),(20,17,94),(15,28,69),(5,79,86),(6,33,46),(9,104,11),(10,93,172),(19,70,146),(21,26,104),(12,24,82),(11,6,72),(17,132,82),(22,100,130),(24,172,29),(23,0,47),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,26,21),(18,145,79),(8,80,137),(16,84,165),(20,100,16),(14,10,24),(4,13,16),(3,3,8),(9,108,18),(10,73,147),(19,103,11),(21,49,132),(12,162,53),(11,60,125),(17,49,2),(22,120,158),(24,165,26),(23,0,48),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,14,62),(18,35,0),(8,132,49),(16,8,97),(20,107,26),(15,84,40),(5,8,85),(6,128,64),(9,117,31),(10,62,143),(19,37,120),(21,165,79),(12,120,33),(11,124,30),(17,91,52),(22,170,33),(24,79,127),(23,0,49),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,45,82),(18,14,131),(8,41,127),(16,40,130),(20,43,131),(13,2,29),(5,78,1),(6,61,133),(9,156,74),(10,82,167),(19,134,51),(21,121,42),(12,161,74),(11,61,152),(17,145,99),(22,40,83),(24,10,52),(23,0,50),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,34,32),(18,19,136),(8,111,29),(16,22,107),(20,159,65),(13,11,35),(5,84,15),(6,35,112),(9,51,137),(10,126,47),(19,117,36),(21,2,82),(12,109,29),(11,80,173),(17,115,70),(22,60,110),(24,115,170),(23,0,51),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,63,85),(18,4,129),(8,39,129),(16,141,55),(20,55,146),(15,79,38),(5,50,120),(6,115,58),(9,162,79),(10,110,24),(19,172,92),(21,122,43),(12,121,43),(11,119,31),(17,58,15),(22,135,7),(24,75,121),(23,0,52),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,12,55),(18,47,16),(8,90,7),(16,80,169),(20,156,62),(14,27,8),(4,35,19),(3,32,15),(9,85,173),(10,148,66),(19,109,20),(21,50,138),(12,6,95),(11,52,146),(17,118,72),(22,29,76),(24,168,28),(23,0,53),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,59,64),(18,7,132),(8,81,168),(16,129,45),(20,30,111),(15,45,86),(5,54,127),(6,32,117),(9,24,110),(10,135,57),(19,86,167),(21,148,61),(12,10,100),(11,40,134),(17,128,85),(22,147,16),(24,136,2),(23,0,54),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,19,67),(18,75,78),(8,123,69),(16,16,113),(20,35,130),(13,34,13),(5,22,30),(6,2,7),(9,26,120),(10,37,134),(19,128,46),(21,4,86),(12,132,75),(11,71,10),(17,19,152),(22,153,32),(24,117,175),(23,0,55),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,86,85),(18,105,113),(8,98,44),(16,75,2),(20,33,126),(14,5,30),(4,21,24),(3,22,25),(9,60,151),(10,60,154),(19,112,28),(21,51,142),(12,27,146),(11,47,165),(17,21,156),(22,117,5),(24,171,31),(23,0,56),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,42,6),(18,66,72),(8,91,37),(16,124,51),(20,79,3),(15,80,48),(5,128,136),(6,0,11),(9,169,94),(10,45,140),(19,91,175),(21,150,69),(12,28,149),(11,28,153),(17,32,163),(22,51,115),(24,138,5),(23,0,57),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,0,37),(18,143,24),(8,146,117),(16,105,42),(20,29,120),(14,15,2),(4,26,5),(3,17,35),(9,71,4),(10,46,149),(19,138,66),(21,135,53),(12,139,107),(11,0,141),(17,144,108),(22,161,49),(24,118,177),(23,0,58),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_3 : List ℕ := [1384005, 1384719, 1526469, 1526723, 1527015, 1534575, 1535079, 1535205, 1535919, 1536075, 1536173, 1536465, 1536495, 1543943, 1545369, 1545945, 1553393, 1553475, 1553979, 1554819]
private def rows_ok_3 : PLift (checkRows orbitTable list_3 [
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,66,43),(18,150,30),(8,128,96),(16,161,95),(20,5,88),(15,65,30),(5,51,109),(6,89,12),(9,30,133),(10,160,91),(19,82,169),(21,36,119),(12,76,50),(11,164,135),(17,173,136),(22,9,77),(24,179,37),(23,0,59),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,5,9),(18,127,10),(8,134,107),(16,9,121),(20,86,13),(13,4,38),(5,106,40),(6,120,51),(9,172,101),(10,114,51),(19,133,57),(21,5,93),(12,151,124),(11,64,34),(17,87,55),(22,54,136),(24,119,178),(23,0,60),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,48,51),(18,13,130),(8,166,24),(16,120,10),(20,25,166),(13,42,39),(5,108,49),(6,121,52),(9,121,20),(10,105,173),(19,24,158),(21,22,161),(12,89,128),(11,130,159),(17,112,150),(22,119,46),(24,145,35),(23,0,70),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,23,71),(18,36,3),(8,139,0),(16,6,72),(20,23,161),(14,14,13),(4,6,25),(3,16,1),(9,154,52),(10,122,13),(19,4,147),(21,75,44),(12,170,26),(11,100,132),(17,114,155),(22,86,15),(24,13,77),(23,0,71),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,5,9),(18,45,10),(8,94,122),(16,70,147),(20,24,163),(15,12,8),(5,66,131),(6,126,67),(9,84,147),(10,54,118),(19,48,2),(21,117,83),(12,45,68),(11,168,16),(17,69,102),(22,102,25),(24,4,71),(23,0,72),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,10,18),(18,88,82),(8,33,88),(16,102,5),(20,28,176),(15,6,16),(5,123,112),(6,50,38),(9,165,66),(10,112,11),(19,114,84),(21,16,160),(12,125,3),(11,162,37),(17,165,34),(22,134,72),(24,103,8),(23,0,73),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,41,43),(18,65,59),(8,109,160),(16,136,34),(20,139,99),(13,10,14),(5,53,43),(6,116,107),(9,33,105),(10,142,49),(19,44,1),(21,151,112),(12,168,48),(11,102,156),(17,44,79),(22,11,122),(24,34,101),(23,0,74),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,4,25),(18,92,89),(8,171,52),(16,89,166),(20,165,129),(15,73,83),(5,129,121),(6,70,59),(9,126,32),(10,67,138),(19,148,115),(21,55,19),(12,47,97),(11,44,99),(17,98,135),(22,154,92),(24,20,85),(23,0,75),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,29,82),(18,71,70),(8,8,64),(16,112,17),(20,76,47),(13,19,22),(5,63,61),(6,93,91),(9,99,3),(10,10,87),(19,25,166),(21,25,164),(12,111,1),(11,121,1),(17,16,54),(22,27,151),(24,147,40),(23,0,76),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,60,46),(18,53,52),(8,108,165),(16,58,135),(20,151,114),(15,2,14),(5,19,17),(6,34,31),(9,39,114),(10,168,76),(19,85,58),(21,152,113),(12,126,9),(11,155,38),(17,125,166),(22,101,39),(24,98,1),(23,0,77),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,8,13),(18,96,97),(8,152,42),(16,1,77),(20,71,44),(14,31,32),(4,28,29),(3,11,12),(9,130,37),(10,29,107),(19,14,154),(21,78,47),(12,13,65),(11,93,150),(17,18,56),(22,2,112),(24,15,81),(23,0,78),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,79,43),(18,101,104),(8,104,158),(16,69,151),(20,72,45),(15,49,57),(5,137,3),(6,97,100),(9,57,131),(10,131,34),(19,55,13),(21,120,89),(12,58,115),(11,161,43),(17,143,10),(22,14,127),(24,7,74),(23,0,79),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,54,21),(18,58,60),(8,140,31),(16,49,126),(20,121,83),(15,54,62),(5,24,26),(6,92,95),(9,70,143),(10,14,95),(19,162,135),(21,8,144),(12,16,70),(11,74,138),(17,30,63),(22,111,50),(24,166,59),(23,0,80),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,12,55),(18,137,16),(8,32,110),(16,30,114),(20,61,38),(14,1,7),(4,34,12),(3,6,18),(9,140,56),(10,16,102),(19,47,7),(21,158,128),(12,129,35),(11,49,129),(17,142,13),(22,34,169),(24,149,42),(23,0,81),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,16,25),(18,125,152),(8,18,103),(16,106,23),(20,134,98),(13,37,45),(5,134,70),(6,71,127),(9,75,157),(10,89,3),(19,35,173),(21,27,0),(12,133,49),(11,114,15),(17,83,130),(22,114,68),(24,150,43),(23,0,82),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,38,55),(18,120,146),(8,153,72),(16,43,132),(20,6,147),(15,3,21),(5,107,36),(6,69,130),(9,43,129),(10,98,9),(19,165,140),(21,9,147),(12,32,118),(11,70,157),(17,93,137),(22,20,156),(24,169,63),(23,0,83),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,86,85),(18,34,113),(8,43,149),(16,26,123),(20,119,89),(14,20,28),(4,20,14),(3,33,26),(9,118,41),(10,100,17),(19,54,18),(21,159,137),(12,148,80),(11,35,148),(17,43,89),(22,121,88),(24,153,47),(23,0,84),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,70,82),(18,38,117),(8,58,167),(16,93,14),(20,141,106),(15,85,20),(5,11,130),(6,129,109),(9,111,34),(10,101,18),(19,126,99),(21,20,174),(12,165,91),(11,145,76),(17,133,7),(22,129,97),(24,108,14),(23,0,85),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,10,18),(18,15,82),(8,133,75),(16,125,46),(20,60,42),(13,3,21),(5,83,65),(6,65,48),(9,148,76),(10,128,52),(19,56,21),(21,154,125),(12,30,137),(11,86,12),(17,12,60),(22,6,148),(24,36,106),(23,0,86),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,1,62),(18,21,91),(8,35,141),(16,104,27),(20,12,158),(13,12,24),(5,89,81),(6,39,16),(9,45,139),(10,171,92),(19,40,5),(21,29,7),(12,155,85),(11,107,42),(17,159,36),(22,24,0),(24,154,48),(23,0,87),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_4 : List ℕ := [1554975, 1555365, 1562925, 1563429, 1563555, 1564523, 1564815]
private def rows_ok_4 : PLift (checkRows orbitTable list_4 [
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,26,21),(18,6,79),(8,131,79),(16,48,145),(20,80,54),(15,81,19),(5,55,42),(6,119,106),(9,155,81),(10,156,79),(19,96,73),(21,155,127),(12,166,101),(11,140,77),(17,92,141),(22,96,62),(24,102,9),(23,0,88),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,50,18),(18,54,128),(8,130,74),(16,64,155),(20,9,155),(15,39,66),(5,33,25),(6,43,36),(9,6,98),(10,116,43),(19,64,30),(21,123,97),(12,92,40),(11,144,82),(17,110,161),(22,10,155),(24,11,78),(23,0,89),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,57,25),(18,99,43),(8,77,36),(16,86,20),(20,18,173),(15,33,67),(5,99,0),(6,101,4),(9,87,16),(10,5,109),(19,131,107),(21,24,6),(12,11,141),(11,139,98),(17,35,80),(22,38,18),(24,111,18),(23,0,90),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,83,51),(18,73,20),(8,147,115),(16,117,53),(20,116,93),(13,26,44),(5,18,76),(6,30,81),(9,122,58),(10,38,139),(19,60,29),(21,156,133),(12,51,14),(11,78,41),(17,81,134),(22,89,66),(24,39,113),(23,0,91),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,49,32),(18,103,50),(8,40,1),(16,74,7),(20,148,122),(15,25,50),(5,101,10),(6,122,23),(9,49,149),(10,129,64),(19,160,142),(21,58,40),(12,102,63),(11,11,158),(17,138,23),(22,52,37),(24,23,91),(23,0,92),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,54,21),(18,109,60),(8,25,159),(16,159,91),(20,56,36),(14,6,19),(4,23,0),(3,23,5),(9,53,153),(10,97,27),(19,27,0),(21,81,57),(12,67,38),(11,65,29),(17,59,106),(22,79,57),(24,21,88),(23,0,93),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,31,51),(18,116,67),(8,142,114),(16,62,157),(20,57,37),(15,75,24),(5,113,35),(6,8,76),(9,146,82),(10,23,127),(19,68,42),(21,126,100),(12,114,83),(11,137,104),(17,11,62),(22,93,73),(24,12,83),(23,0,94),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rows_ok_0.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_1.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_2.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_3.down) (checkRows_sound orbitTable_ok rows_ok_4.down))))

end A249609CertH1

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 :=
  A249609CertH1.all_rows
