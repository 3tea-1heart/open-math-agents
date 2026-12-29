import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

/-!
# Shared-orbit binary long-division parity certificate for `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2`

Verifies all 88 column-22 residue rows in `H2` via folded `2^22`-bit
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

private def checkOrbitW (w : ℕ) (o : Orbit) : Bool :=
  let base := twoPow w
  decide (0 < o.1) && decide (o.2.1 < o.1) &&
    ((pick o.2.1 o.2.2 o.2.2.length).2.1 == o.2.1) &&
    checkPathQM o.1 (base / o.1) (base % o.1) (0, o.2.1, 0) o.2.2

private theorem checkOrbitW_sound {o : Orbit} (h : checkOrbitW exp22 o = true) : OrbitValid o := by
  unfold checkOrbitW at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨h1, h2, checkPathQM_sound h4, h3⟩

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
  (45479,6610140478,0), (46440,4950784721,1), (52920,2331868421,1), (53039,8443381888,1), (54000,8617267541,1), (60599,193795543,1),
  (61560,2200922606,0), (68040,9664834061,1), (68159,2027036953,0), (69120,5867405426,0), (75600,3248489126,0), (75719,3860278363,0),
  (76680,9533888246,0), (83160,6914971946,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 310368497518, [
  (471539,171053394359,0), (863100,28054850518,1), (975539,43168906859,0), (1095239,318189681734,0), (1417500,129947680018,0), (1644300,302280667768,0),
  (2128439,271598252234,0), (2280600,206920316143,0), (2494800,50313664018,0), (2778300,86086757143,1), (3912300,229179129643,0), (6992039,43514540609,0),
  (7591500,350116378768,1), (8725500,133922468143,0), (12770100,93379629268,1), (13324500,195272458768,1), (13733039,309134077484,1), (14885939,178277139734,1),
  (15819300,294503908393,0), (18552539,74275944359,1), (18672239,349296719234,1), (21406439,50738285984,0), (23184000,161918801893,1), (24285539,236378173109,1),
  (25231500,260597237518,0), (26945100,85602869893,1), (27216000,151722606268,0), (27228600,121375963018,1), (27499500,187495699393,0), (28860300,143634776518,1),
  (29609039,232921835609,1), (29892539,71165240609,1), (32746439,47627582234,1), (33957000,84151208143,1), (35941500,334562860018,0), (36129539,105382981859,1),
  (37565939,172055732234,1), (39135600,186700741768,0), (40540500,36626567518,1), (41403600,113599203643,0), (42146039,105728615609,1), (42366539,139600723109,1),
  (42769739,252864902984,0), (43802939,206273473484,1), (47848500,40601355643,0), (48132000,76374448768,0), (49006739,287082644234,0), (50039939,240491214734,1),
  (50084039,247265636234,0), (50323439,78734619734,0), (51313500,318145256893,1), (52176600,35831609893,1), (54444600,322016354893,0), (54620039,174164098109,1),
  (54903539,12407503109,0), (55407539,243809298734,1), (56560439,112952360984,1), (59943539,170707760609,1), (60039000,141699227518,1), (60063239,86442252359,0),
  (61140539,46625244359,1), (61173000,284791600018,1), (61764239,193761531734,0), (65488500,310368497518,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 9792529478, [
  (132300,315367327853,1), (2116800,228267622853,1), (2696400,283810966478,1), (5538661,319508494306,1), (6105661,115757398681,1), (6464761,286120274056,0),
  (8858761,224251832806,1), (9072000,176215180103,1), (10433761,297007737181,0), (12165300,289099162853,0), (13734961,268423826056,1), (13740300,26071879103,0),
  (16701300,192667346603,0), (17721900,188934502103,1), (18276300,288926345978,0), (18863161,22436286181,1), (19222261,192799161556,0), (19348261,227362536556,1),
  (20273400,179602390853,1), (21490261,96367345306,0), (21698161,81539657431,0), (22654800,290654514728,1), (22680000,246206014478,0), (22812300,192494529728,0),
  (24791461,67783434181,1), (25773300,359089997228,1), (26492461,175102713556,0), (27059461,330637901056,0), (29327461,234206084806,0), (29899800,86730602228,0),
  (29919661,181082177431,1), (31726800,97790882228,0), (32672761,289576611556,0), (33881400,249593225228,1), (34247761,3046232806,0), (34455661,347504828056,0),
  (34814761,158581420306,1), (36641761,300464074681,1), (37208761,96712979056,0), (38417400,153161408978,0), (38839500,306864737603,0), (42677161,87761064931,1),
  (42953400,56729592728,1), (43350300,254881421603,1), (43375500,210432921353,1), (44793000,45565622603,0), (47698261,99823682806,0), (50407261,124363679056,0),
  (50533261,158927054056,0), (53141461,299530863556,0), (53865000,211988273228,1), (53997300,158276788478,0), (56001661,149975139931,0), (56983500,280423755728,0),
  (57115800,226712270978,0), (58401000,115556456978,0), (58533300,61844972228,0), (58628761,223906199056,0), (59509800,315540144728,0), (60537661,316397790556,1),
  (60896761,127474382806,1), (61494300,228440439728,0), (63290761,65605941556,0), (65488500,9792529478,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 157910087528, [
  (238021,68253825256,0), (718441,200723391331,1), (805021,223789012756,0), (1036260,275402849453,0), (1300860,167979879953,0), (2817360,50908791203,0),
  (4234860,245327775578,0), (4378741,222740261206,0), (4945741,18989165581,1), (5935741,16816610581,1), (7392960,261024485453,1), (7913041,329955850456,0),
  (8770860,148895959328,1), (9026521,323331532756,1), (10372860,334402530578,1), (10471741,183239261206,0), (11038741,338774448706,0), (11294521,226899716506,0),
  (11889360,217331441828,1), (11928960,164592669203,0), (12924360,325070419328,1), (13167241,118531685581,0), (13608000,227900921903,1), (14042941,262937466331,0),
  (14129521,286003087756,1), (14868241,225850964956,0), (16159500,218568810653,1), (16310941,166505650081,0), (16464960,68160852953,0), (18144000,131469105653,1),
  (18578941,70073833831,0), (20670541,236634737956,1), (21528241,341885152456,1), (21996360,132206786828,0), (22351021,26259324631,0), (23149260,74762457578,0),
  (24052021,133578604006,0), (24930360,209554682453,1), (25773541,199306292956,0), (25924741,25210573081,0), (26267760,143197940078,1), (26800441,169616353831,1),
  (28192741,288065039956,1), (29068441,73184537581,1), (29635441,228719725081,0), (30803760,46766123828,0), (31027741,347168411206,0), (31903441,132287908831,1),
  (32485860,133762138703,0), (32624460,128819576078,0), (34002360,16691049953,0), (34041960,323238560453,0), (34285741,248564039956,0), (35108521,292224495256,0),
  (35339760,309620590703,0), (35604360,202197621203,0), (35721000,27260530028,1), (36553741,152132223706,1), (36757260,144753291953,1), (37021860,37330322453,0),
  (37943521,351327866506,1), (38538360,279545516828,1), (38577960,226806744203,1), (38839500,95696012528,1), (39249241,87424648081,0), (40124941,231830428831,1),
  (40140360,105765804953,1), (40257000,290114996903,1), (41517241,350279114956,1), (41557860,300184789328,0), (41696460,295242226703,0), (43113960,130374927953,1),
  (43844760,38989364453,0), (44676360,9333988703,1), (44793000,193683180653,1), (45342241,47923648081,1), (46093860,203752973078,1), (47610241,310778114956,1),
  (47649960,33943111703,0), (47911500,262118663153,1), (48433021,354438570256,0), (48645360,194420861828,1), (49020541,109095884206,1), (49329000,97251364403,0),
  (49587541,264631071706,0), (50161860,77349773078,1), (50629860,107321156828,1), (51855541,168199255456,0), (51880500,87919253153,0), (52185960,296797578578,0),
  (52573741,149638723081,0), (52916760,205412015078,1), (53181360,97989045578,0), (53449441,294044503831,1), (53865000,819548153,0), (54274741,256958002456,0),
  (54697860,340204239953,1), (54841741,53206906831,0), (55717441,197612687581,0), (56416500,350773720028,0), (56542741,160526186206,0), (57109741,316061373706,0),
  (57717360,1557229328,0), (59273460,191033651078,0), (61757521,57366362131,1), (62345041,171309959206,1), (63202741,276560373706,0), (63458521,164685641506,1),
  (64025521,320220829006,0), (65180041,230413330456,1), (65331241,56317610581,0), (65488500,157910087528,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 287367723568, [
  (1134000,71173812943,1), (1417500,106946906068,0), (2551500,250039278568,0), (3483900,40343282443,1), (3779820,5141966293,1), (4392299,275296862534,1),
  (4678200,21096420193,1), (5197320,184007431918,1), (5812200,164188792693,1), (5962619,6188399834,0), (6035400,3014837443,0), (6167700,43661366443,0),
  (6379319,145967625959,0), (7241519,82884528959,0), (8435700,329846111443,1), (8719200,6332921443,0), (9211799,40438729409,1), (10912799,147758008784,1),
  (11065619,328146237959,0), (12061019,207312678959,0), (12344519,45556083959,1), (12483119,237935829209,0), (13012319,319228887209,1), (13295819,157472292209,1),
  (13324500,172271684818,0), (14458500,315364057318,1), (14713319,67261883459,0), (17104320,249332210668,1), (17658900,32566523068,1), (17942400,68339616193,0),
  (17954820,356651490043,1), (18238320,33138300043,0), (18581519,79773825209,0), (19076400,211431988693,0), (19088820,140457579418,1), (19136700,49092753943,1),
  (19208700,252078517693,0), (19372320,176230672543,1), (19420319,250176201584,1), (19532819,191690033459,0), (20342700,35884607068,1), (21760200,214750072693,0),
  (21969299,306403900034,0), (24239819,15318068459,1), (24818519,113991566459,0), (25769819,225907774709,0), (26053319,64151179709,0), (26365500,21402552943,0),
  (27072299,269075455034,1), (27499500,164494925443,0), (28633500,307587297943,1), (28642619,359253275459,1), (29849400,133664394943,1), (30145320,98463078793,1),
  (30476819,49535809709,0), (30589319,350335924709,1), (30872819,188579329709,1), (30995820,205782358168,1), (31043700,114417532693,1), (31339019,345738995834,1),
  (32290319,98368920959,0), (32533200,136982478943,1), (33309299,303293196284,1), (33383700,244301758318,0), (33667200,280074851443,1), (34517700,28107847693,1),
  (34801200,63880940818,1), (34879619,34184733584,1), (35010299,51326192534,1), (36158519,110880862709,1), (36997319,281283239084,0), (39406500,229819704193,0),
  (39546299,337510937534,1), (42395519,145098603959,0), (42679019,342628292084,0), (42950700,179742311443,0), (43186320,306880230043,1), (43346819,257014812209,1),
  (44084700,322834683943,1), (45574200,345399630193,0), (46066799,209972083784,0), (46424700,93432626443,1), (47637119,300149904209,1), (48053819,80642847209,0),
  (48449819,219686367209,1), (49867319,129475958459,1), (50886299,334400233784,0), (52447500,78950572318,1), (53735519,141987900209,0), (54290819,114860588459,1),
  (54686819,253904108459,0), (55991700,28873179568,1), (56227320,156011098168,0), (56387819,1937104709,0), (57065400,334304786818,1), (57123299,9331691909,1),
  (57361320,299103470668,1), (57406799,206861380034,1), (58259700,315057924568,1), (58482900,153883969318,1), (58543200,350831017693,0), (58615200,194530498318,0),
  (58693619,99509512334,0), (58778820,118682653168,0), (58824299,116650971284,0), (58977119,297039200459,1), (59393819,77532143459,0), (59749200,337622870818,1),
  (59972519,176205641459,1), (60811319,346608017834,1), (60923819,288121849709,1), (65488500,287367723568,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 959572719449, [
  (22680,244608569549,0), (29279,637543521787,0), (45360,588341333924,0), (68040,932074098299,0), (90720,217109948399,0), (97319,623794211212,0),
  (113400,560842712774,1), (142560,95330340449,0), (165240,439063104824,1), (181440,533344091624,1), (188039,252562825687,0), (204120,877076855999,0),
  (233280,411564483674,0), (249480,505845470474,1), (256079,238813515112,1), (294840,134614084949,0), (317520,478346849324,0), (340200,822079613699,0),
  (346799,926279043862,0), (385560,450848228174,0), (408240,794580992549,0), (414720,1044032770124,0), (414839,912529733287,1), (437400,329068620224,0),
  (453600,423349607024,0), (460080,672801384599,0), (476280,767082371399,0), (482760,1016534148974,0), (505559,541298347762,0), (528120,645302763449,1),
  (544320,739583750249,1), (573599,527549037187,0), (589680,368352364724,1), (612360,712085129099,1), (635040,1055817893474,0), (657720,340853743574,0),
  (664319,156317651662,1), (680400,684586507949,0), (686880,934038285524,1), (703080,1028319272324,1), (709560,219074135624,1), (732359,142568341087,1),
  (777600,191575514474,1), (816480,629589265649,0), (839160,973322030024,1), (861840,258357880124,0), (891119,816284559262,0), (907200,945823408874,1),
  (936360,480311036549,0), (952560,574592023349,1), (975240,918324787724,0), (981839,445053173737,0), (1043280,890826166574,1), (1049879,431303863162,0),
  (1065960,175862016674,0), (1088640,519594781049,0), (1095120,769046558624,1), (1140599,60072477637,0), (1179360,835828924274,0), (1202040,120864774374,0),
  (1208639,46323167062,0), (1247400,808330303124,1), (1253880,1057782080699,1), (1276560,342817930799,0), (1299359,733788695812,1), (1321920,1030283459549,0),
  (1338120,65867532074,1), (1360800,409600296449,0), (1367280,659052074024,0), (1367399,720039385237,0), (1383480,753333060824,1), (1389960,1002784838399,1),
  (1406160,38368910924,0), (1428840,382101675299,0), (1435320,631553452874,0), (1458119,348807999712,1), (1474200,10870289774,0), (1496880,354603054149,0),
  (1526040,947787596099,1), (1526159,335058689137,1), (1542240,1042068582899,1), (1587600,670837197374,0), (1616879,1022524217887,0), (1632960,299605811849,0),
  (1655640,643338576224,0), (1678320,987071340599,0), (1684800,177826203899,1), (1684919,1008774907312,0), (1701000,272107190699,0), (1723680,615839955074,1),
  (1730160,865291732649,1), (1746360,959572719449,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 633338630537, [
  (884520,221605882187,1), (979981,1060099175899,1), (1487160,1066321929362,1), (2794381,780446908774,0), (5467500,291383411162,1), (6590160,100448414987,1),
  (9049320,400782418187,1), (10069920,423179485187,0), (10230181,798844499524,0), (11299381,75872509399,0), (13642020,501569219687,0), (13778100,935699035037,1),
  (14288400,946897568537,1), (15438481,616823891524,1), (18745020,613554554687,0), (19255320,624753088187,1), (22963500,59413788662,1), (23206381,598470739399,1),
  (23984100,81810855662,0), (24494400,93009389162,0), (25539181,392897660149,1), (25644481,1064765231524,0), (26608381,747784519399,1), (28066500,171399123662,0),
  (33412381,1046412079399,1), (34054020,949510559687,0), (34656660,716367757487,0), (38401981,546833057149,1), (38515381,192523900024,1), (39487381,1005084158149,1),
  (40824000,451362461162,1), (40848181,1064809670149,1), (41803981,696146837149,0), (41917381,341837680024,1), (42354900,484958061662,1), (43504981,770803727149,1),
  (45927000,563347796162,0), (46811520,151615047812,1), (46906981,920117507149,1), (48607981,994774397149,0), (49458481,1032102842149,1), (49571881,677793685024,0),
  (52517160,30457580612,0), (53824381,864435910024,1), (54602100,753722865662,0), (55112400,764921399162,0), (56133000,787318466162,0), (58708681,770848165774,0),
  (58927381,10547730649,1), (60215400,876906734162,0), (62723160,254428250612,1), (63811681,994818835774,0), (64030381,234518400649,1), (64672020,543563720312,1),
  (64767481,626156002774,0), (65002381,1047078658774,1), (66468481,700812892774,0), (66581881,346503735649,1), (69775020,655549055312,1), (70105381,193190479399,0),
  (72421981,962112007774,1), (72462600,67812688787,0), (73857420,745137323312,1), (74017681,364901326399,0), (74236381,682459740649,0), (74878020,767534390312,1),
  (80189881,943758855649,0), (80583660,646376923112,1), (82012500,893304586787,0), (86751000,381371626787,1), (88281900,414967227287,0), (89545381,276512901274,0),
  (90395881,313841346274,1), (91854000,493356961787,0), (93341160,926340260612,0), (94429681,182925157024,0), (94534981,854792728399,1), (95385481,892121173399,0),
  (95620381,235184980024,0), (95800320,148815414437,1), (97086481,966778063399,1), (97199881,612468906274,1), (98444160,1038325595612,0), (99873000,207394409912,1),
  (100903320,260800749437,0), (102060000,717327631787,1), (103039981,150218329024,0), (104635681,630866497024,0), (104740981,224875219024,1), (104854381,948424911274,1),
  (106142400,806915899787,1), (109843981,448845889024,0), (109957381,94536731899,0), (110079000,431365079912,1), (110929381,907096990024,1), (111201660,240430083737,0),
  (113245981,598159669024,0), (114681420,563161153937,0), (114817500,997290969287,1), (118348981,822130339024,0), (118899900,9020387912,0), (119920500,31417454912,0),
  (120049981,896787229024,1), (120163381,542478071899,1), (122836500,711328417412,1), (125152981,42899049649,0), (125908020,809528890937,0), (126003481,80227494649,1),
  (127939500,823313752412,0), (128595600,221792524412,0), (128969820,876720091937,1), (129105900,232991057912,0), (132678000,311380792412,1), (133657981,416183499649,0),
  (134165160,744364091237,0), (135472381,136531232524,1), (136322881,173859677524,0), (137781000,423366127412,1), (138023881,248516567524,0), (141312481,752139504649,0),
  (142747920,101221647062,0), (143126881,472487237524,1), (143768520,123618714062,0), (145800000,137403575537,1), (146830320,190809915062,0), (147987000,647336797412,1),
  (150562681,490884828274,0), (150667981,84893550274,1), (151423020,291596716562,0), (151631881,845771687524,0), (152025660,58453914362,1), (153332881,920428577524,1),
  (156526020,403582051562,1), (157036320,414780585062,0), (157128660,170439249362,0), (158435881,66540398149,0), (159172981,458178000274,0), (159213600,893704534412,0),
  (160608420,493170319562,0), (160873981,532834890274,1), (161629020,515567386562,0), (164826900,1016888402912,1), (165871681,84937988899,1), (166827481,794134005274,1),
  (166940881,439824848149,1), (167062381,137197811899,1), (167334660,394409919362,0), (168641881,514481738149,1), (168763500,641337583037,0), (169793820,694743922562,0),
  (173365920,773133657062,1), (173744881,738452408149,0), (174481981,52231160899,0), (174522600,151801690037,1), (174716881,473153816899,0), (176077681,532879328899,0),
  (177146881,887766188149,1), (181399381,1074408413149,1), (182371381,809109821899,0), (183708000,353375293037,0), (183732181,868835333899,1), (184592520,1019501394062,0),
  (186624000,1033286255537,0), (187239481,612157835899,1), (187654320,8833745687,0), (189790981,724143170899,1), (190025881,67206977524,1), (191386681,126932489524,0),
  (192247020,109620547187,0), (192383100,543750362537,0), (192455881,481819348774,1), (192893400,554948896037,0), (196465500,633338630537,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 1223973980776, [
  (4694760,2946868359751,0), (8520120,1356655864726,0), (12303900,3122747549776,0), (23053259,2520113443313,0), (23247119,2784609176738,1), (26380620,670745687851,0),
  (28893359,760388331938,1), (29573759,932099178938,0), (29952720,2473709581351,1), (31672739,1030669974338,1), (35721000,3085730175151,1), (38684520,2569519256851,1),
  (45910919,2037062626988,0), (51013919,91317431363,1), (56116919,1379148783863,0), (59632319,2266321493363,0), (65673720,1101889227601,0), (69060600,511933892401,0),
  (70024500,2076306808276,0), (75596220,1798686867601,0), (82474859,1348311340688,1), (83155259,1520022187688,0), (84799559,1934990067938,0), (89302500,1027999644526,1),
  (89902559,3222821420438,1), (90357239,2906424335588,0), (93997260,2750894023501,1), (95005559,1277076224813,0), (97822620,1160681528476,1), (101606400,2926773213526,0),
  (104595419,679240440113,0), (113213819,2854244502113,1), (117126119,608005324238,1), (125023500,2889755838901,1), (129177720,2974532885101,0), (137115720,1591825068226,0),
  (140616119,68964802988,0), (142884000,2203845662026,1), (145847520,1687634743726,1), (146262359,1278320506313,1), (148587059,1864999233563,0), (149041739,1548602148713,1),
  (154144739,2836433501213,1), (160744500,1517935485151,0), (163279919,2554994801363,1), (163708020,1001724566851,0), (165439260,7253316001,1), (175810619,2483759685488,1),
  (176223600,2863625927401,1), (177001319,2784253667738,1), (177187500,1194422295151,1), (182759220,916802354476,0), (183299760,2554919687251,1), (187125120,964707192226,0),
  (190908900,2730798877276,0), (194084100,2177715750526,1), (194197619,656887811738,0), (201658259,2324139107063,1), (207271559,507177046688,1), (207726239,190779961838,1),
  (208557720,2081760908851,0), (217289520,2177570584351,0), (221964419,1197172614488,0), (224289119,1783851341738,0), (227067419,2485003966988,1), (229392119,3071682694238,0),
  (234495119,1125937498613,1), (244278720,709940555101,0), (247665600,119985219901,1), (247779119,1244810820488,1), (250047000,1321961148901,1), (252882119,2532642172988,1),
  (254201220,1406738195101,1), (255239759,2912062115813,1), (262350900,3220734717901,0), (266490000,998447958901,0), (266863259,2611879203938,0), (271513739,120789127463,1),
  (272602260,2358945351001,1), (276616739,1408620479963,0), (280211400,2534824541026,0), (282973619,426029154863,0), (283386600,1981741414276,1), (284350500,312537782026,0),
  (290462760,1673035174126,1), (297860220,1885786572601,1), (306463619,3120565181738,1), (308821259,266408576438,0), (315341759,1911970860188,1), (316669619,2462651338613,0),
  (319027259,2842071281438,1), (321489000,1811896989526,0), (325643220,1896674035726,0), (326183760,301214820376,1), (329970359,2370177522563,0), (330198239,1996543488713,1),
  (337932000,1488383799526,0), (339349500,1125986812651,0), (341658119,2301783516113,1), (344044260,2848881191626,1), (346761119,356038320488,0), (360173520,3157442265601,0),
  (360709319,642534135863,1), (370251119,3050574347363,1), (372689100,1785767078026,0), (373653000,116563445776,0), (375354119,1104829151738,0), (377711759,1484249094563,0),
  (379129259,1841980025813,1), (383325059,2900863582313,0), (387374400,1652940027901,0), (390549600,1099856901151,1), (392931000,2301832830151,0), (397625760,791150661001,1),
  (400342619,943961329238,1), (405234900,967029851026,1), (410548619,286047486113,1), (414945720,1700699699476,0), (419393819,2518288497113,0), (422883720,317991882601,1),
  (426190259,784340750813,1), (427234500,1292409463276,1), (428652000,930012476401,1), (431615520,413801558101,0), (432710759,2429903034563,1), (432806220,1014789522601,0),
  (433346760,2652906855376,0), (437813759,484157838938,0), (442236359,1600278344438,1), (445095000,606499286401,1), (455032620,376784183476,1), (455221739,1212646143713,1),
  (459027119,2819715690488,1), (464130119,873970494863,1), (467336520,2275557752476,1), (469067760,1281086501626,1), (472975319,3106211505863,1), (478078319,1160466310238,1),
  (480816000,2468255480776,1), (486928260,595176324751,0), (489977759,714349916438,0), (491395259,1072080847688,0), (494325720,807927723226,1), (494537400,771055514776,0),
  (495817859,2188201353188,1), (496498259,2359912200188,1), (497712600,217972388026,0), (500094000,1419948317026,0), (504248220,1504725363226,0), (504788760,3142842696001,0),
  (506023859,1530287510063,1), (508803239,1800569152463,1), (512397900,85145337901,1), (517954500,734038140151,1), (520918020,217827221851,0), (522108720,818815186351,0),
  (522814619,2749724856113,1), (523041419,2806961805113,1), (526556819,460557966488,0), (527917619,803979660488,0), (528144419,861216609488,1), (535815000,48127963276,1),
  (554502359,830379166313,1), (556639020,2079583416226,1), (562384739,2388492161213,0), (564708359,172465323188,0), (565979400,1260991355401,0), (567487739,442746965588,1),
  (571536000,1909884157651,1), (572590739,1730578318088,1), (576622919,161308265738,0), (580056120,2042566041601,0), (581499119,1391902669238,0), (581725919,1449139618238,1),
  (583839900,575081178526,1), (589396500,1223973980776,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 1319386990399, [
  (2482499,955918727387,1), (11981639,1858997502062,0), (12020400,974409944524,0), (14162699,3162651967637,1), (14480219,1301331271787,1), (25008480,268135027099,0),
  (25502699,1820383299512,1), (25774740,3074869694374,0), (27770580,308707491724,0), (37875600,415416480649,1), (43363199,2212331972012,0), (48028680,919205321974,0),
  (54602100,2330054638774,1), (56063999,2131764744887,0), (58418939,2878064050562,1), (60498900,330494268274,1), (64047240,2906891691874,0), (71146080,3136337200474,1),
  (73501139,1771897797062,1), (73924499,2523713417387,1), (81251100,9469641274,1), (88980239,3189445495937,1), (91361639,2163846469562,0), (92181899,2205799494137,0),
  (92874600,2162076636274,0), (93898980,1905920551474,0), (94665240,1479078670624,0), (96661080,1946493016099,1), (96944699,154601441387,1), (97977600,1924107799399,0),
  (98771400,162516265774,1), (101284139,585164316437,1), (116919180,2556990846349,1), (119144639,977112988937,1), (121325699,2280767454512,1), (121643219,419446758662,1),
  (137005139,1369061661437,0), (140036580,1540546176724,0), (142561739,1131714965312,1), (145366499,857931559262,0), (150141600,1647255165649,1), (155244600,1409286328774,1),
  (155641500,2145278836024,1), (163526580,1676972755474,1), (172726139,2152959006437,1), (174907199,223036923887,0), (175224719,1595292776162,1), (178282739,1915612310312,0),
  (179625600,1350182957524,0), (180649980,1094026872724,0), (181087499,1641828904262,1), (188515080,896630500474,0), (189041580,487128571099,0), (194144580,249159734224,0),
  (198524639,1281961956437,0), (198620100,1003339489399,1), (199017000,1739331996649,1), (199344899,1323914981012,0), (206931240,2710917355624,1), (210628199,1006934268887,1),
  (216385139,1673910628937,1), (219163439,3172025554937,0), (221968199,2898242148887,1), (224791740,261238152499,1), (226787580,728652497974,0), (228488699,1398882941387,0),
  (229185180,555252983224,1), (231864239,3091458327812,1), (234245639,2065859301437,1), (237023939,330397679312,1), (237520080,3076789442974,0), (239828699,56614273262,1),
  (249724739,249830452187,0), (250306740,2304970516249,0), (254643480,2493843560224,0), (255409740,2067001679374,0), (257689199,448562945762,0), (259515900,750439274524,0),
  (264527219,321459590537,1), (270389999,367995718637,0), (272560680,149306143849,0), (275549699,840511618262,1), (275792580,2908811440474,0), (277663680,3144913855099,1),
  (280268100,429414647524,0), (280895580,2670842603599,0), (282387719,713408263037,0), (287827139,8128770812,0), (288250499,759944391137,1), (293410199,1232460290762,0),
  (298018980,2087896720849,1), (298785240,1661054839999,0), (300781080,2128469185474,1), (302891400,344492435149,0), (306507899,442030467887,1), (311283000,2971170681649,1),
  (317791199,125049755762,0), (319168080,2502864601099,1), (322509600,1154208621274,0), (329131199,2016357635762,0), (341408639,1183974788312,0), (349786080,1075051579849,1),
  (353829719,2281202953037,1), (354261600,1829231335024,0), (356887739,2601522487187,1), (365885100,748261781899,1), (366909480,492105697099,1), (367675740,65263816249,0),
  (371690219,2673151625537,1), (371781900,1982277959524,0), (374748239,2993471159687,1), (376884900,1744309122649,1), (377129639,1967872133312,1), (377949899,2009825157887,0),
  (382712699,3192203653262,0), (393161580,669104740474,1), (395810399,2401773830387,1), (400573199,350575777637,0), (410284980,86158857724,0), (415628939,1016307856187,1),
  (418433699,742524450137,1), (420260400,1338362283274,1), (424954199,2476741790762,0), (425271719,615421094912,1), (436294199,1134473122637,1), (436537080,263157901099,1),
  (441012600,1017337656274,0), (443132219,1007369767412,0), (446190239,1327689301562,1), (449391899,344043299762,0), (454426740,2486946685624,1), (461525580,2716392194224,0),
  (462052080,2306890264849,1), (466855499,1445854568012,1), (467252399,735991972262,1), (472027500,325517142274,1), (476354639,2348933342687,0), (476680680,331282313224,0),
  (478535699,419011260137,1), (478853219,1791267112412,1), (479912580,3090787609849,1), (483254100,1742131630024,1), (484292639,1085987620187,0), (484715999,1837803240512,0),
  (487070939,2584102546187,1), (489150900,2976147807649,0), (494215139,2740882015187,0), (497802240,2080999846249,0), (499798080,2548414191724,0), (505427580,1900943425474,1),
  (510530580,1662974588599,1), (515006100,2417154343774,1), (520056180,3158912021974,0), (522550980,1317997542724,1), (522791939,134423343062,1), (525596699,3094216485137,0),
  (527653980,1080028705849,1), (528420240,653186824999,0), (543457199,252588609512,0), (545571180,1969067837599,0), (550295219,125485254287,1), (553906080,1257027749224,0),
  (556157999,172021382387,0), (558778500,2747200011649,1), (565657139,1075100157062,1), (565926480,912050703349,1), (568155719,517433926787,1), (570005100,930237951274,0),
  (571029480,674081866474,1), (571213739,837753460937,1), (571795740,247239985624,0), (574018499,563970054887,1), (574415399,3087684007262,0), (585698699,2770703295137,1),
  (586016219,909382599287,1), (589396500,1319386990399,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 6237678518314, [
  (356220,10114303695739,0), (536760,9246890373964,0), (850381,2103608174153,1), (1869181,8683892134403,0), (3096720,11071363549489,1), (4190400,5229973444939,1),
  (5103000,13334749123939,1), (5359381,3895447598528,1), (7627381,11760862030403,1), (8235000,4419842498314,0), (8504881,9382654949153,0), (9145681,2975232302528,1),
  (9293400,12327044050564,0), (9711720,11448795604489,1), (9996181,670200823778,0), (11224681,11352875951903,1), (12452220,12405855458239,1), (13013881,11174494373528,1),
  (14714881,6564431416028,1), (14910181,1364406210653,1), (16343100,7444690824814,1), (17546760,208740628339,0), (18879181,4619757685028,1), (19729681,2314726206278,1),
  (20202181,1034153162528,1), (21446100,529596388564,0), (22649760,7305811233964,0), (23219881,11538446712278,1), (25245000,9393857794564,1), (26289781,3218380708028,0),
  (26365381,3013489021028,0), (27856681,8313199937528,0), (28707181,6008168458778,1), (30304260,10945334621464,0), (30874381,4805328445403,1), (31724881,2500296966653,1),
  (31824720,9507716464489,0), (31920181,11312436803153,1), (34794781,8192396004278,0), (34870381,7987504317278,0), (37212181,10982183755028,1), (39659760,12279826530214,1),
  (39668220,3549681881989,1), (40425181,2274287057528,0), (40761900,11720456819314,1), (43299781,13166411300528,0), (44016181,6554096966903,0), (44150281,10861379821778,0),
  (44771220,10646752487614,1), (44866681,4249065488153,1), (46567681,13651167572528,0), (47884381,741193996028,1), (49780681,4943270875028,1), (51804781,4128261554903,1),
  (52255620,504613981114,1), (52655281,1823230076153,1), (53371681,9223080784403,1), (53519400,8444885770564,1), (56678220,8523697178239,0), (57358620,7601684586739,1),
  (58285681,9917286171278,1), (58417020,1496721097114,1), (59040720,651542888239,1), (59136181,7612254692528,1), (60309781,9102276851153,1), (61772760,10338747390214,1),
  (62010781,4492213893653,1), (62727181,11892064601903,1), (62874900,9779377679314,1), (63520020,8593791702739,1), (64143720,7748613493864,0), (64988881,10433109979778,0),
  (66790681,879136425653,0), (66875760,3423652953964,1), (71442000,7511511703939,1), (71978760,10520723559589,0), (73493881,1394960234153,1), (74574000,12608770120189,0),
  (76050720,5625558184489,0), (78170281,2733110923028,0), (79020781,428079444278,1), (79471620,5660605446739,1), (81153720,12722628790114,1), (81998881,6368975530403,1),
  (82849381,4063944051653,1), (83885760,8397668250214,0), (83929500,13943262028939,1), (84987900,7838298539314,1), (85633020,6652712562739,0), (87391681,1094811885653,1),
  (87785100,8718524010439,0), (89032500,7028167592689,0), (90090900,923204103064,0), (90503881,11342990826653,0), (91354381,9037959347903,0), (92305681,1789017272528,1),
  (95180281,12681141515528,0), (96687000,10667690980189,0), (99008881,2304841081028,0), (99859381,14011974644153,0), (101584620,3719526306739,1), (102910500,6904924472689,0),
  (103266720,10781549650114,0), (103685281,3642991769903,1), (106042500,12002182888939,1), (107100900,5897219399314,1), (108836881,3693251854778,0), (109214881,2668793419778,1),
  (110166181,9432016386278,1), (111145500,5087088452689,0), (115668000,3629353423939,1), (117101520,6046125331489,0), (117341881,8667267151028,0), (118800000,8726611840189,1),
  (121545781,11285990883653,0), (125023500,4963845332689,1), (125374381,909690449153,1), (125846881,13641282447278,1), (126224881,12616824012278,0), (128120220,9797530363864,0),
  (128155500,10061103748939,1), (129213900,3956140259314,1), (130126500,12060915938314,1), (133214760,11612580575839,0), (133223220,2882435927614,1), (133258500,3146009312689,1),
  (134351881,4603132701653,1), (135202381,2298101222903,0), (137114100,11933436336064,0), (142856881,9577147997903,1), (144317520,11202116797114,1), (144557881,4967085040403,1),
  (146469600,13267928244814,0), (150268500,8120024608939,0), (150913620,6934438632364,0), (151972020,829475142739,0), (152212381,12246131815403,0), (153062881,9941100336653,1),
  (154959181,131012173778,0), (155327760,9671501435839,1), (155336220,941356787614,0), (156429900,9112131724939,1), (159227100,9992357196064,1), (160474500,8302000778314,0),
  (161327520,2163967051489,1), (161567881,902950591028,0), (161594881,829774988528,0), (163464181,5105027470028,0), (169222381,8181997366028,0), (170099881,5803790284778,1),
  (172381500,6178945468939,1), (172819681,7774011287528,0), (173685600,4411754668564,1), (174352500,8178757658314,1), (177484500,13276016074564,0), (177727381,13156012662278,0),
  (178542900,7171052584939,1), (179455381,8472774102278,1), (179455500,1263663222064,0), (180305881,6167742623528,1), (180474181,1040893020653,0), (181340100,8051278056064,1),
  (182175181,10442995105028,0), (182543760,815327859589,0), (183440520,222887911489,1), (183964381,10264613526653,1), (186232381,4117862916653,0), (187082881,1812831437903,1),
  (187485120,13424922006739,1), (187960381,13446789398528,1), (188543520,7319958517114,1), (188601181,7039366751903,1), (189167220,6474780308239,0), (190302181,2429303794403,0),
  (191899260,2149819768339,0), (196465500,6237678518314,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 5359213211749, [
  (21719,3827302868087,1), (1587600,3207850498249,1), (2195219,19283027462,1), (4527180,12925198213324,0), (6284880,10543332351949,0), (7654500,8998736599249,0),
  (7811100,1446821853874,1), (9630180,6010103777074,0), (10943100,4542342406999,0), (10952219,313590165587,0), (16046100,11639413012624,0), (16653719,11241146805587,1),
  (18039719,2517523772462,1), (18732719,5161794776837,1), (20568600,12183415846999,0), (21756719,7783599587462,0), (23700600,1266771358249,1), (24065219,3216864289337,1),
  (24248700,9865482354124,0), (29663219,1648082074337,1), (29924100,13517907755749,1), (30256740,2791558346974,0), (31743180,4069024637074,1), (32475719,9195118446212,0),
  (32498219,13739387550587,1), (33056100,2601263266999,0), (33500880,1687158775699,1), (34797719,12959810627462,0), (35027100,6602813319499,0), (35364719,12575638714337,1),
  (37006200,6589911305374,0), (38159100,9698333872624,1), (38294219,12926111336837,1), (38523719,426563025587,0), (39123000,8392149367999,1), (41155380,5326682163199,0),
  (43626719,10981180849337,0), (44226000,1477054931749,1), (46361700,7924403214124,0), (46934219,6404817182462,1), (48374219,2982573983087,0), (49224719,9412398634337,0),
  (49697219,6756894533087,1), (50510880,6661174071949,0), (52369740,850479206974,0), (52752719,10135810073087,0), (55169100,660184126999,1), (56596680,3085005350824,1),
  (59318280,13409120026699,0), (61699680,10182075956449,0), (64421280,6494025590449,0), (65375100,842160296374,1), (65645219,7739309091212,1), (65667719,12283578195587,1),
  (65856719,2814077529962,0), (66518219,4701237804962,0), (67935719,10746890543087,1), (67967219,11504001272462,0), (68474700,5983324074124,0), (68817719,3921660881837,1),
  (71463719,11470301981837,1), (72314219,3887961591212,0), (72623880,4720094931949,1), (73577700,13080394679749,0), (76796219,9525371494337,1), (77282100,12731270028874,0),
  (77726880,11817165537574,0), (79253100,2720655039499,1), (79585740,6006470672599,0), (82385100,5816175592624,1), (83812680,8240996816449,0), (84356100,9817725645124,0),
  (84567719,4148569438712,1), (85206719,1491460609337,1), (85229219,6035729713712,1), (86534280,4552946450449,1), (88095719,4871980877462,0), (88941240,7340962581349,1),
  (88946219,11301805528712,0), (90587700,4042244934124,0), (92105219,13164894881837,1), (93198719,1414433659337,0), (94044240,425868145099,0), (101105219,9291081188087,0),
  (101366100,779575899499,1), (103278719,5483061347462,1), (103940219,7370221622462,1), (105483719,2432152236212,1), (106239719,6590644699337,0), (106469100,7876646505124,0),
  (107657219,12636297437462,0), (108647280,2611867310449,0), (109601100,10972167058249,1), (110565000,9665982553624,1), (110816219,487221748712,1), (111054240,5399883441349,0),
  (112700700,2101165794124,0), (115919219,11041839572462,0), (116157240,12496954046974,0), (117643680,13774420337074,1), (117737219,2692760083712,0), (118376219,35651254337,0),
  (121548719,10230168086837,0), (122840219,13247377907462,0), (123811740,2124312392599,0), (124194719,3766644144962,1), (125298180,3401778682699,0), (125801219,342796217462,0),
  (126368219,13970789346212,1), (126611100,1934017312624,1), (127092719,3360006038087,1), (127218719,6388448955587,0), (128038680,4358838536449,1), (129527219,1821713657462,1),
  (133167240,3458804301349,1), (134653680,4736270591449,0), (137087219,1370143163087,0), (137298719,10457076643712,1), (137394180,5693330445199,0), (139377719,4377724614962,0),
  (139916700,7257157259749,0), (140700719,8152045164962,1), (140826719,11180488082462,0), (141551219,569704774337,0), (141677219,3598147691837,0), (143063219,8886689700587,1),
  (144065880,5993928117574,1), (145929719,7722940864337,1), (149088719,9586030217462,0), (149168880,13090998723199,0), (152396219,5009666550587,1), (155280240,1517725161349,1),
  (156648719,9134459723087,1), (156671219,13678728827462,0), (156766680,2795191451449,1), (157976280,5826779636074,0), (158939219,12142041174962,0), (159894000,12880894879249,0),
  (160262219,1904196683087,0), (160383240,8614795766974,1), (162029700,5316078119749,1), (162467219,12865452613712,0), (163547219,6795728953712,0), (164610180,10849321910824,1),
  (165486240,1699701330724,1), (169249500,203221746124,1), (169713180,3934227474574,0), (171281880,11149919583199,0), (172808100,2053409085124,1), (174279719,2526510249962,0),
  (174720719,13126060461212,1), (175940100,5148929638249,1), (176232719,7430880345587,0), (176925719,10075151349962,1), (177393240,13588811063224,1), (177776219,2492810959337,1),
  (179099219,6267131509337,1), (181620180,1811172165199,1), (182007000,10939815739249,1), (182258219,8130220862462,0), (183108719,547880471837,1), (183982680,7951182917074,1),
  (184142700,3374998979749,1), (185295600,6483421546999,0), (187361219,4672673644337,1), (189085680,1036088480824,1), (189245700,10472069585374,0), (189818219,7678650368087,1),
  (190029719,2753418806837,0), (190398600,13580492152624,0), (192959219,3103891429337,0), (192990719,3861002158712,1), (194282219,6878211979337,1), (194408219,9906654896837,0),
  (194547780,12317263010449,0), (196465500,5359213211749,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 21970076198186, [
  (3640021,19450288147522,0), (18370800,16729162520186,1), (35788921,1107090274522,0), (37319821,17048202711772,1), (38850721,7767418073647,1), (41334300,10178020422686,1),
  (67359600,19567990762436,0), (70999621,14646117276022,0), (93384900,3736064026811,1), (106210321,2963247202147,1), (111755700,23717047424186,0), (137781000,7885120688561,1),
  (142951921,7221489565522,1), (176506353,16278347025637,1), (189831600,1443164292686,1), (196533421,10278689211022,1), (230087853,3285248532262,0), (230213221,7876603775272,1),
  (231165900,14873005592561,1), (257191200,24262975932311,1), (260253000,14982191294186,1), (265423921,21415630776772,0), (266954821,12134846138647,0), (275562000,19022062254311,1),
  (286278300,24372161633936,0), (302165521,451976064772,1), (303696421,16393088502022,1), (337250853,2520948620887,0), (353637900,21970076198186,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 330463783766, [
  (2075220,6090616131716,0), (4211881,4305041265757,0), (5137020,22031728568966,1), (7273681,10965369064882,1), (12308641,24720341120707,1), (14424480,4809503899316,0),
  (16050841,21651009730582,1), (33985980,5767911724691,1), (39422581,17844068267257,1), (40449780,14199474239066,0), (44457541,6377143247707,1), (46471320,10239672793466,1),
  (47519341,13037471046832,0), (67114861,5219774810482,0), (71163241,15427424737957,0), (72496620,19629643133216,0), (79668241,19916170249207,0), (82974780,8606739966941,1),
  (86036580,24547852404191,0), (96446700,23259461125016,0), (104843041,13025339302207,1), (107809380,11797388803316,1), (109000080,17996710306691,0), (137536261,7075931738107,0),
  (138522841,10623253866457,1), (140053741,1342469228332,1), (152205480,15946445465066,1), (153396180,22145766968441,0), (163425481,22757424840382,0), (163806300,20857375689266,1),
  (166487281,4195855564132,1), (168943320,17336743399091,0), (176795341,5600711591707,1), (189831600,5025448953641,1), (191906820,10785601301591,1), (200167081,1793770128382,0),
  (204256080,9504489069191,0), (205202041,15548742184207,1), (205446780,15703810572566,1), (220993920,10894787003216,0), (224797561,7731045947857,1), (226328461,23672158385107,1),
  (227859361,14391373746982,1), (235377781,15332797129882,0), (241943641,19806984547582,1), (248652180,13653545730941,1), (261539161,11989288311232,1), (262525741,15536610439582,0),
  (275623441,17404899111832,1), (275868180,4020940498691,0), (283216500,12013333857641,1), (288353520,8492701567466,0), (290490181,9109212137257,0), (297640980,16492373973191,0),
  (297736441,3853740365707,0), (299267341,19794852802957,0), (301587300,6772420179641,1), (301893480,13410910838441,1), (312365041,21663141475207,0), (323666280,660447237566,1),
  (324169981,6707126701507,0), (326728080,16601559674816,0), (329687820,21922542867341,0), (353637900,330463783766,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 10928812074412, [
  (2308619,2560601959031,0), (4383839,8320754306981,0), (4665719,11229600046781,1), (5987520,21151020095437,0), (20679419,22541585356406,0), (22006199,9271883085581,1),
  (25067999,25212995522831,0), (29903580,4515971865637,0), (32148900,17807511276787,0), (33679800,8526726638662,0), (35210700,24467839075912,1), (43642919,15990443258906,1),
  (46704719,6709658620781,0), (48779939,12469810968731,1), (51093299,9381068787206,0), (65114280,18054998867137,0), (67262400,18323976976537,1), (67359600,6124641202912,1),
  (68890500,22065753640162,0), (69668219,158516523281,1), (75087119,24768627048281,0), (95693519,9548486863031,0), (98050619,18217484950781,0), (98755319,267702224906,1),
  (100830539,6027854572856,0), (102473100,6641106902662,1), (102570300,19663668204412,0), (104101200,10382883566287,1), (114064319,4307573185031,1), (118452899,6978983351456,0),
  (120226680,11831413874512,0), (129990420,842479593187,0), (131521320,16783592030437,1), (134622000,13519806105037,1), (136152900,4239021466912,0), (139311900,23921910567787,1),
  (142164839,19457695872731,1), (153906480,9429328438762,1), (155437380,148543800637,0), (159787199,20408824651331,0), (165201120,14381506594687,1), (168190139,3625769137106,0),
  (171251939,19566881574356,1), (171363600,17778048468412,1), (172894500,8497263830287,1), (194215439,13015739476856,0), (194424300,17698325575162,0), (194497319,15924585216656,0),
  (197277239,3734954838731,0), (200411820,2698636520812,1), (201942720,18639748958062,1), (214899599,4686083617331,1), (222796980,20566270004512,0), (226573200,24577024777537,0),
  (230208599,8725954577456,0), (233474519,20685428428781,1), (238893419,20073641878406,0), (256233899,18115924917206,0), (259499819,4853501693156,1), (261783900,12894154703662,1),
  (261856919,13522499780906,1), (262561619,20794614130406,1), (264636839,1332869402981,1), (264845700,19554482502787,0), (277870619,24834485090531,0), (288586919,4962687394781,0),
  (290662139,10722839742731,1), (290734920,10014078529687,1), (290944019,13631685482531,0), (292265820,733293891562,0), (295366500,22691405041537,0), (298525500,17152397067037,0),
  (300056400,7871612428912,1), (303895919,9002558354906,1), (314650980,18600927375262,1), (316969319,23021655822281,0), (324414720,7611993093937,1), (325945620,23553105531187,1),
  (327476520,14272320893062,1), (329046300,20289319605787,1), (329921219,18392528694656,0), (331996439,24152681042606,1), (332108100,1727750329537,0), (332278319,1839629707031,1),
  (346799880,257729502262,1), (353637900,10928812074412,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 30395250400204, [
  (2551500,6738348381454,0), (10206000,19840632576454,1), (15309000,14563323664579,0), (25515000,4008705840829,1), (25610461,28817485025708,0), (25780561,17255932398083,0),
  (27651661,16188338871083,1), (33169500,17110990035829,0), (40919461,39190126680083,1), (42960661,26560980525458,1), (45927000,24935965318954,0), (47579400,34837202039329,0),
  (48573961,23358199944458,1), (48744061,11796647316833,1), (50615161,10729053789833,0), (51102781,30832163416433,0), (52973881,29764569889433,0), (56133000,14381347495204,0),
  (63787500,27483631690204,1), (65924161,21101695444208,1), (66411781,41204805070808,1), (76496281,22348607710808,1), (78197400,3173348568079,0), (79096500,11651704954579,0),
  (81720781,9540951599558,1), (83591881,8473358072558,1), (86751000,24753989149579,0), (91246381,34677926462558,1), (91805281,32721249365183,0), (93506400,29377916958079,1),
  (94235400,22618802095579,0), (94405500,37856273344579,1), (96542161,41846978752958,0), (102060000,8922062413954,1), (102759721,11184976306883,0), (104684281,4081666518308,0),
  (106555381,3014072991308,1), (106774200,40878810862579,1), (106992900,30443777378704,0), (107163000,3644753502079,1), (109544400,6786875359954,1), (114647400,1509566448079,1),
  (118068721,21557617961258,0), (119993281,14454308172683,0), (121864381,13386714645683,0), (122083200,25046884126954,0), (122301900,14611850643079,0), (122423281,11430037548308,0),
  (124853400,32991443749954,1), (127647781,40658876562683,1), (130126500,915110961454,0), (131730181,15400584253433,0), (135302281,24826949827058,1), (137173381,23759356300058,0),
  (137610900,40816419033079,0), (140162400,17159517014329,0), (145265400,11882208102454,0), (147039181,25773225907808,1), (147987000,3462777332704,0), (150611281,35199591481433,0),
  (152482381,34131997954433,1), (152701200,35419525781329,1), (152919900,24984492297454,0), (155471400,1327590278704,1), (158265781,19367664745808,0), (162348181,36145867562183,0),
  (163125900,14429874473704,1), (163995721,10639047798758,0), (165920281,3535738010183,1), (168228900,9152565561829,0), (183537900,35357133951829,0), (191192400,6422923021204,0),
  (193743900,24802516128079,0), (194613721,31384331107508,1), (195710461,27301016947583,0), (198628200,29960240700079,0), (200620681,41059224135308,1), (206501400,32627491411204,0),
  (209922721,41756972761883,1), (213937200,14128313964454,1), (221810400,16795564675579,1), (229464900,29897848870579,1), (246547681,30140653972808,0), (252598500,369182453329,0),
  (256946461,26755088439458,0), (267737400,11336279594329,1), (270459000,2916848824579,0), (283046400,37540847984329,1), (293517961,21174485911958,1), (298355400,21708921248704,0),
  (308826961,31547127566333,1), (313785781,35996820413933,1), (313834500,21114465762079,0), (316386000,39494058868954,1), (318522661,3086054676083,1), (324040500,10559847938329,1),
  (324135961,41919769220708,1), (331695000,23662132133329,1), (331960561,14526289857458,1), (336798000,18384823221454,0), (344403781,14705608597058,0), (346104900,41388344136829,1),
  (347004000,7830205397704,0), (347269561,24898931511833,0), (353759400,12454133206204,1), (354658500,20932489592704,0), (359153881,27034927348808,0), (361413900,25556417401204,0),
  (362578561,35271573166208,0), (364449661,34203979639208,0), (369068400,38658701596204,0), (370062961,31001199058208,1), (370667221,3541977193133,1), (374462881,37407569003183,1),
  (382554900,39724562016829,1), (382725000,12925538140204,1), (387900781,6811309058933,0), (389771881,5743715531933,0), (390330781,3787038434558,0), (395067661,12912767822333,0),
  (397863900,23892635281204,1), (397985281,29991606824558,0), (398034000,39130106530204,1), (400415400,235733262454,0), (400585500,15473204511454,1), (401285221,24287260501883,1),
  (405639781,14159680088933,0), (408505561,24353003003708,0), (413172900,8060708545579,0), (413294281,40364248478933,0), (413343000,23298179794579,0), (414995400,33199416514954,1),
  (418518781,27556592367683,0), (420608700,31598026224454,0), (424248721,18827975420633,0), (428263200,2663815293829,0), (435698881,36861640495058,0), (435917700,15766099488829,0),
  (439557721,29200617075008,1), (443790900,18433350199954,0), (445613400,1535563043704,0), (446342400,36812943306829,1), (449136781,6265380550808,1), (451226700,41970667878829,0),
  (454866721,39573258729383,0), (461651400,20981016571204,0), (463617961,19658017833833,1), (464445781,16638022205183,0), (466535700,26138741143204,1), (468528181,33416225021558,1),
  (470175721,7909405258133,0), (474408900,28805991854329,0), (476960400,5149089835579,0), (477830221,34113973648133,1), (479754781,27010663859558,1), (481844700,10306814407579,1),
  (485484721,18282046912508,1), (494235961,40403301142583,1), (504808200,7577171866954,0), (505026900,39178633508704,1), (509544961,8739447671333,1), (514455181,22497654859058,1),
  (517199461,34944016061333,1), (528160500,9649967091454,0), (535426200,17949813521329,0), (545073181,1206443042183,0), (546116461,3158845143833,0), (547817461,13652804244458,1),
  (550953900,33719348427454,0), (551124000,6920324550829,1), (570780961,8193519163208,1), (571121161,27106909033583,1), (581742000,17292966205204,1), (584388961,8072201716958,0),
  (589396500,30395250400204,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 18328267839016, [
  (6010200,50142057231016,1), (6751080,20597256630316,1), (7986719,37681226642858,0), (21594600,47289453015016,1), (26292719,45186688212233,0), (26992440,28358767631791,0),
  (29694719,33446892259733,1), (55701119,35320676508608,1), (60389280,53521567261066,0), (62143200,47524400025391,0), (62580719,29903800688483,0), (70595280,38053592864191,1),
  (72711119,31592498064233,1), (72919440,41209084823041,0), (89419680,54721987838191,0), (96957000,8809514364016,1), (109566119,14352977881733,1), (111342719,26545795990358,0),
  (116445719,8936102061608,1), (126728280,35435935658566,0), (129978119,53855804802983,0), (139258440,23123453220541,0), (145552680,52104330632566,0), (161076719,4127620643483,1),
  (174684600,35153042334391,1), (177924600,54674041524391,0), (182861280,32818278452941,1), (188130600,39206067127516,0), (191214119,7451881612358,1), (208791119,1767070509233,0),
  (209223000,3574199952766,1), (215595119,33258279922358,1), (220698119,15648585993608,0), (225439200,19920014947891,1), (226180080,45346015665316,0), (230817600,32535385128766,1),
  (234057600,52056384318766,0), (240618719,20199960340358,0), (244263600,36588409921891,0), (255538919,7977427604483,0), (262656119,35770173200483,1), (264432719,47962991309108,1),
  (271366200,32770332139141,0), (277965119,37911892732358,1), (279818280,23299524977941,0), (300396600,33970752716266,0), (302554440,50489869461166,0), (309063719,43154509890983,1),
  (315199080,53965775756566,1), (325405080,38497801359691,1), (330771719,38920175507858,1), (344304119,28869076931108,1), (358687440,47872212255541,0), (363657719,35377083936608,0),
  (372519000,30940616193391,1), (381538080,35880144154066,1), (383907600,20398974448141,1), (397353600,24451999241266,0), (398422919,9643209462608,1), (403525919,47004316851983,1),
  (429921119,8271552050483,1), (434662200,5165947061641,1), (435024119,45632659439858,1), (437671080,33262486948441,1), (443280600,37302316432516,0), (453486600,21834342035641,1),
  (462153719,9600903891608,1), (469864919,37961501050733,1), (478758719,22976263437233,1), (487188119,30534858789233,0), (490795200,2548289856016,0), (501571440,51203775971791,0),
  (509619600,19216684830016,0), (511644719,19433171865983,0), (511777440,35735801574916,1), (523389719,18167782019108,0), (545097719,13933447635983,0), (551512919,31060404781358,0),
  (555380280,45430626807316,0), (558630119,3882349059233,0), (571104119,15807231884858,0), (574204680,7128220463191,0), (577983719,10390356064733,1), (583011119,29688747369233,1),
  (590761080,21126076267816,1), (600967080,5658101870941,1), (601307280,3310142680441,0), (603336600,45147733483141,1), (612748919,39627282908858,0), (623343719,18772147319108,0),
  (624969119,49810334576108,0), (626745719,7032351366608,1), (631848719,44393458755983,1), (640278119,51952054107983,1), (643885200,45382680493516,0), (644626080,15837879892816,0),
  (649263600,3027249356266,1), (654832080,369905495941,1), (657855119,46267243004858,1), (659469600,42530076277516,0), (662709600,7080274149391,0), (672915600,46583101070641,1),
  (676479719,39584977337858,1), (684190919,12974773178858,1), (694008000,10951233895891,0), (700759080,13220222687191,1), (706617119,42909238306733,0), (740171551,22552161945968,1),
  (742818719,30542161536608,0), (756021719,686515716608,1), (765838919,6073676909483,1), (774732719,46059240614108,0), (777133440,18364076483041,1), (779835719,28449546685358,1),
  (787339440,2896102086166,1), (792309719,40374429510983,0), (793633680,31876979498191,0), (805842119,30323330934233,1), (810190080,45874835302816,1), (832177919,52001662426358,0),
  (837669719,48756220765358,1), (839295119,24823606704233,1), (841071719,37016424812858,1), (847098000,53785624533391,1), (864055080,40586638927816,0), (871932600,47297007581266,1),
  (873957719,33473333241608,1), (879060719,15863639312858,0), (882138600,31829033184391,0), (884088119,35162030617358,1), (890805719,14598249465983,0), (904008719,39713404964108,1),
  (909241200,28010955401641,0), (913825919,45100566156983,1), (918928919,27490872228233,0), (919447200,12542981004766,0), (920943119,17922510434858,1), (927822719,12505634614733,1),
  (938520119,12237699331733,0), (940296719,24430517440358,0), (973851151,7272799886468,1), (975580200,9925323799141,0), (976321080,35351324516566,1), (985656719,32812308694733,1),
  (986356440,3610008596791,0), (989058719,21072512742233,1), (990759719,15202614765983,0), (992650680,32590886008816,0), (994404600,26593718773141,1), (996562440,43112835518041,1),
  (1020168119,5336603062358,0), (1027047719,54890528560358,0), (1029959280,13304833829191,1), (1052695440,40495178312416,1), (1056321000,39031556647141,1), (1058989680,14505254406316,1),
  (1060500719,49390804330358,0), (1065340080,43971084607816,0), (1066915919,11546960157608,1), (1075546080,28503110210941,0), (1086092280,10687176623566,1), (1088121600,52524767426266,1),
  (1093386719,45847712759108,0), (1098414119,10175302745483,0), (1108828440,37877521106791,1), (1119205080,38682888232816,0), (1122660000,20945925044641,0), (1125543719,29114348515358,1),
  (1128670200,52759714436641,1), (1133254919,2504144356358,1), (1134048600,10404283299391,1), (1140372119,30296889952358,1), (1157700600,53960135013766,0), (1164753119,1132486944233,1),
  (1168155119,44363492309858,0), (1173258119,26753798381108,1), (1175034719,38946616489733,0), (1178793000,18328267839016,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 37336393397929, [
  (512039,69474355464827,1), (755039,62108653371077,0), (1020600,38986310666929,1), (1678320,27698126684854,1), (2721600,15268749925054,0), (3742200,16918667194054,1),
  (3914039,45756794722952,0), (4157039,38391092629202,1), (4422600,70953457753804,1), (5103000,45585979742929,0), (5858039,66233446543577,1), (7559039,14673531887327,0),
  (7801920,37597630298854,1), (9260039,42515885801702,1), (9502920,13880069556979,0), (10105560,2754913114579,0), (10206000,53835566087929,0), (10961039,70358239716077,0),
  (11806560,58439620943329,0), (12904920,45847216643854,1), (13608000,6400444604179,1), (13925520,47497133912854,0), (14363039,46640678974202,1), (14605920,22129655901979,0),
  (15208560,11004499459579,1), (16064039,74483032888577,0), (16987320,52446885719854,0), (17522039,30288820326077,1), (17765039,22923118232327,1), (19466039,50765472146702,0),
  (20924039,6571259584202,1), (21167039,78607826061077,0), (22430520,8311598774104,0), (22625039,34413613498577,0), (22868039,27047911404827,0), (23110920,62346389333854,1),
  (23713560,51221232891454,1), (24131520,63996306602854,0), (24569039,54890265319202,1), (26270039,3330350662952,0), (27728039,38538406671077,0), (27971039,31172704577327,1),
  (31373039,7455143835452,0), (32830920,28906101828229,0), (33074039,35297497749827,1), (34531920,5188541086354,1), (35040600,41048707253179,0), (36061200,42698624522179,1),
  (39634920,13438127431354,1), (39635039,74630346930452,0), (39878039,67264644836702,1), (40824000,23930815587304,0), (41164200,50948210867179,1), (41844600,25580732856304,1),
  (43280039,43547084094827,0), (44226000,55897962674179,0), (44566200,3513089383429,0), (44981039,71389438009202,0), (45904320,46259695961104,0), (45927000,32180401932304,1),
  (48139920,53654860863229,1), (48140039,55037579361077,1), (48383039,47671877267327,0), (49329000,64147549019179,1), (50084039,75514231181702,1), (51785039,23954316525452,1),
  (52027920,56159199575104,1), (52708320,30791721564229,0), (53048520,57809116844104,0), (53486039,51796670439827,1), (53728920,32441638833229,1), (54331560,21316482390829,0),
  (54432000,72397135364179,0), (54749520,34091556102229,0), (54944039,7602457877327,1), (56645039,35444811791702,0), (57834000,24962013880429,0), (58346039,63287165706077,0),
  (58589039,55921463612327,0), (58831920,40691225178229,1), (59852520,42341142447229,0), (60290039,4361548956077,1), (61135560,5848507993954,0), (61553520,18623581705354,0),
  (61991039,32203902870452,1), (62914320,47290894254229,1), (63254520,74308289534104,1), (63692039,60046256784827,0), (67094039,36328696042952,0), (68552039,71536752051077,1),
  (68795039,64171049957327,1), (69037920,57190397868229,1), (71341560,22347680683954,0), (72197039,40453489215452,1), (75356039,24101630567327,0), (77056920,47467671104479,1),
  (77057039,51943984481702,1), (77300039,44578282387952,1), (80287200,61260193798429,1), (80458920,32549620729,0), (80702039,20860721646077,1), (82403039,48703075560452,0),
  (84104039,76545429474827,1), (85805039,24985514818577,1), (87091200,45792219401554,0), (87262920,63966843794479,1), (87506039,52827868732952,0), (87771600,20424741390679,0),
  (88964039,8633656170452,0), (90493200,77759366488429,0), (90665039,36476010084827,0), (91854000,27024410466679,1), (92366039,64318363999202,0), (92851920,42753621764479,0),
  (93532320,17386143753604,0), (94310039,5392747249202,1), (95155560,7910904580204,1), (96011039,33235101163577,1), (97297200,62291392091554,0), (97712039,61077455077952,1),
  (97954920,51003208109479,0), (98658000,11556436069804,0), (98975520,52653125378479,0), (99170039,16883242515452,0), (99413039,9517540421702,0), (100258560,16160490925204,0),
  (100336320,1918169356729,1), (101356920,3568086625729,1), (101959560,71845198753954,1), (102037320,57602877185479,0), (102815039,65202248250452,1), (104516039,13642333594202,1),
  (104758920,35535233712604,1), (105462000,75490730243554,1), (105779520,37185150981604,1), (106459920,11817672970729,0), (107062560,692516528329,1), (107480520,13467590239729,1),
  (108160920,67502380799479,0), (108763560,56377224357079,0), (109619039,17767126766702,1), (110464560,32659663615204,0), (111077039,52975182774827,0), (113021039,73451834595452,0),
  (114479039,29257622032952,0), (118124039,77576627767952,0), (122983920,42311679638854,1), (122984039,9664854463577,0), (123227039,2299152369827,0), (124173000,52804367794804,0),
  (124684920,18594118896979,1), (124685039,37507208377952,1), (124928039,30141506284202,1), (126629039,57983860198577,0), (127915200,32386641590929,1), (129276000,61053954139804,1),
  (130977000,37336393397929,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 78815401851664, [
  (13914180,42963670135864,1), (24008519,79794808962107,0), (27460739,19073462926757,1), (31663019,86891879567732,1), (33670080,19545936796864,0), (35210700,17998966046539,0),
  (42758399,74359440748832,1), (53134499,55955584152707,0), (54336539,114052891595882,0), (58174200,60581389680289,0), (60788999,63052654758332,1), (94343431,20636972095772,1),
  (104005739,90044168983007,1), (104101200,19636751570914,1), (119035980,27714067142239,0), (128731680,3656817550864,0), (129679499,816804832082,0), (130881539,58914112275257,0),
  (132571199,115595240729207,0), (137333999,7913875437707,0), (140225699,122692311334832,1), (164962980,112878914409739,1), (174658680,88821664818364,1), (177098519,95626735697732,0),
  (192407519,109820876908982,0), (195955200,63856960729039,1), (206224499,71787510888332,1), (210889980,71934276300364,0), (213878999,78884581493957,0), (216770699,67553532014207,0),
  (220585680,47877026708989,1), (254140112,10908336494119,1), (256816980,30989638190989,0), (257095739,105876095718632,1), (257283540,72690257301139,0), (261298019,47585026982732,0),
  (268952519,54682097588357,1), (280247040,115272680934889,0), (290423999,23745802173332,0), (293315699,12414752693582,1), (302743980,116154485458489,0), (303210540,31745619191764,0),
  (309752100,106730546233789,0), (310772700,24550108144039,0), (325707480,32627423715364,1), (337843019,118555733038982,0), (345497519,125652803644607,0), (349137540,116910466459264,0),
  (362206199,76288388144207,0), (366968999,94716508229582,0), (368171039,26704330295882,0), (378642600,108368331758164,1), (392420700,7808300561539,1), (395064540,75965828349889,1),
  (417561480,76847632873489,0), (422042519,70514024323982,1), (438751199,21149608823582,1), (440991540,35021190240514,1), (446405699,28246679429207,0), (479960131,83188247382272,1),
  (498587519,15375245003357,1), (509882040,36658975764889,0), (515296199,92120314879832,1), (528160500,49335262412914,0), (530605199,106314456091082,0), (564159631,17130897899147,0),
  (576128700,96248718877789,0), (587089739,103571064239882,0), (589532580,101487206206864,1), (599495699,44078606164832,0), (601736040,80879184923014,1), (607150199,51175676770457,1),
  (607757580,75230644625614,1), (612496080,17960144463739,0), (620014500,93555471571039,0), (635459580,60542568097489,0), (669014012,112014296198869,0), (681386580,19597929988114,1),
  (683695199,122146382826707,1), (699611580,119450853783739,1), (704350080,62180353621864,1), (727313580,104762777255614,1), (745538580,78506215674364,1), (748746180,18396887270239,0),
  (757795500,96831042619789,0), (760240199,67007603506082,0), (773240580,63818139146239,1), (806795012,125116580393869,0), (836785199,11868824185457,0), (838933200,121179454082164,0),
  (840600180,62617096428364,0), (842131080,65455924670614,1), (875685512,5558237114494,1), (885020699,48584682739832,1), (888058080,24511286561239,1), (893269739,9125432334257,0),
  (926824171,105909387498947,1), (933985080,109676133828739,0), (961565699,119555388796082,1), (969814739,80096138390507,1), (976714200,124455025130914,1), (977469239,87193208996132,0),
  (978381180,65892667477114,0), (998657100,123108401477539,1), (1022641200,83510387021539,0), (1037575980,91587702592864,1), (1038875339,32030166186257,1), (1046529839,39127236791882,1),
  (1068568200,42565748912164,0), (1083969540,92343683593639,0), (1115420339,103000872242507,0), (1122310199,16374900760457,0), (1122904739,95928065126132,1), (1129896540,51399045484264,0),
  (1136438100,274487149414,1), (1167981239,67661100149882,0), (1175356980,94863273641614,1), (1182365100,85439334416914,0), (1191200699,80248536211082,0), (1199619839,54959163527507,0),
  (1219106700,27461726854039,0), (1221283980,53918635532239,1), (1221750540,95619254642389,1), (1228292100,44494696307539,1), (1261846532,62955947284294,0), (1267210980,12973997422864,0),
  (1267478399,74905369256957,1), (1275400199,32206827496082,0), (1283649239,118857062467382,0), (1287997200,29099512378414,0), (1291303739,125954133073007,0), (1324858171,68786248946447,1),
  (1328725739,90590097491132,0), (1344290699,96080462946707,1), (1345055339,63694019657507,1), (1351945199,103177533552332,1), (1359531540,98894825691139,1), (1360364339,77888160868757,0),
  (1379851200,73319721536539,1), (1402814700,115902145170289,1), (1405458540,57950187581764,0), (1409473019,103269734811482,1), (1412913899,83640225386957,0), (1416218580,121140632499364,1),
  (1420568399,90737295992582,1), (1423737000,70626474229789,1), (1429254839,15652310942507,1), (1436144699,55135824837332,1), (1444393739,15676574431757,0), (1448741700,74957507060914,1),
  (1462145580,80195994389989,1), (1489458899,28501446066332,1), (1503334080,96521856442489,1), (1508072580,39251356280614,1), (1512689699,126106530893582,0), (1513454339,93720087604382,0),
  (1515591000,114846683387914,0), (1516346039,82389038124632,0), (1526297580,12994794699364,1), (1540595700,119177716219039,1), (1549261080,55577218333114,0), (1558360739,51283244906132,1),
  (1561518000,73902045278539,0), (1566003899,99472152122582,0), (1570217519,89246775857,1), (1572224580,98159641966864,0), (1581312899,113666293333832,1), (1584034499,88165366132082,0),
  (1584481500,116484468912289,0), (1589999339,38581308283757,1), (1591688999,95262436737707,0), (1599926580,83471565438739,1), (1627251239,115156880356757,1), (1630408500,75539830802914,0),
  (1634905739,122253950962382,0), (1644322680,39688099087114,0), (1646762519,71059952832107,0), (1650203399,51430443407582,0), (1661781539,91123894254632,1), (1691780580,1582289219989,1),
  (1710005580,101435213015614,1), (1711450739,67115171641757,1), (1737124499,103997292867707,0), (1745981039,43082185539632,1), (1747670699,99763313993582,1), (1768189500,78815401851664,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 93986350467127, [
  (340200,63608461926127,0), (3329219,118659423274451,0), (11678580,114079639157602,1), (16645500,48890922589627,1), (31954500,69090277390252,0), (55345799,24204085973126,0),
  (78853619,25560415022201,0), (102899160,69643600485577,1), (110213460,47066423738452,1), (122472000,3362218118377,0), (122812200,99093814954252,1), (134150580,23455506808852,0),
  (145435500,96715993007752,0), (147744119,102536334667826,1), (151547760,13328041936327,0), (164584019,107340505539326,1), (170707619,86158479424076,1), (174012300,67163063101252,0),
  (179091119,36141029441576,1), (206904899,67441623816626,0), (211082760,119905418466952,0), (225018119,3385318954076,1), (247981619,113116949087201,1), (249259799,68060342792501,1),
  (255927719,64612500970076,1), (271931580,79140214637602,1), (289328760,69012749765077,0), (292207500,34150852870252,0), (295186799,35304632305001,1), (312292260,36257039277577,0),
  (315171000,1395142382752,1), (333554760,29281286118202,1), (353871299,63510938558126,0), (361015499,122871565008251,0), (370466460,12126999218452,0), (371255519,86049293722451,1),
  (376834799,47133083314376,1), (383065200,64154390434252,0), (383978999,106493709764501,1), (386115660,1948465478077,1), (394403580,114625567665727,0), (400342619,48489412363451,1),
  (405688500,61776568487752,0), (409712580,8715437089477,0), (443267012,32598811475317,1), (476821444,122421932078332,1), (492196619,109087476765326,1), (500580119,59070026782826,0),
  (528160500,97261921515877,0), (543469500,117461276316502,0), (543809700,87083387775502,1), (546507119,26314316295326,0), (551508059,55255806272726,1), (554453219,103919353555076,1),
  (555148080,11445079630102,0), (574471559,38877951028976,1), (577416719,87541498311326,0), (595009800,55152635922502,1), (609116760,14541216398827,0), (623343719,54785787823826,1),
  (636577499,52446787460126,1), (652941119,120551975435951,0), (677620080,46930432658227,0), (681590700,16658610227377,1), (682504499,19691076972626,1), (688905000,120190918857127,0),
  (697896000,1941070890877,1), (710326260,57002322586327,1), (721831619,71418409704701,0), (732790800,110837343751252,1), (754552260,17270858939452,1), (767758619,38662699217201,0),
  (780992399,36323698853501,0), (784149660,22693748786827,0), (791463960,116572039702,1), (803722500,82521851796502,1), (804062700,52143963255502,0), (804106559,1208883968351,0),
  (822069119,81999024124076,0), (823347299,36942417829376,1), (826686000,49766141309002,1), (830015219,33494576006951,1), (832798260,92487675614452,1), (835677000,57625778719627,0),
  (850033559,94562658857726,1), (855262800,20213211402502,1), (858640500,24870068232127,1), (889175999,124509350532626,0), (895960559,61806948370226,1), (906621660,58179101814952,1),
  (929244960,55801279868452,0), (929585160,25423391327452,0), (935102999,91753640045126,0), (941843700,107828671084252,1), (945343019,54931368759326,1), (953182080,32190362938852,1),
  (958066499,75375784801376,0), (991620931,7019211076421,0), (993542760,115416672955702,1), (996849299,109368933240626,0), (1003993499,42620074313876,1), (1019812799,92991077996876,1),
  (1020357119,110725262289701,0), (1037768760,75685209308827,0), (1056705059,73271447040851,1), (1064315700,17204538735502,0), (1066284119,77969551802201,1), (1067366160,81108099156202,0),
  (1071630000,120736847365252,1), (1086939000,14826716789002,1), (1087279200,110558313624877,0), (1098617580,34920005479477,1), (1098909299,92627125658126,1), (1116014760,24792540606952,1),
  (1118893500,116040129089002,1), (1125595559,24137881309601,0), (1144836299,59871415170626,0), (1151504219,56423573348201,0), (1171522559,117491656198976,1), (1175549760,5260431760702,0),
  (1197431219,23667862860701,0), (1213435080,123360423795727,1), (1225060200,40133536076752,1), (1232374500,17556359329627,1), (1236398580,90604713308227,0), (1266832019,77860366100576,1),
  (1272955619,56678339985326,0), (1295374799,22566300448751,0), (1295919119,40300484741576,1), (1302518999,81926926898876,1), (1312310160,25969319835577,0), (1312759019,45104655613076,0),
  (1318882619,23922629497826,1), (1327266119,100014664892201,0), (1334933460,23591497889077,0), (1341846119,7544774254076,1), (1347532200,75618889104877,1), (1370155500,73241067158377,1),
  (1378194059,96200444382101,0), (1397434799,5824492866251,0), (1398732300,43688137251877,1), (1401006899,98559548779751,0), (1414041300,63887492052502,1), (1419120119,34503243917201,1),
  (1435802760,96430492617577,1), (1446933899,65803838292251,1), (1450029719,95730425933201,0), (1450091160,81654027664327,1), (1470048059,30689023407101,1), (1481342580,35465933987602,0),
  (1492627500,108726420186502,0), (1495956719,62974715445701,0), (1502046299,1275088631876,1), (1519430519,23813443796201,1), (1547973299,94628863521251,1), (1559476800,66617134593127,0),
  (1573583760,26005715069452,1), (1588321019,100789363441826,0), (1618149960,82005848258452,0), (1634248019,68033652954326,1), (1640371619,46851626839076,1), (1642087080,58394931328852,1),
  (1650033299,77887055938751,0), (1651829760,101222531744452,1), (1653605399,44512626475376,0), (1662363000,13405569561502,0), (1676568899,28134771231626,1), (1676719559,9397811590226,0),
  (1694682119,90187951745951,0), (1697257800,122301842421877,1), (1699683059,119129441723351,1), (1702628219,41683503628826,1), (1718923799,28753490207501,0), (1719019260,28735357610077,1),
  (1733307660,13958892656827,0), (1741887299,12375634963751,1), (1745610059,86373731235851,1), (1752880500,73786995666502,0), (1768189500,93986350467127,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 39814178874871, [
  (6215940,123563424855271,1), (6259680,60950104360546,0), (22963500,82396602508621,1), (29179440,40036363112146,0), (48128461,61870573030067,1), (48478500,87673911420496,1),
  (52186680,20005466251171,1), (63437461,118647137875067,0), (68890500,41451964399246,1), (75106440,125201210379646,0), (78746461,49314217343192,1), (94055461,106090782188192,1),
  (98113680,105170313518671,1), (107541961,126082164223817,0), (109364461,36757861656317,1), (121033440,84256572270271,1), (138159961,113525808536942,0), (160744500,85672173557371,0),
  (166960440,43311934160896,1), (184086961,31636532318192,1), (186259500,90949482469246,1), (195710461,98098273288817,0), (229264893,114017120681207,0), (232186500,50004844359871,1),
  (235850940,44949719685271,0), (256946461,72985561915067,0), (278113500,9060206250496,1), (286268580,49324426797046,1), (309232080,91906850430796,1), (323690461,74972857225067,0),
  (327704940,89169928843396,1), (332195580,8379788687671,1), (338999461,5639936693192,1), (353457961,45250082893817,1), (355159080,50962212321421,0), (368766961,102026647738817,1),
  (369617461,119193066383192,0), (403171893,30250312556207,1), (415544461,37303790164442,0), (430853461,94080355009442,0), (464407893,55908952438082,1), (467060580,108336698865796,1),
  (471272461,111200557483817,0), (490024080,24809637122671,0), (490266961,32182460826317,0), (492940080,54237783370171,1), (505575961,88959025671317,1), (512987580,67392060756421,0),
  (520884961,19626105139442,0), (525987961,122624617005692,1), (532508461,86087846110067,0), (541296961,53291696473817,0), (547817461,16754925578192,1), (556605961,110068261318817,0),
  (558914580,26447422647046,0), (571914961,40735340786942,0), (578435461,4198569891317,1), (581878080,69029846280796,0), (584794080,98457992528296,1), (585960480,110229251027296,0),
  (587223961,97511905631942,1), (604841580,111612269914546,1), (626274180,75690174079921,1), (631887480,69284612917921,0), (633282300,62342828643496,0), (639671461,105195343894442,0),
  (644207461,112676586413192,0), (644328961,115128931933817,0), (645179461,6185865201317,1), (650768580,70667631805171,1), (659516461,43343665881317,0), (674825461,100120230726317,1),
  (674946961,102572576246942,1), (677814480,28339974808546,1), (690134461,30787310194442,1), (690255961,33239655715067,1), (696654961,120360024675692,1), (698090400,22781209421371,0),
  (705443461,87563875039442,1), (718128180,119910383238046,0), (719659080,72305417329546,1), (721724461,37849718672567,0), (723741480,113504822076046,0), (725136300,106563037801621,1),
  (727272961,107803668988817,1), (742581961,38470748456942,1), (752342461,25293362985692,0), (765586080,31360779220171,1), (766980900,24418994945746,1), (769668480,72560183966671,0),
  (771063300,65618399692246,1), (780759000,100412243276746,0), (792631980,115142607600421,1), (794026800,108200823325996,0), (801549961,9617415823817,1), (809938440,100634427514021,1),
  (811513080,116525626487671,0), (816858961,66393980668817,0), (832167961,123170545513817,0), (839953800,67256185216621,1), (855865440,59689789404646,0), (855909180,123185954286796,0),
  (862785961,110614189826942,0), (869306461,74077418931317,0), (884485980,33253331381671,1), (893403961,98057834140067,0), (915233461,118297628089442,0), (930542461,48964707557567,1),
  (945851461,105741272402567,0), (947719440,103909998562771,1), (950387461,113222514921317,1), (950508961,115674860441942,0), (964467000,62743176216121,1), (965817961,46341939910067,1),
  (977734800,70531756265371,1), (987525961,64129388338817,1), (996314461,31333238702567,1), (1011623461,88109803547567,1), (1011744961,90562149068192,1), (1012945500,110602908761746,1),
  (1018143961,51573032651942,1), (1026932461,18776883015692,0), (1035909000,27075847018621,0), (1042362961,78005793381317,0), (1064070961,95793241810067,0), (1066622461,21183012366317,0),
  (1081836000,112240694286121,0), (1081931461,77959577211317,1), (1085500440,107185569611521,0), (1112549461,65403221524442,0), (1123038961,66939909176942,0), (1131427440,66240931502146,1),
  (1153656961,54383553490067,1), (1158881580,28033214980171,0), (1173690000,30351418067371,1), (1199583961,98603762648192,0), (1214892961,29270842116317,0), (1230201961,86047406961317,1),
  (1250735580,72253424138296,1), (1252031461,106287200910692,0), (1285585893,20663345791832,0), (1288507500,117154050859246,0), (1293746580,1880639781421,1), (1296662580,31308786028921,0),
  (1302494461,31879167210692,0), (1326875461,103618217093192,0), (1333112461,19322811523817,0), (1339632961,108895526005067,0), (1339673580,87045487048921,1), (1354941961,39562605473192,0),
  (1372802461,21728940874442,1), (1385600580,46100848939546,0), (1386995400,39159064665121,0), (1388111461,78505505719442,1), (1400868961,83782814631317,1), (1403420461,9172585187567,0),
  (1436974893,10533339029957,0), (1470529325,44167961540522,1), (1477454580,90321058097671,0), (1504500480,47993401101046,0), (1505895300,41051616826621,0), (1521850680,96981385896796,0),
  (1524776400,42434635713871,1), (1558330832,7601744094316,0), (1569308580,8431781878921,0), (1570703400,1489997604496,0), (1584860461,56203315183817,0), (1597749300,85271825984746,0),
  (1607445000,120065669569246,1), (1616630400,86654844871996,1), (1630787461,100423524341942,0), (1642281480,51268972149796,1), (1648364461,34831225069442,0), (1659631680,100256956945546,0),
  (1673028961,28219424248817,1), (1676335500,121703455093621,0), (1688208480,10324334040421,0), (1703646961,15663068561942,1), (1734135480,95489181307921,0), (1735530300,88547397033496,1),
  (1740218461,123271643385692,1), (1751441940,80981001221521,1), (1768189500,39814178874871,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 236764966188458, [
  (568919,143630153342029,0), (4238039,85968600192829,1), (6479039,141620571567829,1), (8545680,27044549557733,1), (14220479,40902288502429,0), (17921639,224309580094954,0),
  (24572880,76496236592483,1), (25933680,175078793415233,1), (30618000,72804437581583,1), (34438680,195702759277733,1), (34931639,6726740245579,1), (36289919,186940481653279,1),
  (38258039,127216531917829,0), (39616319,69223467613654,0), (41582880,117744168317483,1), (43137479,75963030468679,0), (46081080,6901809565358,0), (50165039,141653308021579,1),
  (50407920,206547909919058,1), (52406039,197305279396579,0), (54586080,27525775427858,0), (56551680,11118264808358,0), (56969039,149902894366579,0), (58912920,227171875781558,0),
  (63411120,116329517029433,0), (64015920,1339449587183,0), (69415920,199705991085308,1), (70652639,50037068556829,1), (71916120,136953482891933,1), (72010919,230250809964529,1),
  (72520920,21963415449683,0), (73561680,52366196533358,0), (75337319,112533795924904,0), (76585680,192036276457733,0), (77340719,125549809935904,0), (79551720,54893014276808,0),
  (85090680,212660242320233,1), (85886039,184963636332829,1), (87662639,70661034419329,0), (90153000,217172198619083,0), (95868479,139897324642429,0), (100033920,35745462478433,0),
  (102896039,205587602195329,1), (106030919,33291935977654,1), (107163000,20213324632208,0), (109700039,213837188540329,1), (112878479,160521290504929,1), (115668000,40837290494708,1),
  (122626080,192517502327858,0), (123383639,113971362730579,1), (124741919,55978298426404,0), (126256439,218030728265704,0), (130071719,189484104109654,0), (131589479,183207652953679,0),
  (131735880,98151400748108,0), (133096680,196733957570858,1), (136234080,225515847707858,0), (138617039,10691124794704,1), (145758719,102634292310904,1), (150106680,237981889295858,0),
  (152300639,149032104696829,1), (153244080,28556973720983,1), (157570920,228203074074683,1), (157868039,86967062032204,1), (158988719,224544846075904,1), (161977439,23134250865079,1),
  (162768719,123258258173404,1), (163789319,219778418409904,0), (165609479,224455584678679,1), (165792719,232794432420904,1), (166075920,10620234225308,0), (169310639,169656070559329,1),
  (170140680,180693095233358,0), (170574120,137984681185058,0), (174580920,31244200087808,1), (176578920,221361155240933,1), (177516479,685555070554,0), (181611720,64173798914933,0),
  (183085920,51868165950308,1), (183708000,205829017394708,1), (184320479,8935141415554,0), (186714720,76548178432433,1), (187584120,179232612910058,1), (191348039,74625418968454,1),
  (192213000,226452983257208,1), (193589039,130277390343454,0), (194709719,29648368675279,1), (197316000,620557062833,0), (197698439,66444579176329,0), (201330479,29559107278054,1),
  (205821000,21244522925333,0), (208358039,95249384830954,1), (210599039,150901356205954,1), (213237479,43995883381804,0), (215499719,187192552347154,1), (216785880,66184253661233,1),
  (218523719,58521920882779,1), (222041639,233590364733079,1), (223399919,175597300428904,0), (225290880,86808219523733,1), (226615439,101505321142579,1), (227069039,117935747279704,1),
  (227406719,201629328450904,0), (229310039,173587718654704,0), (229789080,214172666483483,1), (234210719,209878914795904,1), (237051479,72869435589304,0), (240259680,218389121726483,1),
  (240752639,18069921469954,1), (242620920,196235926987808,0), (244079039,138559713142204,1), (245437319,80566648838029,0), (248764680,806281877108,0), (251125920,216859892850308,0),
  (251220719,230502880658404,0), (255624120,106017534098183,1), (257762639,38693887332454,0), (259630920,237483858712808,1), (264129120,126641499960683,1), (264733920,11651432518433,0),
  (270133920,210017974016558,0), (272634120,147265465823183,1), (275236920,222392353534058,0), (275237039,229272426483454,1), (277303680,202348259388983,1), (277737120,159639845340683,0),
  (279346439,165439615316329,0), (279800039,181870041453454,1), (281743920,52899364243433,1), (283741920,4809513684683,0), (286242120,180263811203183,0), (286941719,35606403257779,1),
  (288774720,85828963070558,0), (290248920,73523330105933,1), (290871000,227484181550333,0), (293483639,82004215643704,1), (294313680,5389385402108,1), (296356439,186063581178829,1),
  (297279720,106452928933058,1), (298168319,144500943011779,1), (300171719,157516957022779,1), (300751920,46057445409683,0), (301835880,34217106574358,1), (308717039,216930783419704,0),
  (310958039,34375949082829,1), (311851919,44635117202029,1), (315067439,208749943627579,0), (316386000,51149273425958,0), (317181719,178140922885279,1), (323344080,202829485259108,1),
  (331849080,223453451121608,1), (332868719,91291111086529,1), (335892719,200827285334029,0), (345457080,18244990789733,0), (347572919,87945445513279,1), (349087439,11791069640704,1),
  (353848680,149757146439608,1), (354420479,215174800040554,1), (362353680,170381112302108,1), (362787120,127672698253808,0), (362806319,222872013289279,1), (363689039,98310243256579,0),
  (365319720,33237850121183,0), (371292120,148296664116308,1), (371430479,235798765903054,1), (375298920,41556183019058,0), (375921000,195517034463458,0), (375961680,203379457682108,0),
  (376489919,123006187479529,0), (377296920,231673138172183,1), (378458039,63282237744079,0), (378927720,66236195501183,1), (384426000,216141000325958,1), (385801920,14090298322808,0),
  (387432720,86860161363683,0), (392931000,236764966188458,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1, [
  (33554432,66168956280046,1), (67108864,1015990836710866,0), (100663296,78660889983586,0), (134217728,1955845540098706,0), (167772160,1948775162373601,1), (201326592,139661722504396,1),
  (234881024,233829451338466,1), (268435456,1797757494873811,0), (301989888,1380591789529681,1), (335544320,509043062950951,1), (369098752,1404097630028746,0), (402653184,968382292988566,0),
  (436207616,1817703780365911,0), (469762048,654677555649406,1), (503316480,1412987640614551,0), (536870912,1180544544155596,1), (570425344,729472315346791,0), (603979776,651910593309886,1),
  (637534208,521172518241631,1), (671088640,1566030764262526,0), (704643072,423290641127446,0), (738197504,594437681495641,1), (771751936,1545216655748236,0), (805306368,136456414972606,1),
  (838860800,2000081014028626,1), (872415232,766215476920546,1), (905969664,422025636192616,0), (939524096,478175987687836,0), (973078528,938362241108581,1), (1006632960,360458557559101,1),
  (1040187392,770091437266771,1), (1073741824,1966256797705216,1), (1107296256,1363202168729311,1), (1140850688,1544321430452056,1), (1174405120,1486301873946451,1), (1207959552,251533950947371,0),
  (1241513984,1039157922135316,1), (1275068416,676296635705161,1), (1308622848,1190940430983031,1), (1342177280,1728083464630051,1), (1375731712,698809104687346,0), (1409286144,490124462913541,0),
  (1442840576,1358263323365386,0), (1476395008,572235211515256,0), (1509949440,1472818728531151,0), (1543503872,205543535148571,1), (1577058304,1633834876298641,0), (1610612736,561804243326236,0),
  (1644167168,566228036474356,0), (1677721600,1024221541657876,1), (1701000119,100752775035413,1), (1703313479,836945860463213,1), (1704816839,1405446461556638,0), (1705179719,1394818244482163,0),
  (1709262119,1811216115246038,0), (1709942519,1523305551805538,1), (1731618119,7944928654163,0), (1733931479,744138014081963,0), (1737476039,448906924853888,1), (1739880119,1718408268864788,0),
  (1740560519,1430497705424288,1), (1764549479,651330167700713,1), (1766052839,1219830768794138,0), (1768094039,356099078472638,1), (1770498119,1625600422483538,0), (1771178519,1337689859043038,1),
  (1771496039,1060407512677013,0), (1795167479,558522321319463,1), (1796670839,1127022922412888,1), (1797033719,1116394705338413,1), (1801116119,1532792576102288,1), (1801796519,1244882012661788,1),
  (1825785479,465714474938213,0), (1826608439,1322125639472138,0), (1829330039,170483385710138,0), (1831734119,1439984729721038,1), (1832414519,1152074166280538,1), (1832732039,874791819914513,1),
  (1866286471,1955852052442598,0), (1899840903,1350355377120758,1), (1933395335,339607925569868,0), (1966949767,507350264721428,1), (2000504199,1080859713340688,1), (2034058631,189755981642273,1),
  (2067613063,973511308711433,0), (2101167495,1216401590837168,1), (2134721927,1201830929287853,1), (2168276359,1510344423061238,0), (2201830791,734643127465073,0), (2235385223,1547280377773358,1),
  (2254437479,1310265877007588,1), (2257982039,1015034787779513,1), (2260386119,140674880383538,0), (2282742119,481264945198538,0), (2285055479,1217458030626338,0), (2285878439,2073869195160263,0),
  (2286558839,1785958631719763,1), (2286921719,1775330414645288,1), (2291004119,47867034002288,0), (2321622119,2098920439027913,0), (2322302519,1811009875587413,0), (2343978119,295649252436038,0),
  (2346291479,1031842337863838,1), (2347794839,1600342938957263,0), (2348157719,1589714721882788,1), (2349836039,736611248635763,1), (2353238039,1440919682840138,1), (2374596119,202841406054788,1),
  (2377732439,1795445656016513,0), (2380454039,643803402254513,0), (2382858119,1913304746265413,0), (2408350439,1702637809635263,0), (2411072039,550995555873263,1), (2414156519,1532586336443663,0),
  (2438145479,753418798720088,0), (2438968439,1609829963254013,0), (2439648839,1321919399813513,0), (2440011719,1311291182739038,1), (2444094119,1727689053502913,1), (2444774519,1439778490062413,0),
  (2468763479,660610952338838,0), (2475392519,1346970643681163,1), (2475710039,1069688297315138,1), (2509264471,591576710638223,0), (2542818903,180976512717008,1), (2576373335,2093676222175493,0),
  (2609927767,1092039696923303,0), (2643482199,1275756190741313,1), (2677036631,969341891244773,0), (2710591063,1947993695714558,1), (2744145495,826608636035918,0), (2777699927,1786520361489728,1),
  (2811254359,1705240900461863,1), (2844808791,1514229037067573,1), (2878363223,377901513369608,0), (2895102119,768969268980413,1), (2897415479,1505162354408213,1), (2900960039,1209931265180138,0),
  (2903364119,335571357784163,1), (2904362039,1914239699384513,0), (2925720119,676161422599163,1), (2959274551,1475763446720873,1), (2964600119,149955665021663,0), (2990772839,1795239416357888,1),
  (3017574119,397737883455413,0), (3021390839,1702431569976638,1), (3026516519,1820290660225538,0), (3026834039,1543008313859513,1), (3050505479,1041123122501963,1), (3051328439,1897534287035888,0),
  (3052371719,1598995506520913,1), (3056454119,2015393377284788,0), (3057452039,1450200467478263,0), (3078810119,212122190692913,0), (3082989719,1506187660139663,0), (3084668039,653084186892638,0),
  (3087072119,1922585530903538,1), (3087752519,1634674967463038,1), (3111741479,855507429739463,1), (3113244839,1424008030832888,0), (3113607719,1413379813758413,0), (3117690119,1829777684522288,1),
  (3118688039,1264584774715763,0), (3152242471,1371162620240723,0), (3185796903,1155458899720133,1), (3219351335,1703883267374243,1), (3252905767,1676729129125178,0), (3286460199,1470652668141938,0),
  (3320014631,1748927800847273,0), (3353569063,778614831310808,1), (3387123495,436815681234668,1), (3420677927,227348542284728,0), (3454232359,1900137377862488,1), (3487786791,149953695263198,1),
  (3521341223,1352383900372733,1), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 693367175630803, [
  (6065280,974106491512828,1), (26959921,1690480326118931,1), (60514353,1296572690438951,0), (67301280,881298645131578,0), (78586200,74029480779928,1), (79425360,1760849899363228,1),
  (112764960,1043342127006853,1), (122472000,507751482868303,0), (140661360,1668042052981978,0), (174215792,1518783410419738,1), (207770224,1497066671775448,0), (241324656,1886587028658733,0),
  (274879088,1168185726554218,1), (306180000,229327943724553,0), (316129921,1290375388386431,0), (349684353,1840014190915826,1), (369466801,964453873767731,0), (385106400,62067580579678,1),
  (400084801,871646027386481,0), (430702801,778838181005231,0), (436039081,15374320145531,0), (438601921,919144002861431,1), (455611921,391170476781431,1), (461320801,686030334623981,0),
  (463170960,1465102228894978,0), (466657081,2066427725171156,0), (469219921,826336156480181,1), (491938801,593222488242731,0), (497275081,1973619878789906,0), (527893081,1880812032408656,1),
  (530455921,640720463717681,1), (547465921,112746937637681,1), (558511081,1788004186027406,1), (568814400,1927505292842803,0), (568973160,566309796607228,0), (578083921,19939091256431,1),
  (608701921,2070992496282056,1), (630050400,1834697446461553,0), (654010200,597141643478053,0), (667715281,456520949944406,0), (691286400,1741889600080303,0), (724840832,2042852132296438,1),
  (752681160,287886257463478,1), (759569281,178097410800656,1), (776482200,411525950715553,0), (810036632,580347787369813,0), (813917160,195078411082228,0), (830586960,908255150607478,1),
  (837718200,318718104334303,1), (871272632,209116401844813,1), (875153160,102270564700978,0), (908707592,1258508961234988,1), (920590801,1437773890312106,0), (924605280,1725850047200953,1),
  (951208801,1344966043930856,1), (954759960,839164864968103,0), (986822881,1013780507549156,0), (987163081,488694336689906,0), (997126200,825773036468053,1), (1012444801,1159350351168356,0),
  (1017440881,920972661167906,1), (1017781081,395886490308656,1), (1048058881,828164814786656,1), (1048399081,303078643927406,0), (1077231960,653549172205603,0), (1078676881,735356968405406,1),
  (1098589921,586066954182056,0), (1104298801,880926812024606,1), (1109294881,642549122024156,1), (1109635081,117462951164906,1), (1119598200,640157343705553,0), (1120437360,183116510881978,1),
  (1134916801,788118965643356,1), (1168471233,2032019384721251,1), (1170871081,2075708509809281,1), (1204425513,1093811607389426,0), (1230785280,1261810815294703,1), (1242909360,2141362069526353,0),
  (1249457281,837033120107531,1), (1282297921,29219875894556,0), (1303306200,361733804561803,1), (1310693281,651417427345031,0), (1325905081,142506338283656,1), (1353257280,1076195122532203,0),
  (1356523081,49698491902406,1), (1360203721,1984578079318181,1), (1364542200,268925958180553,1), (1398096632,9947817229813,0), (1402547281,372993888201281,0), (1425778200,176118111799303,1),
  (1426617360,1862938530382603,0), (1460171792,154508068615363,1), (1493726224,327687807371698,1), (1527280656,1496794073857483,0), (1530900000,517032267506428,1), (1563568801,1632670367712731,0),
  (1592136000,424224421125178,1), (1599182881,1301484831331031,1), (1630141081,683590814090531,0), (1653372000,331416574743928,0), (1672581960,704077888568728,0), (1691036881,1023061292187281,0),
  (1691377081,497975121328031,0), (1716658801,1168631135806481,1), (1721654881,930253445806031,1), (1733817960,611270042187478,0), (1752272881,837445599424781,1), (1777894801,983015443043981,0),
  (1783231081,219551582184281,0), (1788515521,1210354400839931,0), (1793534400,71348365217803,1), (1813849081,126743735803031,1), (1819473721,592460383599431,1), (1844467081,33935889421781,0),
  (1849751521,1024738708077431,0), (1856289960,425654349424978,1), (1878730200,884845967259928,0), (1880369521,931930861696181,1), (1907647081,523018508446781,1), (1911327721,314036844455681,1),
  (1916006400,2029593923862178,0), (1939966200,792038120878678,1), (1941945721,221228998074431,0), (1968883081,337402815684281,0), (1972563721,128421151693181,0), (1999501081,244594969303031,1),
  (2014907281,660698211983156,0), (2045525281,567890365601906,1), (2072780280,1057633553255953,0), (2076143281,475082519220656,1), (2099873160,389974888482853,0), (2118243960,1219677035131228,1),
  (2123674200,513614581734928,1), (2134016280,964825706874703,0), (2145301200,157556542523053,0), (2178855632,1708331406006688,0), (2195252280,872017860493453,1), (2206537200,64748696141803,0),
  (2240091632,1337100020481688,0), (2246146200,327998888972428,0), (2256488280,779210014112203,1), (2267773200,2115802101167428,0), (2301327632,965868634956688,1), (2303396881,1310765615969156,0),
  (2317724280,686402167730953,0), (2329009200,2022994254786178,1), (2362563632,594637249431688,1), (2363187960,848445649606228,0), (2364632881,1125149923206656,1), (2370257521,1590866571003056,1),
  (2372895000,312855005467678,1), (2390245200,1930186408404928,1), (2423799632,223405863906688,1), (2431493521,1405250878240556,1), (2465047953,584427149206826,0), (2498602385,1770782722533371,0),
  (2520007081,810722832228656,0), (2523347521,1126827339096806,1), (2528865360,192397295520103,0), (2550625081,717914985847406,1), (2556603000,34431466323928,1), (2584923721,416125475475056,0),
  (2590101360,99589449138853,1), (2623655792,1676556749267863,1), (2642479081,439491446703656,0), (2676033513,980527109187551,0), (2696765400,1918224508204678,1), (2703715081,253875753941156,0),
  (2713593960,1270205751494353,0), (2719642921,436543201678931,1), (2753197353,568546695492701,0), (2758001400,1825416661823428,0), (2773809360,1965027161401978,1), (2780878921,250927508916431,0),
  (2814433353,1969945175849576,0), (2819237400,1732608815442178,0), (2852791832,2005728993743938,1), (2880473400,1639800969060928,0), (2897301960,991782212350603,1), (2930856392,100060798738363,0),
  (2941709400,1546993122679678,0), (2958537960,898974365969353,1), (2992092392,1872690664620238,1), (3019773960,806166519588103,1), (3026905200,216629473314928,1), (3060459632,1944623129174188,0),
  (3074471521,1600147355641181,0), (3088141200,123821626933678,0), (3105089521,1507339509259931,0), (3138643953,992781673284326,0), (3172198385,1260339567436496,0), (3175028280,1530953569800328,0),
  (3186812160,1958427492325978,1), (3196943521,1228915970116181,0), (3220491960,1692997051675603,1), (3236264280,1438145723419078,1), (3247549200,630876559067428,0), (3281103632,1457750220777313,0),
  (3301384921,817055371842056,0), (3308785200,538068712686178,1), (3342339632,1086518835252313,1), (3358736280,1252530030656578,0), (3370021200,445260866304928,0), (3403575632,715287449727313,1),
  (3423856921,445823986317056,0), (3457411353,605669834045201,1), (3465435960,1321765666150603,1), (3471484921,1968903865262681,0), (3492493200,259645173542428,1), (3493332360,1946465592125728,0),
  (3502102921,1876096018881431,0), (3526671960,1228957819769353,0), (3536379000,693367175630803,1)
])

private lemma valid_cons {o : Orbit} {os : List Orbit}
    (ho : OrbitValid o) (hos : ∀ x ∈ os, OrbitValid x) : ∀ x ∈ o :: os, OrbitValid x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ho
  · exact hos x hx'

private def orb0_ok : PLift (OrbitValid orb0) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb1_ok : PLift (OrbitValid orb1) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb2_ok : PLift (OrbitValid orb2) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb3_ok : PLift (OrbitValid orb3) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb4_ok : PLift (OrbitValid orb4) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb5_ok : PLift (OrbitValid orb5) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb6_ok : PLift (OrbitValid orb6) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb7_ok : PLift (OrbitValid orb7) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb8_ok : PLift (OrbitValid orb8) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb9_ok : PLift (OrbitValid orb9) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb10_ok : PLift (OrbitValid orb10) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb11_ok : PLift (OrbitValid orb11) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb12_ok : PLift (OrbitValid orb12) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb13_ok : PLift (OrbitValid orb13) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb14_ok : PLift (OrbitValid orb14) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb15_ok : PLift (OrbitValid orb15) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb16_ok : PLift (OrbitValid orb16) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb17_ok : PLift (OrbitValid orb17) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb18_ok : PLift (OrbitValid orb18) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb19_ok : PLift (OrbitValid orb19) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb20_ok : PLift (OrbitValid orb20) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb21_ok : PLift (OrbitValid orb21) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb22_ok : PLift (OrbitValid orb22) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb23_ok : PLift (OrbitValid orb23) := ⟨checkOrbitW_sound (by decide +kernel)⟩
private def orb24_ok : PLift (OrbitValid orb24) := ⟨checkOrbitW_sound (by decide +kernel)⟩

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19, orb20, orb21, orb22, orb23, orb24]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok.down (valid_cons orb1_ok.down (valid_cons orb2_ok.down (valid_cons orb3_ok.down (valid_cons orb4_ok.down (valid_cons orb5_ok.down (valid_cons orb6_ok.down (valid_cons orb7_ok.down (valid_cons orb8_ok.down (valid_cons orb9_ok.down (valid_cons orb10_ok.down (valid_cons orb11_ok.down (valid_cons orb12_ok.down (valid_cons orb13_ok.down (valid_cons orb14_ok.down (valid_cons orb15_ok.down (valid_cons orb16_ok.down (valid_cons orb17_ok.down (valid_cons orb18_ok.down (valid_cons orb19_ok.down (valid_cons orb20_ok.down (valid_cons orb21_ok.down (valid_cons orb22_ok.down (valid_cons orb23_ok.down (valid_cons orb24_ok.down ((fun _ h => by cases h))))))))))))))))))))))))))

private def list_0 : List ℕ := [1616475, 1617189, 1617653, 1617765, 1619025, 1619235, 1625925, 1626639, 1627733, 1628475, 1628685, 1636089, 1636553, 1637183, 1637925, 1638135, 1638233, 1645539, 1646003, 1646115, 1647375, 1647585, 1654989, 1655243, 1656083, 1656825, 1657035, 1657133, 1787289, 1788383]
private def rows_ok_0 : PLift (checkRows orbitTable list_0 [
  [(0,0,0),(0,1,0),(1,11,5),(2,6,24),(7,91,2),(18,96,95),(8,146,84),(16,130,102),(20,31,23),(15,80,61),(5,10,7),(6,92,90),(9,106,87),(10,52,35),(19,153,148),(21,34,28),(12,7,117),(11,150,102),(17,88,168),(22,121,3),(24,83,185),(23,0,51),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,30),(7,30,58),(18,72,75),(8,156,96),(16,157,134),(20,125,119),(13,10,6),(5,54,57),(6,5,6),(9,79,60),(10,8,161),(19,35,25),(21,5,182),(12,78,18),(11,65,175),(17,6,78),(22,0,54),(24,17,129),(23,0,52),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,3,23),(18,99,102),(8,61,7),(16,33,8),(20,108,101),(14,9,63),(4,42,46),(3,15,18),(9,39,21),(10,122,105),(19,146,138),(21,77,65),(12,5,120),(11,161,112),(17,45,118),(22,151,30),(24,110,210),(23,0,53),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,50,88),(18,59,63),(8,116,62),(16,83,71),(20,170,160),(15,53,40),(5,32,36),(6,4,10),(9,49,32),(10,12,173),(19,176,167),(21,167,162),(12,146,89),(11,18,133),(17,16,90),(22,78,147),(24,40,151),(23,0,54),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,38,15),(18,67,79),(8,49,0),(16,69,39),(20,81,72),(15,27,12),(5,40,49),(6,37,46),(9,154,133),(10,86,63),(19,69,65),(21,50,42),(12,164,109),(11,130,87),(17,58,138),(22,118,2),(24,21,135),(23,0,55),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,28,30),(7,35,47),(18,69,82),(8,157,101),(16,61,31),(20,64,60),(15,50,37),(5,42,52),(6,0,14),(9,81,63),(10,6,163),(19,15,11),(21,67,60),(12,19,142),(11,99,45),(17,95,177),(22,122,6),(24,57,167),(23,0,56),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,26,19),(7,75,37),(18,147,31),(8,159,124),(16,122,108),(20,87,79),(15,34,23),(5,76,13),(6,76,13),(9,84,70),(10,132,123),(19,161,155),(21,36,32),(12,21,168),(11,147,116),(17,162,67),(22,27,104),(24,85,188),(23,0,57),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,24),(7,13,2),(18,126,1),(8,168,135),(16,151,138),(20,3,177),(13,22,19),(5,14,68),(6,93,43),(9,53,42),(10,92,79),(19,42,37),(21,8,4),(12,96,65),(11,54,22),(17,75,159),(22,85,158),(24,19,134),(23,0,58),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,27),(7,68,61),(18,156,45),(8,41,15),(16,9,2),(20,120,117),(14,25,22),(4,17,52),(3,13,42),(9,156,142),(10,152,143),(19,10,3),(21,126,123),(12,116,87),(11,44,14),(17,50,130),(22,73,153),(24,208,101),(23,0,59),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,28,30),(7,20,47),(18,121,8),(8,65,37),(16,60,47),(20,138,136),(15,60,56),(5,111,60),(6,12,78),(9,123,115),(10,162,156),(19,76,72),(21,52,48),(12,9,157),(11,127,105),(17,129,42),(22,24,102),(24,26,138),(23,0,60),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,24),(7,18,80),(18,123,11),(8,171,142),(16,54,41),(20,123,121),(15,4,82),(5,2,63),(6,88,45),(9,55,45),(10,91,80),(19,22,20),(21,71,64),(12,39,14),(11,94,69),(17,169,74),(22,29,109),(24,61,172),(23,0,61),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,26,19),(7,87,37),(18,25,97),(8,9,6),(16,145,144),(20,55,53),(13,8,7),(5,81,75),(6,77,73),(9,27,26),(10,171,167),(19,48,47),(21,11,10),(12,115,114),(11,46,42),(17,150,60),(22,173,81),(24,20,137),(23,0,62),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,60,88),(18,53,132),(8,87,85),(16,20,19),(20,40,39),(14,2,1),(4,53,51),(3,52,48),(9,164,163),(10,112,111),(19,157,156),(21,85,84),(12,44,41),(11,148,145),(17,12,99),(22,150,51),(24,115,6),(23,0,63),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,55,6),(18,56,141),(8,55,54),(16,5,4),(20,174,173),(14,55,54),(4,58,57),(3,59,58),(9,126,125),(10,56,55),(19,14,13),(21,128,127),(12,135,134),(11,38,37),(17,119,33),(22,159,70),(24,211,106),(23,0,64),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,24),(7,5,80),(18,20,101),(8,72,74),(16,53,55),(20,13,14),(15,18,20),(5,65,70),(6,102,111),(9,98,99),(10,71,72),(19,78,79),(21,54,55),(12,26,30),(11,118,121),(17,28,114),(22,114,23),(24,29,142),(23,0,65),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,3,23),(18,22,102),(8,10,13),(16,45,49),(20,1,2),(15,41,42),(5,66,72),(6,72,74),(9,30,31),(10,169,172),(19,28,29),(21,72,74),(12,59,61),(11,84,88),(17,62,152),(22,119,28),(24,63,176),(23,0,66),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,24),(7,45,80),(18,64,146),(8,57,59),(16,168,170),(20,99,100),(14,17,18),(4,18,22),(3,51,54),(9,120,121),(10,30,32),(19,130,131),(21,175,176),(12,119,122),(11,12,17),(17,125,44),(22,10,106),(24,170,56),(23,0,67),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,72,65),(18,83,34),(8,21,43),(16,139,149),(20,112,116),(13,18,20),(5,35,84),(6,54,96),(9,1,10),(10,76,87),(19,54,56),(21,12,16),(12,132,160),(11,39,66),(17,47,135),(22,80,5),(24,24,141),(23,0,68),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,48,32),(18,105,65),(8,100,125),(16,15,24),(20,92,97),(14,29,35),(4,31,56),(3,38,7),(9,135,145),(10,16,22),(19,163,170),(21,86,91),(12,63,84),(11,139,165),(17,79,176),(22,49,155),(24,118,9),(23,0,69),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,4,6),(18,68,26),(8,158,12),(16,77,82),(20,156,158),(15,85,6),(5,12,59),(6,53,103),(9,147,159),(10,84,95),(19,1,7),(21,171,174),(12,35,58),(11,166,21),(17,55,147),(22,163,89),(24,44,161),(23,0,70),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,81,23),(18,80,40),(8,90,118),(16,44,63),(20,66,69),(15,54,59),(5,22,77),(6,80,23),(9,71,82),(10,151,159),(19,82,86),(21,56,62),(12,47,77),(11,113,134),(17,102,19),(22,19,128),(24,30,146),(23,0,71),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,25,13),(7,78,54),(18,81,42),(8,23,50),(16,37,56),(20,51,57),(15,77,2),(5,24,79),(6,48,109),(9,3,13),(10,75,89),(19,33,39),(21,75,83),(12,80,106),(11,77,106),(17,136,54),(22,25,136),(24,66,178),(23,0,72),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,57,11),(18,137,124),(8,32,83),(16,135,156),(20,162,171),(13,3,9),(5,105,95),(6,28,17),(9,150,165),(10,158,175),(19,58,61),(21,15,19),(12,155,34),(11,30,86),(17,115,40),(22,167,107),(24,28,145),(23,0,73),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,36,32),(18,3,153),(8,14,63),(16,14,40),(20,159,167),(14,41,51),(4,25,14),(3,6,60),(9,6,23),(10,0,15),(19,43,51),(21,66,78),(12,49,101),(11,174,55),(17,117,41),(22,143,68),(24,86,193),(23,0,74),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,27,70),(18,10,2),(8,78,133),(16,174,18),(20,104,113),(14,48,60),(4,6,2),(3,34,31),(9,73,89),(10,42,61),(19,26,34),(21,130,135),(12,4,54),(11,20,79),(17,86,13),(22,157,97),(24,2,116),(23,0,75),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,25,13),(7,62,54),(18,133,131),(8,104,160),(16,36,70),(20,124,129),(15,9,22),(5,91,87),(6,62,56),(9,44,64),(10,54,77),(19,87,89),(21,61,70),(12,66,123),(11,107,151),(17,173,93),(22,110,46),(24,33,152),(23,0,76),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,60,88),(18,135,132),(8,34,91),(16,28,64),(20,111,118),(15,32,46),(5,94,90),(6,25,20),(9,153,171),(10,157,1),(19,41,50),(21,79,90),(12,97,154),(11,72,122),(17,34,128),(22,116,50),(24,69,181),(23,0,77),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,25,13),(7,14,54),(18,17,14),(8,81,141),(16,163,173),(20,30,37),(14,11,23),(4,33,32),(3,25,24),(9,68,88),(10,13,34),(19,139,149),(21,178,0),(12,158,43),(11,172,59),(17,98,21),(22,8,132),(24,174,65),(23,0,78),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,26,19),(18,117,148),(8,48,131),(16,79,38),(20,44,89),(13,13,24),(5,37,89),(6,58,105),(9,127,96),(10,64,36),(19,110,165),(21,30,96),(12,83,165),(11,104,2),(17,72,59),(22,148,94),(24,53,192),(23,0,91),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,24),(7,82,80),(18,150,39),(8,97,11),(16,112,87),(20,157,29),(14,7,27),(4,35,1),(3,45,17),(9,52,22),(10,127,101),(19,90,133),(21,146,6),(12,100,13),(11,96,173),(17,49,32),(22,137,87),(24,23,169),(23,0,92),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_1 : List ℕ := [1789125, 1796025, 1796739, 1796993, 1797203, 1797315, 1798575, 1808025, 1808235, 1814925, 1815639, 1816103, 1816215, 1816733, 1817783, 1824375, 1825343, 1826183, 1826925, 1834793, 1835633, 1836585, 1843989, 1844243, 1844453, 1844565, 1845825, 1846035, 1853439, 1855485]
private def rows_ok_1 : PLift (checkRows orbitTable list_1 [
  [(0,0,0),(0,1,0),(1,10,5),(2,23,27),(7,34,61),(18,114,154),(8,119,31),(16,155,115),(20,0,47),(15,36,65),(5,26,82),(6,82,27),(9,24,173),(10,141,115),(19,144,21),(21,95,143),(12,170,82),(11,167,92),(17,126,112),(22,79,38),(24,58,197),(23,0,93),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,69,83),(18,44,109),(8,56,163),(16,48,12),(20,5,52),(15,44,84),(5,53,38),(6,7,110),(9,130,104),(10,18,174),(19,73,112),(21,68,134),(12,29,133),(11,11,123),(17,57,48),(22,174,145),(24,119,39),(23,0,94),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,9,52),(18,16,90),(8,64,3),(16,74,46),(20,96,149),(13,26,11),(5,108,100),(6,31,18),(9,100,78),(10,148,124),(19,114,177),(21,33,101),(12,99,37),(11,97,27),(17,145,134),(22,48,16),(24,55,196),(23,0,95),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,77,70),(18,47,116),(8,40,151),(16,128,100),(20,91,146),(14,24,57),(4,27,19),(3,9,63),(9,131,110),(10,164,145),(19,104,158),(21,104,153),(12,175,104),(11,68,169),(17,148,137),(22,15,161),(24,113,35),(23,0,96),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,74,15),(18,48,118),(8,144,80),(16,120,96),(20,74,130),(14,44,12),(4,4,0),(3,26,22),(9,62,40),(10,94,68),(19,64,108),(21,116,161),(12,27,137),(11,23,131),(17,9,175),(22,21,169),(24,150,72),(23,0,97),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,24),(7,33,80),(18,4,85),(8,25,138),(16,166,152),(20,143,16),(15,16,55),(5,83,73),(6,29,22),(9,69,50),(10,153,130),(19,84,127),(21,14,63),(12,0,108),(11,52,153),(17,155,144),(22,139,101),(24,79,0),(23,0,98),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,17,6),(18,13,94),(8,132,70),(16,148,121),(20,50,107),(15,72,29),(5,96,93),(6,64,61),(9,0,157),(10,44,29),(19,151,30),(21,98,149),(12,11,128),(11,156,110),(17,26,18),(22,166,144),(24,62,200),(23,0,99),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,31,16),(7,1,42),(18,71,29),(8,148,113),(16,143,129),(20,110,161),(15,28,74),(5,43,103),(6,41,86),(9,148,134),(10,126,118),(19,154,40),(21,99,152),(12,32,3),(11,149,126),(17,101,92),(22,75,58),(24,64,203),(23,0,100),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,90,70),(18,74,30),(8,73,46),(16,137,124),(20,94,152),(15,51,14),(5,44,104),(6,1,60),(9,75,65),(10,50,40),(19,106,171),(21,111,160),(12,64,33),(11,117,93),(17,133,127),(22,83,61),(24,98,18),(23,0,101),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,30),(7,43,58),(18,151,143),(8,79,69),(16,29,23),(20,115,169),(15,35,3),(5,78,51),(6,79,55),(9,76,72),(10,9,4),(19,80,128),(21,73,139),(12,68,53),(11,170,154),(17,25,24),(22,170,162),(24,124,45),(23,0,102),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,29,4),(7,66,29),(18,129,111),(8,88,75),(16,68,62),(20,26,85),(13,23,12),(5,18,0),(6,97,81),(9,47,43),(10,131,128),(19,123,4),(21,37,110),(12,140,129),(11,80,74),(17,113,111),(22,45,41),(24,60,202),(23,0,103),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,24),(7,45,80),(18,155,146),(8,2,165),(16,110,106),(20,8,65),(14,36,16),(4,16,8),(3,2,57),(9,12,7),(10,78,73),(19,75,120),(21,121,168),(12,67,57),(11,4,171),(17,153,151),(22,17,12),(24,154,78),(23,0,104),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,25,13),(7,0,54),(18,115,103),(8,53,45),(16,162,160),(20,70,132),(15,8,58),(5,106,92),(6,95,83),(9,18,16),(10,138,135),(19,91,145),(21,17,80),(12,38,28),(11,35,26),(17,124,121),(22,133,127),(24,82,8),(23,0,105),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,40,88),(18,0,149),(8,137,129),(16,97,94),(20,145,24),(14,26,6),(4,20,12),(3,14,3),(9,149,146),(10,21,19),(19,101,162),(21,151,21),(12,162,153),(11,73,63),(17,85,84),(22,37,35),(24,32,179),(23,0,106),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,27,70),(18,10,2),(8,140,133),(16,85,84),(20,68,128),(14,49,28),(4,47,44),(3,0,61),(9,143,141),(10,168,165),(19,53,102),(21,22,92),(12,144,139),(11,47,43),(17,96,94),(22,60,59),(24,199,132),(23,0,107),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,24),(7,28,2),(18,49,76),(8,95,109),(16,22,30),(20,166,48),(15,71,48),(5,33,62),(6,59,84),(9,51,57),(10,93,97),(19,83,136),(21,76,144),(12,85,102),(11,158,0),(17,100,103),(22,76,86),(24,126,49),(23,0,108),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,24),(7,33,80),(18,54,85),(8,77,98),(16,109,116),(20,75,142),(14,47,30),(4,11,34),(3,30,47),(9,54,59),(10,57,62),(19,115,184),(21,107,163),(12,51,73),(11,41,60),(17,15,17),(22,100,112),(24,120,43),(23,0,109),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,21,32),(18,60,91),(8,153,1),(16,91,98),(20,21,80),(14,56,37),(4,61,15),(3,62,20),(9,118,128),(10,104,113),(19,105,175),(21,154,24),(12,8,25),(11,61,83),(17,160,164),(22,125,141),(24,36,182),(23,0,110),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,59,15),(18,24,51),(8,4,24),(16,133,140),(20,43,103),(15,19,81),(5,69,5),(6,108,40),(9,92,101),(10,116,121),(19,172,59),(21,103,159),(12,70,91),(11,137,155),(17,66,69),(22,71,84),(24,70,209),(23,0,111),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,16,23),(18,108,12),(8,92,139),(16,104,123),(20,135,20),(14,14,0),(4,50,40),(3,19,4),(9,29,41),(10,136,155),(19,118,9),(21,108,166),(12,76,118),(11,33,82),(17,82,91),(22,7,33),(24,123,47),(23,0,112),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,27),(7,7,61),(18,112,23),(8,166,38),(16,89,103),(20,71,140),(14,21,10),(4,37,24),(3,46,36),(9,93,109),(10,10,23),(19,109,182),(21,156,27),(12,23,75),(11,53,103),(17,56,63),(22,34,53),(24,37,184),(23,0,113),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,24),(7,45,80),(18,84,146),(8,117,172),(16,118,142),(20,77,147),(15,78,63),(5,28,11),(6,50,33),(9,175,14),(10,119,134),(19,117,8),(21,117,172),(12,121,1),(11,100,142),(17,1,11),(22,164,11),(24,102,34),(23,0,114),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,26,19),(7,24,37),(18,140,78),(8,127,27),(16,43,76),(20,12,78),(13,4,0),(5,109,23),(6,32,63),(9,140,168),(10,27,47),(19,137,36),(21,39,129),(12,22,95),(11,56,124),(17,154,170),(22,135,165),(24,68,1),(23,0,115),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,25,13),(7,0,54),(18,5,103),(8,106,8),(16,99,131),(20,9,73),(14,42,34),(4,28,43),(3,10,21),(9,2,25),(10,43,70),(19,124,18),(21,109,170),(12,92,169),(11,25,101),(17,156,172),(22,96,140),(24,125,51),(23,0,116),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,89,88),(18,6,104),(8,39,111),(16,95,125),(20,175,61),(14,61,52),(4,5,23),(3,28,44),(9,102,129),(10,146,170),(19,85,147),(21,125,180),(12,127,20),(11,152,62),(17,20,30),(22,105,146),(24,158,91),(23,0,117),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,27),(7,46,61),(18,127,66),(8,93,170),(16,150,169),(20,58,126),(15,38,30),(5,85,4),(6,30,68),(9,112,137),(10,33,58),(19,103,178),(21,20,102),(12,94,172),(11,8,91),(17,167,5),(22,36,66),(24,89,14),(23,0,118),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,24),(7,33,80),(18,136,85),(8,25,102),(16,117,152),(20,151,42),(15,10,1),(5,98,15),(6,65,91),(9,38,66),(10,102,125),(19,180,70),(21,106,165),(12,110,12),(11,128,29),(17,39,51),(22,63,111),(24,75,5),(23,0,119),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,31,23),(18,138,88),(8,130,35),(16,114,146),(20,137,25),(15,33,25),(5,99,20),(6,26,70),(9,144,174),(10,26,51),(19,122,17),(21,118,177),(12,141,46),(11,95,157),(17,71,83),(22,74,117),(24,105,38),(23,0,120),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,8,65),(18,37,7),(8,143,68),(16,35,80),(20,63,139),(13,16,15),(5,61,30),(6,8,87),(9,114,152),(10,108,140),(19,141,46),(21,40,132),(12,45,143),(11,48,140),(17,53,68),(22,40,90),(24,73,4),(23,0,121),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,25,13),(7,14,54),(18,33,14),(8,145,71),(16,107,153),(20,11,82),(15,68,67),(5,45,29),(6,2,89),(9,116,158),(10,107,144),(19,126,27),(21,122,179),(12,163,88),(11,85,6),(17,142,163),(22,160,39),(24,107,41),(23,0,122),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_2 : List ℕ := [1855583, 1985025, 1985739, 1986833, 1987575, 1987883, 1994475, 2006475, 2014553, 2022825, 2024003, 2025585, 2025683, 2032989, 2033243, 2033565, 2034825, 2035133, 2041725, 2043015, 2043533, 2044275, 2044485, 2051889, 2052353, 2052465, 2053725, 2054033]
private def rows_ok_2 : PLift (checkRows orbitTable list_2 [
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,53,23),(18,77,58),(8,22,123),(16,75,93),(20,114,6),(14,38,39),(4,7,62),(3,16,1),(9,36,74),(10,142,2),(19,67,129),(21,26,113),(12,48,151),(11,15,120),(17,35,52),(22,56,115),(24,205,148),(23,0,123),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,41,19),(18,46,62),(8,155,105),(16,127,105),(20,28,144),(15,45,57),(5,58,86),(6,9,39),(9,122,107),(10,65,46),(19,159,94),(21,112,29),(12,72,24),(11,40,159),(17,97,3),(22,142,20),(24,157,117),(23,0,136),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,27),(7,63,76),(18,19,41),(8,161,115),(16,154,136),(20,122,56),(13,27,2),(5,1,27),(6,35,69),(9,94,80),(10,17,5),(19,38,142),(21,69,1),(12,145,98),(11,115,76),(17,14,89),(22,9,77),(24,96,54),(23,0,137),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,28,30),(7,35,47),(18,52,82),(8,33,169),(16,13,1),(20,59,176),(14,33,46),(4,9,30),(3,35,56),(9,20,8),(10,85,69),(19,6,116),(21,173,120),(12,166,126),(11,109,71),(17,158,61),(22,4,65),(24,67,25),(23,0,138),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,73,32),(18,15,43),(8,58,17),(16,65,42),(20,76,17),(15,73,5),(5,101,21),(6,66,94),(9,169,160),(10,98,82),(19,74,185),(21,131,44),(12,52,16),(11,9,144),(17,65,146),(22,134,18),(24,99,59),(23,0,139),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,21,32),(18,60,91),(8,36,1),(16,171,164),(20,164,102),(14,59,8),(4,38,59),(3,27,49),(9,17,4),(10,49,37),(19,121,68),(21,43,169),(12,147,111),(11,90,49),(17,166,70),(22,32,103),(24,15,195),(23,0,140),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,22,52),(18,100,152),(8,167,149),(16,119,111),(20,84,22),(15,83,21),(5,16,97),(6,99,71),(9,97,90),(10,149,139),(19,166,99),(21,114,35),(12,90,74),(11,31,7),(17,171,76),(22,42,124),(24,160,122),(23,0,141),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,44,6),(18,128,70),(8,82,99),(16,50,57),(20,10,133),(15,64,13),(5,8,34),(6,15,47),(9,113,117),(10,83,90),(19,81,19),(21,133,58),(12,93,112),(11,168,10),(17,37,123),(22,129,43),(24,103,71),(23,0,143),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,28,30),(7,84,47),(18,57,35),(8,108,150),(16,10,27),(20,90,34),(14,4,32),(4,60,41),(3,53,33),(9,155,166),(10,31,39),(19,169,107),(21,148,94),(12,130,171),(11,24,70),(17,87,8),(22,62,1),(24,187,159),(23,0,144),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,30),(7,64,58),(18,106,113),(8,30,94),(16,101,132),(20,67,19),(15,26,69),(5,107,6),(6,36,44),(9,19,37),(10,38,60),(19,181,119),(21,119,46),(12,149,40),(11,3,75),(17,36,131),(22,130,64),(24,165,133),(23,0,145),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,24),(7,67,80),(18,110,125),(8,120,16),(16,7,34),(20,148,93),(14,31,3),(4,36,45),(3,40,50),(9,124,151),(10,110,129),(19,174,111),(21,150,100),(12,148,42),(11,16,89),(17,161,81),(22,154,99),(24,189,163),(23,0,146),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,10,15),(18,87,98),(8,42,112),(16,26,67),(20,106,54),(15,79,43),(5,31,50),(6,51,75),(9,167,15),(10,166,14),(19,45,168),(21,145,93),(12,167,62),(11,119,13),(17,43,140),(22,131,72),(24,144,111),(23,0,147),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,51,70),(18,122,144),(8,89,162),(16,161,0),(20,27,155),(14,45,19),(4,63,10),(3,39,55),(9,86,108),(10,25,45),(19,140,96),(21,51,3),(12,50,124),(11,57,125),(17,106,29),(22,22,152),(24,22,207),(23,0,148),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,30),(7,79,58),(18,142,28),(8,52,147),(16,126,159),(20,41,168),(13,5,21),(5,3,64),(6,38,98),(9,136,170),(10,74,103),(19,62,2),(21,82,25),(12,69,161),(11,81,164),(17,22,120),(22,91,47),(24,104,77),(23,0,149),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,24),(7,56,80),(18,9,55),(8,28,121),(16,6,51),(20,35,165),(14,43,20),(4,29,3),(3,11,43),(9,172,28),(10,96,120),(19,52,179),(21,140,89),(12,136,55),(11,51,135),(17,23,122),(22,55,14),(24,162,131),(23,0,150),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,12,88),(18,130,18),(8,18,110),(16,66,86),(20,86,36),(15,39,7),(5,88,41),(6,34,106),(9,105,138),(10,81,114),(19,16,143),(21,45,2),(12,138,60),(11,36,129),(17,31,132),(22,175,138),(24,127,95),(23,0,151),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,86,15),(18,139,32),(8,122,47),(16,25,72),(20,178,127),(15,11,62),(5,102,56),(6,67,24),(9,34,67),(10,150,7),(19,92,49),(21,136,81),(12,152,79),(11,146,78),(17,73,7),(22,31,171),(24,109,81),(23,0,152),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,38,15),(18,21,79),(8,103,26),(16,158,3),(20,83,33),(14,13,50),(4,39,13),(3,29,12),(9,61,91),(10,106,137),(19,150,100),(21,53,9),(12,71,173),(11,50,141),(17,2,107),(22,113,67),(24,27,212),(23,0,153),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,26,19),(7,39,37),(18,61,145),(8,60,5),(16,92,141),(20,4,134),(15,17,76),(5,17,19),(6,101,107),(9,139,5),(10,28,66),(19,5,134),(21,124,59),(12,15,131),(11,160,111),(17,4,109),(22,123,93),(24,168,140),(23,0,154),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,85,32),(18,27,107),(8,29,154),(16,58,88),(20,141,95),(15,75,52),(5,39,46),(6,11,19),(9,83,119),(10,160,24),(19,23,152),(21,47,7),(12,159,103),(11,28,143),(17,105,38),(22,82,52),(24,128,97),(23,0,155),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,27),(7,34,61),(18,73,154),(8,114,66),(16,167,32),(20,32,163),(14,15,62),(4,48,55),(3,23,32),(9,35,77),(10,41,88),(19,44,173),(21,181,142),(12,107,56),(11,64,1),(17,64,174),(22,168,149),(24,80,48),(23,0,156),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,28,30),(7,71,47),(18,36,120),(8,136,86),(16,21,78),(20,49,7),(15,47,24),(5,47,67),(6,42,57),(9,11,48),(10,53,100),(19,95,57),(21,137,88),(12,2,125),(11,138,98),(17,149,77),(22,120,92),(24,112,87),(23,0,157),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,24),(7,67,80),(18,38,125),(8,67,20),(16,17,73),(20,38,172),(15,70,49),(5,48,71),(6,3,21),(9,111,161),(10,154,20),(19,55,183),(21,147,105),(12,31,156),(11,108,58),(17,10,116),(22,126,98),(24,149,121),(23,0,158),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,26,19),(7,49,37),(18,93,50),(8,76,51),(16,113,165),(20,150,105),(13,1,25),(5,25,80),(6,104,49),(9,85,132),(10,59,109),(19,71,24),(21,87,31),(12,105,81),(11,67,34),(17,165,104),(22,88,69),(24,108,84),(23,0,159),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,25,88),(18,119,89),(8,164,134),(16,172,59),(20,131,88),(14,53,40),(4,21,54),(3,8,37),(9,46,95),(10,3,48),(19,0,135),(21,155,115),(12,36,10),(11,163,136),(17,27,139),(22,57,44),(24,194,173),(23,0,160),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,27),(7,68,61),(18,86,45),(8,44,19),(16,52,90),(20,18,154),(15,31,15),(5,110,55),(6,100,52),(9,56,103),(10,67,117),(19,31,164),(21,49,13),(12,6,150),(11,19,162),(17,0,110),(22,172,156),(24,130,100),(23,0,161),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,24),(7,56,80),(18,92,55),(8,152,126),(16,16,81),(20,109,62),(15,0,66),(5,9,74),(6,16,85),(9,162,33),(10,133,11),(19,98,63),(21,138,97),(12,17,174),(11,132,114),(17,46,157),(22,26,13),(24,114,90),(23,0,162),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,24),(7,5,80),(18,134,101),(8,128,107),(16,147,11),(20,15,153),(14,5,58),(4,49,26),(3,5,41),(9,9,58),(10,99,147),(19,160,113),(21,57,18),(12,113,86),(11,32,5),(17,143,80),(22,108,95),(24,31,7),(23,0,163),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rows_ok_0.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_1.down) (checkRows_sound orbitTable_ok rows_ok_2.down))

end A249609CertH2

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 :=
  A249609CertH2.all_rows
