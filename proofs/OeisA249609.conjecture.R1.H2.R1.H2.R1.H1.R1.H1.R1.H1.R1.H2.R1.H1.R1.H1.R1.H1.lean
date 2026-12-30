import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

/-!
# Shared-orbit binary long-division parity certificate for `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1`

Verifies all 88 column-22 residue rows in `H1` via folded `2^22`-bit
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
  (45479,6610140478,0), (46440,4950784721,1), (52920,2331868421,1), (53039,8443381888,1), (54000,8617267541,1), (60480,5998351241,1),
  (60599,193795543,1), (61560,2200922606,0), (68040,9664834061,1), (68159,2027036953,0), (69120,5867405426,0), (75600,3248489126,0),
  (75719,3860278363,0), (76680,9533888246,0), (83160,6914971946,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 7395813734, [
  (283500,204925501859,0), (1820700,30449584859,1), (3137400,181387843484,0), (4914961,63931633768,0), (6016500,7741447484,1), (6048961,207024006268,1),
  (6640200,154877734859,1), (6962461,162610069393,1), (7956900,305815993484,0), (8096461,305702441893,0), (8676061,346901984893,0), (9230461,89508531268,1),
  (10093561,166481167393,0), (11340000,4285109984,0), (12253500,41959188734,0), (12537000,239488876859,0), (13993261,115638442768,1), (16821961,129256412518,1),
  (17577000,38502851234,0), (17860500,236032539359,0), (19089961,56154874393,0), (19681200,259086310484,1), (21137461,154833310018,1), (24097500,270250280609,1),
  (24217200,185984772359,0), (24268561,158704408018,1), (25011000,307924359359,1), (25250400,139393342859,0), (25533900,336923030984,1), (25634700,95774363609,0),
  (25900261,180963221518,0), (29862961,337673563768,0), (30114000,270595914359,1), (30454200,220202513609,1), (30737700,58445918609,1), (30996961,121479653143,1),
  (31770900,11854489109,1), (34178461,3964178143,0), (35437500,267139576859,0), (36351000,304813655609,1), (37807261,246288000268,0), (38090761,282061093393,1),
  (38291400,243601918484,1), (38443561,150927648643,1), (42588000,339031396859,1), (42903961,186804431893,1), (43495200,324411089234,0), (44811900,116063064734,0),
  (47219461,212381329393,0), (47911500,335575059359,1), (48031200,251309551109,1), (48636961,31960511893,1), (49347900,42961526609,0), (49714261,311612779018,1),
  (49770961,175052884393,1), (49997761,347385872143,0), (50350561,216252427393,0), (50634061,252025520518,0), (50765400,312037400984,1), (51131761,131191961518,0),
  (52265761,274284334018,1), (53644500,138391004984,1), (57362461,214800765643,1), (58496461,357893138143,1), (59251500,332464355609,1), (60165000,10852151234,0),
  (61407061,174257926768,1), (62541061,317350299268,0), (62811961,24183752518,1), (63038761,196516740268,1), (63675061,101156388643,0), (65488500,7395813734,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 60594252181, [
  (126000,95157627181,0), (1908900,153085843681,1), (2268000,323448719056,0), (2394000,358012094056,1), (4283039,161560309103,1), (4440539,63400324103,0),
  (6859739,107779697603,1), (8976539,326254790978,1), (9538200,305752271056,0), (10697400,48877268056,1), (12813239,205766865728,1), (12883500,1836514681,1),
  (12965400,311731734931,0), (15233400,215299918681,0), (15509639,120499019603,1), (15592500,26376510931,1), (15718500,60939885931,1), (15931739,274202348228,0),
  (17860500,289230977806,1), (17986500,323794352806,0), (18326700,201543695431,1), (20045639,24067203353,0), (25003739,81338715728,0), (25136039,27627230978,1),
  (26082000,29487214681,0), (26208000,64050589681,0), (27133139,277589558978,0), (29514539,29355399728,0), (29539739,344193182603,1), (29672039,290481697853,0),
  (30258900,25546989931,0), (31089539,125614399103,1), (33086639,16290443978,0), (33352200,11790766681,1), (33919200,167325954181,0), (34208039,194049881603,1),
  (35625539,29182582853,0), (36212400,221521326181,0), (36627239,238429255103,1), (38586539,195778050353,0), (39047400,280624697431,1), (39406500,91701289681,1),
  (40029239,345748534478,0), (40161539,292037049728,0), (40741139,347580393353,1), (43942500,258123940306,0), (44068500,292687315306,0), (44540039,293765218478,1),
  (51212700,240427492306,0), (51230639,349135745228,1), (52290000,32943552181,1), (54072900,90871768681,0), (54639900,246406956181,0), (54999000,57483548431,0),
  (55766639,252703928978,0), (56163539,91569474728,1), (56900639,48952833353,1), (57166200,77115545431,1), (57267000,320338015306,1), (57733200,232650732931,1),
  (59282039,160004957228,1), (60001200,136218916681,0), (60699539,354423941603,0), (60724739,309975441353,0), (60857039,256263956603,1), (62269200,39787100431,1),
  (62854139,146940001478,1), (63346500,191589443431,0), (63818039,63573140978,0), (65235539,257992125353,0), (65260739,213543625103,1), (65488500,60594252181,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 209680243081, [
  (1054019,110535550703,1), (1435259,187461773153,0), (2736119,197531565578,1), (2874719,192589002953,0), (3090780,156908882131,0), (4245300,67101383581,0),
  (4553759,255897255653,0), (4791780,264228161506,1), (5272200,37411444456,1), (7007519,208522718828,1), (7410719,96157186703,1), (8788619,343314943703,1),
  (8932500,59428314331,0), (9499500,214963501831,0), (10126019,276958201328,0), (10489500,212790946831,1), (10507259,353884423778,0), (11543519,112090902578,1),
  (12466800,166643903581,1), (13324619,246883127453,1), (13364219,194144354828,0), (14734800,70212087331,0), (15025500,19927314331,0), (15453000,51651554956,1),
  (15592500,175462501831,1), (15848280,63587769631,0), (16482719,262579837328,1), (17478119,63771304328,0), (17860619,150451311203,1), (18683280,122691140881,0),
  (19462619,335957882453,0), (19579259,161020791278,1), (19989000,218074205581,1), (20384280,230010420256,1), (20713259,316555978778,1), (22697759,229456273778,1),
  (23132700,266048170081,1), (23247000,119469834331,1), (23814000,275005021831,1), (25249259,220124162528,1), (25416119,74658767453,1), (26082000,178573205581,1),
  (26337780,66698473381,0), (26666759,55256863778,1), (27967619,65326656203,1), (28106219,60384093578,1), (28605780,329552940256,1), (29484119,307541850578,0),
  (30901619,142674551828,0), (32239019,76317809453,0), (33313500,280288280581,1), (34189200,65407778206,0), (36457200,328262245081,1), (36775019,339172276328,1),
  (37138500,337219096831,1), (37282500,291175743706,1), (38548800,135536866081,1), (39662280,128912548381,1), (40274759,125247698153,1), (40816800,39105049831,0),
  (41311019,242740460078,1), (41575619,135317490578,0), (43236000,127863796831,1), (43862519,233408348828,0), (44509619,212665386203,0), (46071000,186967168081,1),
  (46111619,38885674328,1), (46466280,198903382756,0), (49045619,116233569953,1), (49214700,234941132581,1), (49896000,243897984331,0), (51482700,138509316331,1),
  (52164000,147466168081,0), (52164119,184669052453,1), (52203719,131930279828,0), (52419780,35591435881,1), (52986780,191126623381,0), (53199119,292408029953,0),
  (53581619,19801753703,1), (53882759,195238532528,0), (54141300,101319124831,0), (54999000,206569539331,0), (55183619,205308324953,0), (55842300,208638404206,1),
  (56409300,4887308581,0), (56434259,185906421278,0), (56560500,190077871831,1), (56700000,313888818706,0), (56700119,88237236203,0), (56739719,35498463578,0),
  (57127500,345613059331,1), (57522780,357549274006,1), (58117619,282656220578,0), (58828500,93646055581,0), (59152619,31108914953,0), (59251619,78905124953,0),
  (60271200,34300740706,1), (61096500,356500522456,0), (61137119,303295493078,0), (62271119,99544397453,1), (62387759,283893589403,1), (62653619,186224404328,1),
  (63220500,306112059331,0), (65488500,209680243081,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 197911440959, [
  (2013181,144275351068,0), (2305800,295483848584,0), (2436480,312625307534,0), (2589300,133727253584,1), (2722500,75976791584,1), (3005881,131526403318,0),
  (3006000,273506479709,0), (3229081,329638731193,1), (3241501,258664321918,0), (3289381,167299496443,0), (4363081,113444820568,1), (4375501,42470411293,1),
  (4423381,310391868943,1), (5629381,297183722068,1), (5912881,332956815193,1), (6763381,80989811443,1), (7897381,224082183943,0), (8826300,167944994834,1),
  (9243000,307724220959,0), (10660500,217513812209,0), (13492980,111984915659,1), (15054181,352692502318,1), (15480000,341941962209,0), (15876000,121699199084,1),
  (16188181,136498591693,1), (16270081,178769599318,0), (16282501,107795190043,1), (16330381,16430364568,0), (16566001,143568283168,0), (17293500,31488790334,1),
  (17404081,321861971818,1), (17464381,159522737068,1), (17819881,38995310818,0), (18834001,70466745043,0), (18881881,338388202693,1), (19732381,86421198943,1),
  (20087881,325180055818,0), (20296980,181975750034,0), (20583000,304613517209,1), (21445200,241530420209,1), (22284000,52646513459,0), (25827181,274924908568,1),
  (26250480,18663803159,0), (26403300,199052032334,0), (28633500,28378086584,0), (29371381,224847515818,0), (30741001,135791523793,1), (31353480,340621641284,1),
  (31639381,151745977693,1), (31711381,354731741443,1), (31862581,349858305568,0), (31922881,187519070818,1), (32158501,314656989418,1), (33009001,62689985668,1),
  (33057000,13762716584,1), (33128881,174310923943,1), (33919200,309965902709,1), (34202700,148209307709,0), (35154000,260125515959,1), (36172980,105763508159,0),
  (37743300,195941328584,1), (37873980,213082787534,0), (39577500,245510145959,1), (39690000,187023977834,0), (40285681,302921242318,0), (41391000,294343257209,1),
  (41419681,86727331693,0), (41674500,132586662209,1), (42409980,139981249409,0), (42648001,201116302543,1), (42695881,109751477068,0), (43827480,49770840659,1),
  (43980300,230159069834,0), (44110980,247300528784,1), (45259200,306855198959,1), (45681300,337478349209,0), (46050001,271107136918,0), (46098000,117971292209,0),
  (46210500,59485124084,0), (47303881,166534164568,1), (47587381,202307257693,0), (47628000,328560998459,1), (48646980,174198990659,0), (50217300,264376811084,0),
  (50634000,44869754084,1), (51779700,179316345209,1), (53326681,152052110443,0), (55167480,46660136909,1), (55736881,318168628318,1), (56810581,264313952443,0),
  (56870881,101974717693,1), (57106501,229112636293,1), (57154500,276617183459,1), (57550500,56374420334,0), (57661081,12346948693,0), (57944581,48120041818,0),
  (57957001,336431915668,1), (58300200,51777491459,0), (59494381,267632036443,0), (61478881,158757405193,0), (62836200,337962236459,1), (63391500,310834924709,0),
  (63504000,252348756584,1), (65488500,197911440959,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 959572719449, [
  (29279,637543521787,0), (45360,588341333924,0), (51840,837793111499,0), (97319,623794211212,0), (113400,560842712774,1), (136080,904575477149,1),
  (142560,95330340449,0), (181440,533344091624,1), (188039,252562825687,0), (204120,877076855999,0), (210600,67831719299,1), (226800,162112706099,0),
  (233280,411564483674,0), (249480,505845470474,1), (256079,238813515112,1), (272160,849578234849,0), (301320,384065862524,0), (317520,478346849324,0),
  (340200,822079613699,0), (346799,926279043862,0), (408240,794580992549,0), (414839,912529733287,1), (430920,79616842649,0), (453600,423349607024,0),
  (482760,1016534148974,0), (498960,52118221499,1), (505440,301569999074,1), (505559,541298347762,0), (521640,395850985874,1), (544320,739583750249,1),
  (567000,24619600349,0), (573480,274071377924,1), (573599,527549037187,0), (612360,712085129099,1), (618840,961536906674,0), (635040,1055817893474,0),
  (664319,156317651662,1), (680400,684586507949,0), (686880,934038285524,1), (703080,1028319272324,1), (725760,313355122424,0), (732359,142568341087,1),
  (748440,657087886799,0), (771120,1000820651174,1), (777600,191575514474,1), (793800,285856501274,1), (800280,535308278849,0), (816480,629589265649,0),
  (823079,830033869837,0), (839160,973322030024,1), (891119,816284559262,0), (929880,230859258974,0), (981839,445053173737,0), (997920,203360637824,1),
  (1043280,890826166574,1), (1049760,81581029874,1), (1049879,431303863162,0), (1065960,175862016674,0), (1095120,769046558624,1), (1111320,863327545424,1),
  (1117800,54082408724,0), (1140599,60072477637,0), (1179360,835828924274,0), (1208639,46323167062,0), (1292760,437098917599,1), (1299240,686550695174,1),
  (1299359,733788695812,1), (1315440,780831681974,1), (1360800,409600296449,0), (1367399,720039385237,0), (1406160,38368910924,0), (1412640,287820688499,1),
  (1428840,382101675299,0), (1451520,725834439674,1), (1458119,348807999712,1), (1474200,10870289774,0), (1480680,260322067349,0), (1496880,354603054149,0),
  (1503360,604054831724,0), (1519560,698335818524,1), (1526040,947787596099,1), (1526159,335058689137,1), (1548720,232823446199,1), (1564920,327104432999,0),
  (1571400,576556210574,0), (1587600,670837197374,0), (1594080,920288974949,1), (1616879,1022524217887,0), (1632960,299605811849,0), (1639440,549057589424,0),
  (1655640,643338576224,0), (1662120,892790353799,0), (1684919,1008774907312,0), (1723680,615839955074,1), (1746360,959572719449,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 238917824524, [
  (3411839,221605882187,1), (5208300,56897216524,0), (5321700,780446908774,0), (5443319,235390743662,1), (6099419,711728365037,1), (6293700,515148317524,0),
  (7630319,745323965537,1), (7654500,574873829524,0), (10181819,801316633037,0), (10546319,347376078662,1), (11668979,156441082487,1), (13948200,851104322524,0),
  (15148739,479172152687,1), (15414300,504838556524,0), (15527700,150529399399,0), (16378200,187857844399,1), (18200819,515354081162,0), (20251739,591157487687,1),
  (20517300,728809226524,1), (21602700,109201478149,1), (21874979,380411752487,1), (23182200,486485404399,0), (23959919,25818188162,1), (24470219,37016721662,1),
  (25490819,59413788662,1), (28406819,739324751162,0), (29022300,24234827149,1), (29437139,792731090687,1), (29529479,548389754987,1), (30618000,504882995149,1),
  (33009239,871120825187,0), (33388200,934426744399,0), (33509819,851310086162,1), (34029839,893517892187,0), (36911700,781113488149,0), (38112239,983106160187,0),
  (38491200,80538565024,0), (39132839,1005503227187,0), (43351319,451362461162,1), (43480800,658818392149,1), (43594200,304509235024,1), (44331300,696146837149,0),
  (46032300,770803727149,1), (50869739,185210648312,0), (51370319,165399909287,1), (51985800,1032102842149,1), (52026419,641737530662,1), (52220700,375166648774,0),
  (52400639,218806248812,0), (53581500,434892160774,0), (54650700,789779020024,0), (56238300,140886217774,0), (56993339,319593050312,0), (61211819,843311133662,0),
  (61576319,389370579287,0), (62191800,402185332774,0), (62698979,198435583112,1), (64006200,122533065649,0), (66178739,521166653312,0), (67294800,626156002774,0),
  (68995800,700812892774,0), (69109200,346503735649,1), (69846300,738141337774,0), (69886919,1033686203162,1), (69959700,383832180649,1), (71547300,812798227774,1),
  (74212200,570474405649,0), (74853839,711541722812,1), (75456479,478398920612,1), (75500219,79011222287,1), (79072319,157400956787,1), (79096500,476886661399,0),
  (79956839,823527057812,1), (80092919,179798023787,1), (80603219,190996557287,0), (84039239,913115325812,1), (84175319,269386291787,0), (85059839,935512392812,1),
  (85155300,332194498399,0), (86856300,406851388399,0), (86969700,52542231274,1), (90162839,1047497727812,0), (90493200,977087824399,0), (90765479,814354925612,1),
  (97297319,95409074912,1), (98463719,582945229787,1), (99727200,612468906274,1), (100464300,1004106508399,1), (100577700,649797351274,0), (102165300,904549024,1),
  (105802200,571140985024,0), (107503319,319379744912,1), (108023339,361587550937,1), (114793319,941298301787,1), (114817500,966822502024,0), (115036200,206522066899,1),
  (115773300,598159669024,0), (116008200,1019082325024,1), (116188139,540764086937,0), (117587700,318507401899,0), (118831979,352415418737,1), (120780839,641550888437,0),
  (121291139,652749421937,0), (122577300,896787229024,1), (123427800,934115674024,0), (125023500,336904992649,1), (125883839,753536223437,0), (130102319,199395457412,1),
  (130231800,154884384649,1), (130345200,878434076899,1), (130986839,865521558437,1), (131317200,613135485649,1), (131589479,632378756237,0), (132678000,672860997649,1),
  (134048639,932712759437,0), (136089839,977506893437,0), (138121319,991291754912,1), (138736800,528168834649,1), (138971700,949091490649,1), (139151639,1044698094437,0),
  (139287719,400969060412,0), (140437800,602825724649,1), (140551200,248516567524,0), (141523200,1061076825649,0), (142859819,479358794912,1), (143224319,25418240537,1),
  (144390719,512954395412,0), (145540800,826796394649,0), (146391300,864124839649,1), (146626200,207188646274,0), (147987000,266914158274,0), (148847339,179611381562,0),
  (149449979,1024327428737,0), (150538500,378899493274,1), (151534919,669733864412,0), (152929739,269199649562,0), (154045800,122221995274,1), (155746800,196878885274,1),
  (155981819,305381578037,1), (156637919,781719199412,1), (163514700,178525733149,1), (164365200,215854178149,1), (165847500,1050811503274,1), (166707839,571560054062,0),
  (167218139,582758587562,0), (167310479,338417251862,1), (169769639,638751255062,1), (170926319,17419288037,1), (170950500,196923323899,0), (171810839,683545389062,0),
  (172019700,551810183149,1), (172413479,450402586862,0), (173720700,626467073149,0), (177009300,52231160899,0), (184048319,921300920537,1), (184704419,319779692537,1),
  (185078639,974707260062,1), (185214719,330978226037,1), (186478200,108534898774,0), (187328700,145863343774,0), (187450200,921095156899,0), (188916300,574829390899,0),
  (190273979,842351259362,1), (192318300,724143170899,1), (193753739,87223480187,1), (194019300,798800060899,1), (194132700,444490903774,0), (194774339,109620547187,0),
  (194869800,836128505899,1), (196465500,238917824524,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 2548109777063, [
  (1044241,1586370967651,0), (2461741,1223973980776,1), (6520500,960095512688,0), (7156501,2946868359751,1), (10716300,2018979069188,0), (10943100,2076216018188,1),
  (11623500,2247926865188,1), (16046100,130470822563,0), (18904741,900460790776,1), (21149100,1418302175063,1), (25017001,2260958182876,0), (29031480,2976415169963,1),
  (42336961,3170507221351,0), (46785060,1636403983988,1), (48145860,1979825677988,1), (50274961,1787799404476,0), (51888060,2924235336488,0), (56043241,2399819998276,0),
  (56326860,810867647363,1), (58684500,1190287590188,0), (59006761,1883609079976,1), (60738001,889137829126,0), (65205000,2835849873938,0), (68135461,1101889227601,1),
  (72486241,2076306808276,1), (74730600,2006225183813,1), (76867261,1197698903101,1), (78057961,1798686867601,1), (82423861,1846591705351,0), (85995961,415979050726,1),
  (91521360,3225662529863,1), (94727761,511788726226,0), (96624360,1279917334238,0), (96851160,1337154283238,0), (100366560,2224326992738,0), (101727360,2567748686738,0),
  (101954160,2624985635738,1), (105469560,278581797113,1), (107243341,2373690086776,1), (108207241,704486454526,0), (112588261,3059455097476,0), (117369000,3066041951438,0),
  (121928641,2240863036651,1), (125103841,1687779909901,1), (126067741,18576277651,1), (127485241,2889755838901,0), (127768860,2672623841738,0), (138518100,1936234349438,0),
  (139789141,1554952859776,1), (141297480,2206515991838,0), (149499961,2288622708226,0), (155535660,3212908644488,1), (157437961,905914891351,1), (159051060,866504805863,1),
  (164154060,2154336158363,0), (167360461,1602712531351,1), (167901001,7253316001,0), (184030261,315814389976,1), (185761501,2554919687251,0), (186453360,1314801654863,0),
  (189586861,964707192226,1), (198927241,146115131401,1), (202305600,1866243515063,1), (208890360,510018156113,1), (214406341,1491805573651,1), (215370241,3056178489526,0),
  (219323160,3142917810113,0), (221482501,1183099333501,1), (229091641,1358978523526,1), (232266841,805895396776,0), (234931860,614893311113,1), (246740461,709940555101,1),
  (253108800,1753013898563,0), (253563480,1436616813713,1), (255472261,805750230601,0), (255887100,2454166523813,1), (256662961,1406738195101,0), (263769480,778702970588,1),
  (270369241,636050972026,1), (275064001,2358945351001,0), (278007660,1785095623238,1), (280332360,2371774350488,0), (283110660,3072926975738,0), (293616360,2490647672363,1),
  (296749861,82822679101,1), (298719360,544902476738,1), (300533641,1848914364151,1), (303708841,1295831237401,0), (306090241,2497807166401,0), (306690300,2340936907313,1),
  (311793300,395191711688,0), (316896300,1683023064188,0), (317350980,1366625979338,1), (321569341,609921060526,0), (323950741,1811896989526,1), (326486160,1085187279488,1),
  (326914261,1295686071226,1), (327556980,708712136213,1), (332470861,1944578873476,1), (333913860,2959697359238,0), (336042961,513966218851,1), (340393741,1488383799526,1),
  (341811241,1125986812651,1), (345310560,2602277498363,1), (352300860,1132825485488,0), (357403860,2420656837988,1), (363050100,396435993188,0), (365374800,983114720438,1),
  (370932480,1954548988088,1), (371975641,2338850204776,1), (376114741,116563445776,1), (377532241,2987743007026,1), (382227001,1477060837876,1), (386241480,2584466497463,1),
  (387495360,314043819863,0), (389836141,1652940027901,1), (403912861,2434514714101,0), (410985360,3008579846738,1), (411835741,1978319640151,0), (416088360,1062834651113,0),
  (417948001,105240484126,1), (418446000,1442254593938,0), (421773361,1748604537226,1), (423549000,2730085946438,0), (424966500,3087816877688,1), (426294360,404920807988,0),
  (429696241,1292409463276,0), (430069500,1142071682063,0), (434077261,413801558101,1), (439368300,255210042938,1), (439633861,1062694360351,1), (439822980,3172389506213,1),
  (441076860,901966828613,1), (443205961,2865658253851,0), (451282860,244052985488,1), (453128461,328879345726,1), (453669001,1966996678501,1), (461066461,2179748076976,1),
  (469669860,1650757659863,0), (470988961,2876545716976,0), (479875860,992843816738,1), (482233500,1372263759563,0), (483651000,1729994690813,1), (484695241,2105858493901,0),
  (488301480,2472481162463,0), (488754000,3017826043313,1), (489390001,595176324751,1), (492949800,843133051688,1), (493404480,526735966838,1), (501138241,1782345303901,0),
  (509967360,2119807346738,0), (514859641,85145337901,0), (518034841,2765638759276,1), (518998741,1096435127026,0), (520416241,734038140151,0), (523915560,2406303162113,0),
  (525609000,2618100611438,0), (528936361,866720024101,0), (530712000,672355415813,1), (532508461,2669683917601,1), (535815000,1960186768313,1), (537232500,2317917699563,1),
  (542430961,132905009476,0), (542971501,1771022342251,1), (546531300,1431056060438,0), (546985980,1114658975588,1), (547438500,1660003856438,1), (551861100,2776124361938,1),
  (553755841,1393818405526,0), (554719741,2958191321401,1), (556137241,2595794334526,1), (560291461,2680571380726,1), (564657361,2728476218476,1), (573754860,2049816512363,1),
  (576961261,1393673239351,0), (589396500,2548109777063,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 204103107062, [
  (423360,955918727387,0), (2778300,1702218033062,0), (5583060,1428434627012,1), (7697041,1087183324474,1), (17860500,596051779562,0), (20904361,1865315498524,0),
  (23443560,1820383299512,0), (32130961,48353438149,1), (32924761,1520338452649,1), (35917441,3066346366099,1), (36541260,1029953476637,1), (40919461,177447643774,1),
  (46419361,675471314149,1), (47824560,712972764512,0), (49201441,445134070474,1), (51072541,681236485099,1), (54304441,207165233599,0), (66002580,2477177289287,0),
  (67091101,2668922854999,0), (69060600,2797496823437,0), (71865360,2523713417387,0), (74220300,36436174937,1), (79292941,2660399526724,1), (84294961,3005077352524,0),
  (84922441,2012928760474,0), (89397961,2767108515649,1), (94885560,154601441387,0), (97709101,1241109833749,1), (101406060,1888818782012,0), (101723580,27498086162,0),
  (106124461,1448170125649,1), (106918261,2920155140149,1), (107163000,2555795142062,0), (107983260,2597748166637,1), (109941300,820333519937,1), (115569601,2025007178749,1),
  (117085500,977112988937,0), (119266560,2280767454512,0), (119963041,2319022009474,0), (122642100,739766292812,0), (125023500,2947743814562,1), (125843760,2989696839137,1),
  (128067361,101546472274,0), (134946000,1369061661437,1), (148467060,1330447458887,0), (154987560,3064664799512,0), (163338541,1913075170099,0), (166570441,1439003918599,1),
  (168441541,1675106333224,1), (172848060,223036923887,1), (173165580,1595292776162,0), (183693841,856058035849,1), (184460101,429216154999,1), (188796841,618089198974,1),
  (191558941,658661663599,0), (194084100,2307560982812,1), (201663961,765370652524,0), (206388000,2936856351437,0), (207163861,1263394322899,1), (208569060,1006934268887,0),
  (209945941,1033057079224,0), (214326000,1673910628937,0), (214749360,2425726249262,0), (215146260,1715863653512,1), (217104300,3172025554937,1), (219184261,918417277024,0),
  (219909060,2898242148887,0), (224287261,680448440149,1), (226747080,2771138793662,1), (229831441,490683661099,0), (232186500,2065859301437,0), (237769560,56614273262,0),
  (245039461,359423813149,1), (245666941,2600851769224,1), (250470360,3209623594262,0), (252825300,722346351812,1), (256662961,2512030808149,1), (257687341,2255874723349,1),
  (260449441,2296447187974,0), (261765961,2274061971274,1), (262150560,2182780286387,1), (262468080,321459590537,0), (276314101,2612930187499,1), (280328580,713408263037,1),
  (283939441,2432873766724,0), (288811861,689469481024,1), (298189080,1105356935537,1), (301247100,1425676469687,0), (303628500,400077443312,1), (305141461,1868115131899,1),
  (308927941,1652531511724,1), (313551000,2054971838312,0), (322309260,833979140387,0), (324083041,2500998178849,1), (324267300,2290141041812,1), (331411500,2446920510812,0),
  (333592560,516998428262,0), (333910080,1889254280537,0), (336968100,2209573814687,0), (339335341,1681949881474,1), (345204601,1017139163749,0), (351453060,908947100762,1),
  (352303441,1246584672349,1), (352829941,837082742974,0), (354413761,2696184470149,1), (357305461,1591262498149,1), (358030260,1617876485387,0), (359988300,3074038386812,1),
  (362408461,1353293661274,0), (362793060,2800254980762,0), (362805361,2089286168524,1), (374031961,272324108149,0), (375493860,2719687753637,1), (379928761,1506340285774,1),
  (383477101,849161161249,0), (390575941,1078606669849,1), (393354360,3111636426137,1), (402853500,781138652687,0), (405783961,947346821899,1), (413328841,3081766568974,1),
  (416374560,742524450137,0), (417407461,3099953816899,0), (420714000,1173087325187,1), (428652000,3143718150812,0), (431430300,1408256528687,1), (439054441,434690993599,0),
  (440755560,2868690463262,0), (441073080,1007369767412,1), (444131100,1327689301562,0), (449556361,1277392489774,0), (452095560,1526421795137,1), (456704341,2675819729599,1),
  (458616060,27062587637,1), (461576761,932415443899,0), (461991600,1719637974062,1), (462573601,2011009011874,0), (464569441,2478423357349,0), (469956060,1918370467637,0),
  (474674461,2585132346274,1), (476476560,419011260137,0), (479852100,2111586646562,1), (484827541,3088921187599,0), (487816560,2310319140137,1), (488059441,2614849936099,1),
  (494654580,2183215784912,1), (500517360,2229751913012,1), (500914260,1519889317262,1), (505949101,1605062172499,0), (507944941,2072476517974,1), (510016500,3132830687687,1),
  (513574441,1425005751724,0), (517954500,1869884965187,1), (518446861,2915178014149,1), (518774760,1911837989762,0), (523549861,2677209177274,0), (529673461,1098215953774,1),
  (530375580,2967113129912,0), (531434941,2208903096724,0), (535570261,2332232131399,0), (544221601,1437084169999,0), (545737500,683151484562,0), (547918560,1986805950137,0),
  (548236080,125485254287,0), (549324601,1199115333124,0), (556453800,918320688062,1), (556949941,1019058912349,1), (566475541,2514996345724,0), (574073341,436113029599,0),
  (574839601,9271148749,0), (576835441,476685494224,1), (577119060,1036485954512,1), (578151961,454300277524,1), (578945761,1926285292024,1), (581938441,238716657349,0),
  (587015100,1229702133437,1), (589396500,204103107062,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 3623191267939, [
  (591181,6918562818653,1), (1247400,1932834850189,1), (2536081,10988923613153,0), (2950920,8654450425864,0), (3008581,9708350569403,1), (5769900,475099821439,0),
  (6221581,1000453871903,1), (7072081,12707587435028,0), (8245681,185444551778,1), (9946681,9587546636153,1), (10206000,3805167437314,1), (10663081,2975232302528,0),
  (13799520,12636358606114,0), (13961160,7123835064589,0), (15481620,5686216907614,1), (15577081,3669437689403,0), (18222120,6643276761364,1), (19107900,5754334407064,0),
  (19960920,13628465722114,0), (20166300,13661535959314,1), (20228400,8906662335814,1), (22185781,4441376106653,1), (23316660,8458326973339,0), (24082081,8643452985653,0),
  (25255681,10133475144278,1), (26106181,7828443665528,1), (27216000,8779182733564,1), (28523581,10618231416278,1), (30785281,9159276794153,1), (31014900,3631279097689,1),
  (33760681,1095325398653,1), (37176300,4623386213689,1), (37594620,3745137767614,0), (38439781,2426158527278,1), (38912281,1145585483528,0), (39290281,121127048528,1),
  (42073920,11687386582114,1), (43966681,1459277737403,1), (45473400,12062841612064,0), (46118520,10877255635489,1), (46384081,4249065488153,0), (46531800,5957878122439,1),
  (47176920,4772292145864,0), (49329000,6838103593564,0), (50532660,13614318438964,0), (51621181,8738324512403,0), (55635660,6699224002714,1), (56532420,6106784054614,1),
  (56772781,8788584597278,1), (57150781,7764126162278,1), (60201900,10787082752689,0), (63128520,1839105889864,1), (64810620,8901129233239,1), (67551120,9858189086989,1),
  (69481681,2369158584278,0), (71442000,4897024453564,1), (74160781,3699991712903,0), (74392920,9928283611489,1), (74633281,2419418669153,0), (78837181,5038142401778,0),
  (82665781,8674007009153,0), (84015781,5015226884153,0), (84596400,1083612726439,0), (85241520,13910191791739,1), (86567400,3083424915814,0), (87342181,10012157698028,1),
  (91402920,890133865864,0), (91643281,12367449261653,0), (92493781,10062417782903,0), (92520781,9989242180403,0), (94390081,252329620028,1), (94802400,1265588895814,1),
  (99297781,5634330994778,0), (99324900,13820018908939,0), (99700020,8329589264239,1), (100148281,3329299516028,0), (101025781,951092434778,0), (102456900,4905112283314,0),
  (108680400,1142345775814,1), (109031281,7278856377278,0), (109036620,5018970953239,0), (109217160,4151557631464,1), (109530781,5925107731028,0), (111777120,5976030806989,1),
  (112457520,5054018215489,0), (113515920,12961219767739,1), (116307781,1570196545403,1), (116871660,7791081018964,1), (117560520,12151088821114,1), (118035781,10899123027278,0),
  (118676581,4491700380653,1), (118886281,8594091548528,1), (119736781,6289060069778,1), (120755581,12869344030028,1), (120771000,8111936779189,1), (121437900,11878939768939,1),
  (121974660,875986582714,0), (125663281,4239180362903,0), (127077660,7973057188339,0), (127391281,13568106844778,0), (128241781,11263075366028,0), (129260581,3831194284403,1),
  (130793400,13213431677689,0), (131149620,3077891813239,1), (131330160,2210478491464,1), (131900281,1347781227278,1), (135018781,6908164180403,1), (135896281,4529957099153,0),
  (136252620,10174962418864,1), (138616081,6500178101903,1), (138993120,11132022272614,1), (140405281,6321796523528,0), (143550781,11809003874153,1), (144131400,4480501221439,0),
  (145042081,3096549748778,1), (145420081,2072091313778,1), (146743081,12498651833153,0), (147121081,11474193398153,1), (148348620,12466514181364,1), (149190660,6031978048339,1),
  (149760781,8990780341028,1), (152028781,2844029731028,1), (152906400,11272352537689,0), (153547081,8070565045028,0), (154397581,5765533566278,1), (155248081,3460502087528,0),
  (156038400,2357445912064,0), (158009400,4357258101439,0), (158265781,13964795637278,1), (158365620,8233883278864,0), (159116281,11659764158528,0), (161106120,9190943132614,1),
  (161141400,9454516517689,0), (162052081,13044580341278,1), (162199800,3349553028064,1), (164131081,7410058948778,1), (164603581,6129485905028,1), (164997000,4229778499189,0),
  (165358620,3428364435739,1), (166770781,4926645891653,1), (167302800,10446623633689,1), (167816581,11433754249403,0), (169889281,10487028844778,1), (170461620,10525435041364,0),
  (170557081,4006430595653,1), (170766781,8108821763528,1), (171142020,9603422449864,0), (171407581,1701399116903,1), (173108581,11103501201278,0), (174352500,5564270407939,1),
  (175019400,9331273397689,0), (175556160,12340485253339,0), (176126281,7595629709153,0), (176321581,2395604503778,1), (177172081,90573025028,0), (180122400,2416178961439,1),
  (180478620,6292804138864,0), (180659160,5425390817089,1), (180763081,4370382934403,0), (181141081,3345924499403,1), (183254400,7513437377689,1), (184312800,1408473888064,1),
  (184826581,7369619800028,0), (185225400,9513249567064,0), (185677081,5064588321278,1), (187701181,4249579001153,1), (188152020,565272704239,0), (188357400,598342941439,0),
  (188627281,1739655835403,0), (189210420,8472474256489,0), (189268081,9344398230653,0), (189415800,8505544493689,0), (189834120,7627296047614,0), (192574620,8584355901364,0),
  (196465500,3623191267939,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 3446261746324, [
  (953820,11806561494124,1), (1526220,8361916290124,0), (3559860,9342700444474,1), (4658220,11457436843249,1), (7574339,13589505943712,0), (10031339,2583317625587,0),
  (10242839,11670251106212,0), (10881720,9696408198874,1), (10904339,13557411381212,1), (11214360,12982223831974,1), (13172339,12020723728712,0), (13203839,12777834458087,1),
  (13644839,9365219627462,1), (14495339,1782879236837,0), (14621339,4811322154337,1), (16317360,6067129395724,1), (17963820,2768411748499,0), (18162900,11528699609824,0),
  (18306839,9320287239962,1), (20080620,4570649811124,0), (21420360,13164200001349,1), (23639220,6420837150124,0), (25340339,6222841013087,1), (25672860,7401621304474,0),
  (27319320,4102903657249,0), (28953839,13004743014962,1), (29615339,879738248087,0), (29804339,5422402624337,0), (30286620,4752625980499,1), (30443339,2765293794962,1),
  (30465839,7309562899337,1), (31914839,100161324962,1), (32481839,13728154453712,1), (32733839,5772875246837,0), (32994720,7755329058874,0), (34813800,12318610982074,0),
  (35411339,66462034337,1), (36261839,6496286685587,1), (37554300,13275670835824,1), (38435339,2688266844962,0), (40743839,12133696588712,0), (43533360,11223120861349,1),
  (46332720,11032825781374,1), (46341839,10564914373712,1), (47296620,9726641276749,0), (49176839,8644054808087,0), (50481900,9769596639199,0), (50594339,677542504337,0),
  (51917339,4451863054337,0), (55107720,5814249918874,0), (56926800,10377531842074,1), (58239720,8909770471999,0), (60210720,12911320524499,1), (61155839,12315672758087,0),
  (62029800,3462437405824,1), (62762339,8891824830587,0), (63342720,1994676035749,0), (64770300,4419497259574,0), (67226339,8091386441837,0), (67491900,731446893574,0),
  (68076839,509046051212,1), (69409620,7785562136749,0), (69431339,5040477330587,0), (69898860,3519463024474,1), (74125800,5753989168324,0), (75001860,10616533630099,0),
  (75694500,12969681276949,0), (77220720,3873170778874,0), (79016339,7220340015587,1), (81684839,5301085178087,1), (82323720,10970241384499,1), (82323839,2643976348712,1),
  (83196839,13618070104337,0), (84142800,1521358265824,0), (84645839,6408668529962,1), (85455720,53596895749,0), (85496339,12838493181212,1), (85900500,13151657446324,1),
  (85937339,9425878350587,1), (86063339,12454321268087,1), (86883300,2478418119574,1), (87426720,4055146948249,1), (88992839,12804793890587,1), (89604900,12802532795449,1),
  (90315839,2566949398712,1), (90558720,7150667501374,0), (91135800,10728004464574,0), (91522620,5844482996749,0), (94325339,10859863403087,0), (96238800,3812910028324,1),
  (99914220,8485159410124,0), (101885339,10408292908712,1), (102910500,4113507700699,1), (104063400,7221930267949,1), (104175839,13415874360587,0), (104207339,160820048087,0),
  (104436720,9029162244499,1), (104648339,10760370259337,1), (104769360,12314977877599,0), (106255800,13592444167699,1), (108554339,6556945408712,0), (108783839,8069562139337,1),
  (113886839,4612014921212,1), (114124860,13649469786349,0), (115493339,1188166993712,0), (115611300,914771034574,0), (116820900,3946359219199,1), (117774720,12306658966999,1),
  (118351800,1871830888324,1), (118634339,10625573096837,1), (118895220,3448559716999,0), (120618839,2274888879962,1), (121923900,11043429824824,1), (122162339,11348984535587,0),
  (124335839,7540964694962,1), (125023500,2172428560699,1), (127494839,9404054048087,0), (129681720,10183603657624,1), (130126500,9269499166324,0), (131747339,13528847220587,1),
  (132597839,5946506829962,0), (135054839,8952483553712,1), (137724300,12985856936449,1), (137817839,9304560904337,1), (139482000,10603991075074,0), (139518839,8152045164962,0),
  (140464800,13942916790199,1), (140851620,9059395322374,0), (141340860,4793296210099,1), (142987320,1494578562874,1), (143897339,1293116213087,1), (144140220,4603001130124,0),
  (146205839,10738545956837,0), (146443860,11890366815724,1), (148090320,8591649168499,1), (153765839,10286975462462,1), (153977339,5361743901212,0), (154638839,7248904176212,0),
  (156938339,6469327253087,0), (157342500,413325590074,1), (157379339,3056712422462,1), (157505339,6085155339962,1), (158868720,5328980133874,1), (159837300,11044777796449,1),
  (162608339,2627608121837,0), (163458839,9057432773087,1), (165100320,13565664464749,1), (165767339,4490697474962,1), (168224339,7496674198712,0), (169074839,13926498849962,0),
  (170203320,6650570028499,1), (170514839,10504255650587,0), (171365339,2921915259962,0), (173349839,8583396084962,1), (174200339,1001055694337,0), (174352500,5387340886324,0),
  (175505400,8495763453574,1), (177066839,13849471899962,1), (181319339,3962100030587,0), (183263220,7635937286374,1), (185077620,5177237042374,0), (185234220,11637487338874,1),
  (187053300,2188604220199,0), (187785839,1248825716837,0), (189793800,3145664073949,0), (190076339,4256407168712,0), (190958339,11443342549337,1), (191399339,8030727718712,1),
  (192038339,5373618889337,0), (192515400,13469778749824,0), (193100339,6878211979337,0), (193469220,7817913455749,1), (194433120,6511728951124,1), (194454839,11409643258712,1),
  (196465500,3446261746324,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 678864381311, [
  (10716300,6028963760936,1), (26603521,14209374469522,0), (28134421,4928589831397,0), (29087100,788050082936,1), (62641532,3729924656306,0), (78075900,3626878325186,1),
  (93384900,7666749285311,1), (96446700,23607861722561,1), (119410200,17056719625061,1), (145435500,1224792889436,0), (152137321,9841946404522,1), (155199121,16502274203647,1),
  (188753553,2957691427387,0), (188878921,14100188767897,1), (192893400,21314961988436,0), (215856900,14763819890936,1), (221027821,20978887970272,1), (242460421,17157388413397,0),
  (257191200,2971764115436,0), (276140221,14755302977647,0), (309694653,21191703598762,1), (309820021,12353217541897,1), (312303600,12470920156811,0), (312881821,19013545341022,1),
  (345030721,670347468022,0), (349623421,23271787704397,0), (353637900,678864381311,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 20180424339191, [
  (2817061,5940400441207,1), (3061800,10899639701066,1), (15547140,15371400769841,1), (19214701,13585825903882,0), (24834600,23371073175566,0), (25474381,4783032003982,0),
  (26460961,8330354132332,0), (27896400,14090288537441,1), (28780920,13651119382016,0), (30856140,19411271729966,0), (52894501,11183740468132,0), (53921700,23480258877191,0),
  (80831520,7209162986141,0), (91167001,6161198193382,1), (93140161,13255842450082,1), (93384900,1946412167816,0), (94671061,3975057811957,0), (108932040,22359285673841,1),
  (111993840,13078501035716,1), (114266581,21379258650982,1), (125227620,11358219647891,1), (125289061,20134541652457,0), (126819961,10853757014332,1), (128350861,1572972376207,1),
  (137781000,6095468829566,0), (147306600,5246246705816,1), (147946381,18977173215232,0), (151994761,3962926067332,1), (153525661,19904038504582,1), (162030661,24392784015832,1),
  (163806300,15485439169316,0), (174216420,14197047890141,1), (179353440,10676415599966,1), (185674561,1560840631582,1), (186218881,13954630940482,0), (187205461,17501953068832,1),
  (188640900,18676088005691,1), (192893400,15594624870941,0), (210577201,13695011605507,1), (212108101,4414226967382,1), (213639001,20355339404632,0), (214666200,2844161270066,1),
  (217728000,18785273707316,0), (218367781,20833330142857,1), (221674320,9065319913766,1), (223749540,14825472261716,1), (248849701,8672469330757,0), (249774840,24215442601466,1),
  (260253000,13192539435191,0), (270663120,11904148156016,1), (275800140,8383515865841,0), (284060401,22211496332257,0), (285087600,16383188271566,0), (285972120,15944019116141,1),
  (286278300,22582509774941,0), (289095361,10744571312707,1), (307159981,12207659714482,0), (308690881,2926875076357,0), (310221781,18867987513607,0), (311112900,551261535941,0),
  (311208361,22415309641957,0), (312739261,13134525003832,1), (316209301,3868298459257,1), (320196240,12532572527591,1), (321244261,17623270515082,0), (327612600,10790453999441,1),
  (338022720,9502062720266,1), (341084520,221278082141,0), (344888161,20013224206207,0), (346963381,23126229876982,0), (347949961,1451654929957,0), (353637900,20180424339191,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 17601538945106, [
  (1603681,14490692296312,0), (4704361,11226906370912,0), (6235261,1946121732787,0), (9297061,8606449531912,1), (23245380,13959242587406,1), (23988841,7136428704637,0),
  (25519741,23077541141887,0), (26307180,4678457949281,1), (38345281,18748934659687,1), (39259080,49330821656,0), (39876181,9468150021562,0), (41334300,5809483169606,0),
  (44396100,21750595606856,0), (57668641,4734343268887,0), (59199541,20675455706137,0), (62222580,18720085799531,0), (62975761,24686210479162,1), (67641480,18108299249156,1),
  (75125761,13083063298537,0), (83655180,4198387483406,0), (84981960,16150582287956,0), (88043760,6869797649831,1), (93666780,2276372513531,0), (95124661,6343012606162,1),
  (96558361,9261563741662,1), (98186461,13003340405287,0), (108975780,6316243473656,1), (109680480,13588357823156,1), (114069060,16259767989581,1), (128707261,16140262944037,0),
  (134928061,17261582768662,0), (138062880,6425429175281,0), (155403360,4467712214081,0), (158669280,16427186065406,1), (160817281,7721178795562,1), (161026380,25096184153156,1),
  (162348181,23662291232812,1), (163806300,12906553775231,0), (163917961,4457392870162,0), (165448861,20398505307412,1), (167076961,24140281971037,1), (168607861,14859497332912,0),
  (170138761,5578712694787,0), (177040080,11186272387406,0), (180101880,1905487749281,1), (181428660,13857682553831,1), (187051680,9264257417531,1), (197558881,11979421158937,1),
  (199128661,17996419871662,1), (199799460,8616768875831,0), (202190461,24656747670787,1), (202287661,12457411897162,0), (216138780,9373443119156,1), (216882241,23186726843512,0),
  (218413141,13905942205387,0), (223720261,8635912340287,1), (229090680,4744315991531,1), (229707781,18858120361312,1), (234227700,1223683701356,1), (234509580,4132529441156,0),
  (244399680,8784186951656,1), (248788260,11455597118081,0), (255115980,14134286331281,0), (255869161,15514611542662,0), (257473080,22803284419031,0), (260253000,10613654041106,1),
  (270424980,18174157291406,1), (290365441,6481314494887,1), (290982661,16031077242412,1), (292610761,19772853906037,0), (304649100,14762710702856,1), (323131561,22909776444787,1),
  (324662461,13628991806662,0), (324832680,20401198983281,1), (330883261,14750311631287,0), (343946941,9538514140387,0), (345234960,9162697383956,1), (350857980,4569272247656,0),
  (351562680,11841386597156,0), (353637900,17601538945106,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 25592812635079, [
  (1992481,32324368005308,1), (2041200,40296487120579,1), (2940300,6738348381454,1), (10594800,19840632576454,0), (12391261,28938802471958,0), (15309000,9760885899454,0),
  (15697800,14563323664579,1), (17350200,24464560384954,1), (23182200,12428136610579,0), (23352300,27665607859579,0), (24955981,26865082924058,1), (25903800,4008705840829,0),
  (32659200,8632633649329,0), (35354761,23479517390708,1), (38661300,11833681123954,0), (45927000,20133527553829,0), (48962761,23358199944458,0), (53581500,33235811748829,1),
  (61454700,35903062459954,0), (64271761,33730841598833,0), (69109200,6968851529329,1), (70931700,32107559498704,0), (76545000,30506169208204,1), (79315200,38450728831204,0),
  (84418200,33173419919329,0), (84539581,6516680975183,0), (86240700,16275632763079,0), (86969700,9516517900579,0), (94889761,12439629781958,1), (99508500,27776526667579,1),
  (99848581,16889322629558,1), (102278700,35721086290579,0), (104585461,26015052017333,0), (115036200,1509566448079,0), (118023361,37455287198708,0), (119894461,36387693671708,0),
  (127548961,20555766936083,0), (133332361,5791433727458,0), (138121081,21802679202683,1), (140986861,31996002117458,0), (145216681,7927429564433,1), (145654200,11882208102454,1),
  (145824300,27119679351454,0), (153430081,32175320857058,0), (156730021,26470974534383,0), (158654581,19367664745808,1), (160525681,18300071218808,0), (160744500,6485314850704,0),
  (160963200,38086776492454,0), (161133300,11287752615829,0), (168180181,2468144483183,1), (168739081,511467385808,0), (176272200,22254849756829,0), (176393581,26716035775808,1),
  (176442300,37492321005829,0), (184048081,10884109040183,1), (189272581,40112948054558,1), (191751300,21660394270204,0), (194568361,5245505219333,0), (199357081,21256750694558,1),
  (204581581,8449094583308,1), (212236081,34653662973308,0), (217266300,37310344836454,0), (217966021,25925046026258,0), (224920800,8376133905829,0), (230023800,3098824993954,0),
  (240229800,34580702295829,1), (240929521,20465760945008,0), (245284081,10338180532058,1), (245332800,29303393383954,1), (250508581,39567019546433,1), (254590981,14308727237183,1),
  (255538800,18748775560204,1), (263893021,15006475863758,0), (264989761,10923161703833,0), (269899981,24681368891558,0), (270847800,2916848824579,1), (271547521,41211044253758,1),
  (275780700,24438563789329,1), (278502300,16019133019579,1), (280298761,21295803358208,0), (283605300,10741824107704,0), (285208981,35054010545933,1), (291259800,23844108302704,0),
  (292912200,33745345023079,0), (293811300,187206283954,1), (301465800,13289490478954,1), (302165521,19919832436883,0), (306398700,34811205443704,1), (306568800,8012181567079,1),
  (308221200,17913418287454,0), (309120300,26391774673954,1), (315875700,31015702482454,1), (317474521,30292474091258,0), (318571261,26209159931333,0), (321489000,29414312191954,0),
  (323530200,2081491551829,1), (324259200,37358871814954,0), (329362200,32081562903079,0), (329532300,5282539026454,1), (332083800,23662132133329,0), (332179261,26087842485083,0),
  (333880261,36581801585708,1), (347392800,7830205397704,1), (347488261,36460484139458,0), (349189261,4917948114458,1), (359980200,417709431829,0), (362531700,18797302538704,1),
  (362797261,4796630668208,1), (364498261,15290589768833,0), (367416000,23955027110704,1), (372492961,18372052903583,0), (375070500,37057311305704,1), (377840700,2965375803079,0),
  (382943700,39724562016829,0), (385760761,41373840712583,0), (387801961,28744694557958,1), (390379500,21225384570079,0), (401069761,9709987241333,0), (405907200,36994919476204,1),
  (408458700,13338017457454,1), (410765461,23285409476708,0), (413343000,18495742029454,0), (416378761,20082628895708,1), (416548861,8521076268083,1), (418419961,7453482741083,1),
  (426562081,11724665632058,1), (428433181,10657072105058,1), (428870700,34265276935579,0), (436525200,5331066004954,0), (436646581,34904963397683,0), (439512361,3061791186833,1),
  (444179700,18433350199954,1), (444301081,19073036662058,1), (449037961,28198766049833,1), (451955581,3241109926433,1), (454821361,13434432841208,0), (459051181,31402355413808,1),
  (462475861,39639001231208,1), (467264581,13613751580808,1), (474360181,41774997068183,1), (474967800,2006967977704,0), (480143581,27010663859558,0), (482452200,41908276049329,0),
  (493528021,2450120176883,1), (497931300,41313820562704,0), (502619461,1448269151708,1), (503107081,21551378778308,0), (507189481,38329581594683,0), (512632681,4651858515683,0),
  (513070200,10244422578079,1), (514892700,35383130547454,1), (516057361,12888504333083,1), (516491521,39027330221258,1), (528549300,9649967091454,1), (531800521,7363476750008,0),
  (533725081,260166961433,1), (537807481,17038369777808,0), (539455021,33568045140008,0), (546409800,12197633462704,1), (551512800,6920324550829,0), (556688581,36837377005808,1),
  (560819700,29923845466204,1), (571169761,8193519163208,0), (576079981,21951726350933,0), (576128700,14091918730579,0), (577027800,22570275117079,1), (583783200,27194202925579,1),
  (585382021,22649474977508,1), (587306581,15546165188933,1), (589396500,25592812635079,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 845843169691, [
  (2268000,3516382339066,1), (4724039,40635313865483,0), (10206000,40348670090941,0), (14843520,27538039554391,0), (18083520,47059038744391,1), (31853639,4603558317233,1),
  (35550360,12890793234916,0), (39564839,32964155476358,0), (39953639,47328407744108,1), (45056639,29718713815358,1), (49381920,50929998490891,1), (54873839,35105875008233,0),
  (55392120,27772986564766,1), (58401000,898725133441,1), (60770520,40388356745641,1), (61991039,7927819286108,1), (70976520,24920382348766,1), (84422520,28973407141891,1),
  (91475039,16124523667358,1), (93089639,13170436444733,0), (98192639,50531543834108,1), (105514920,48312341285266,1), (111395639,20675898014108,0), (112266000,50581330076566,1),
  (113501639,52673263365983,1), (120143520,2320897411891,0), (121212839,26063059206983,0), (127109520,22302725143141,0), (132507360,3372039759916,0), (147683639,5393010490358,1),
  (148742039,38387830406108,0), (157452120,38005646550391,0), (167658120,22537672153516,0), (178434360,16222356951166,1), (182448839,34629937334483,0), (184943639,26020753635983,0),
  (196445639,2035005792233,1), (201548639,39396113181608,1), (221697000,28265141374066,0), (227306520,32304970858141,1), (227555039,41269897430483,1), (232243200,10449207786691,0),
  (234567360,13604699745541,1), (239462039,180611596733,0), (240861600,42585577157566,0), (248398920,51643905001516,1), (258604920,36175930604641,1), (259382639,4731985943483,0),
  (275562000,22976944999066,1), (276317039,37911892732358,1), (277830000,25647484168441,1), (280199520,10166314462516,1), (281420039,20302198803608,0), (283439520,29687313652516,0),
  (290405520,49669141383766,1), (295670639,44419899737858,0), (296729039,22443918335483,1), (305801039,46108597113608,0), (309203039,34368801161108,0), (314737920,33558273399016,1),
  (331695000,20359287793441,1), (332930639,10076841565358,0), (335538839,1076331335108,1), (339572520,27069656446891,0), (341730360,43588773191791,0), (344432639,41061895039733,0),
  (346133639,35191997063483,1), (348024600,17598849285691,1), (349535639,23452201110983,1), (376881120,7783604267266,0), (405911520,8984024844391,1), (414363600,54484019001316,0),
  (415874639,14409385309733,1), (430920000,13511073487816,1), (433289520,53000705100016,0), (441881039,16283169558608,1), (448760639,10866293738483,1), (449819039,43861113654233,1),
  (453788039,30164685042983,1), (453996360,38353458780541,1), (478033920,5953888321516,0), (480917639,49103730812858,0), (484785000,8222877112816,0), (487393200,8545457091691,0),
  (488628839,22493526653858,1), (490643039,12925164860483,1), (495746039,50286272249858,0), (497599200,48048284012941,1), (499628520,34915073497516,0), (513074520,38968098290641,1),
  (520127039,21121869241733,0), (540918000,5605219907191,1), (543186000,8275759076566,0), (547256639,40060915011608,1), (548795520,12315588560641,1), (558758639,16075167167858,1),
  (559001520,51818415481891,0), (560459639,10205269191608,1), (577394039,43385175980483,0), (589868039,339257487983,1), (594556200,38529530537941,0), (596310120,32532363302266,1),
  (597051000,2987562701566,0), (607086360,26217048099916,0), (611894520,29679759086266,0), (613595639,31018099210358,0), (645509639,46535178287858,1), (657983639,3489259795358,0),
  (668114039,5177957171108,0), (669513600,52580268306316,0), (679719600,37112293909441,0), (695243639,24117002940983,1), (697851839,15116492710733,0), (704969039,42909238306733,0),
  (706822200,33294216126691,0), (708446639,49232158439108,1), (708851520,20161005611266,1), (718263839,54619319631983,1), (737855039,39366146735483,1), (742958039,21756452806733,1),
  (743389920,43552964547766,0), (752409000,48492492508441,0), (754865039,35637968291108,0), (764984520,17543348405641,1), (798538952,9151919858236,0), (810911520,30393665596891,0),
  (812132039,2930473711733,0), (821204039,26595152489858,1), (834563520,18978715993141,0), (848333639,45534198259733,1), (858059039,9355632307358,0), (878471039,48858459228608,1),
  (882648360,48348149929291,1), (915705000,20888107430941,1), (916045200,18540148240441,1), (926251200,3072173843566,1), (928575360,6227665802416,0), (932589839,29632591760108,1),
  (937692839,12022897831358,0), (944810039,39815643427358,0), (945075600,19740568817566,1), (946586639,52008461535983,1), (951689639,34398767607233,1), (952181039,14379418863608,1),
  (957284039,51740526252983,1), (959060639,8962543043483,0), (960119039,41957362959233,0), (969570000,15599911055941,0), (971838000,18270450225316,0), (982384200,454516637941,0),
  (984413520,42292107440641,1), (996320639,29590286189108,1), (1009523639,54705441687233,0), (1012925639,42965645734733,0), (1026458039,32914547157983,1), (1035738360,36211739248666,1),
  (1043786520,4224648106891,0), (1044035039,27229736054858,0), (1045811639,39422554163483,1), (1057556639,38157164316608,0), (1070889120,406570324141,0), (1081095120,39909397245391,1),
  (1085679839,51049787078858,0), (1094573639,36064549465358,1), (1098165600,7604158136941,0), (1102077360,18126107646166,0), (1108371600,47106985058191,0), (1112150639,30379738362233,0),
  (1145680200,27820932878566,1), (1146915839,4645863888233,0), (1158210360,15508450440541,0), (1159136039,14828915555483,1), (1164504600,44489327852566,0), (1166015639,9412039735358,1),
  (1172041920,53547655696516,1), (1178793000,845843169691,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 34266299456702, [
  (845521,65658008995204,1), (1458000,69474355464827,0), (2646961,13618832656054,1), (3402000,10548738714827,1), (3644881,29348043953854,1), (4247521,18222887511454,1),
  (4860000,45756794722952,1), (6366481,7280400480979,0), (6804000,66233446543577,0), (7649521,50190034598329,0), (8067481,62965108309729,1), (8262000,22039233981077,1),
  (10206000,42515885801702,0), (10448881,13880069556979,1), (11469481,15529986825979,0), (11907000,70358239716077,1), (13170481,71214694654729,0), (13365000,26164027153577,0),
  (15309000,46640678974202,0), (16767000,2446466411702,1), (18468000,30288820326077,0), (20169000,58131174240452,1), (20412000,50765472146702,1), (23814000,27047911404827,1),
  (24079561,48267095305054,1), (25515000,54890265319202,0), (26972881,44374076225104,0), (26973000,10696052756702,0), (28673881,20656515483229,1), (28917000,31172704577327,0),
  (29182561,56516681650054,0), (30618000,59015058491702,0), (32319000,7455143835452,1), (33264961,63116350726054,1), (33605161,10731477435304,1), (33777000,42663199843577,0),
  (34020000,35297497749827,0), (34262881,78845562023854,0), (34965961,39398789984179,0), (35721000,63139851664202,0), (36566521,44002844839579,1), (37178881,60873248915104,0),
  (38367961,71365937071054,0), (40409161,74665771609054,0), (40824000,67264644836702,0), (41747281,38010109616104,1), (41769961,23930815587304,1), (43370521,28534870442704,1),
  (43448281,14292548874229,1), (43470961,213254845429,0), (45684000,78755140102952,0), (45927000,71389438009202,1), (46169881,71627173971979,0), (46872961,32180401932304,0),
  (47628000,19829523352952,0), (48473521,36784456787704,1), (48573961,8462841190429,1), (49571881,24192052488229,0), (51953281,54509282306104,0), (52293481,2124409015354,1),
  (52488000,31320018619202,1), (54189000,59162372533577,0), (54432000,51796670439827,0), (56133000,236755783577,1), (57591000,35444811791702,1), (57834000,28079109697952,1),
  (58076881,64408785920104,1), (59291881,70154033553229,1), (59535000,55921463612327,1), (60380521,29566068735829,1), (61236000,4361548956077,0), (64395000,67411958878577,0),
  (64638000,60046256784827,1), (66095881,54686059156354,0), (66339000,8486342128577,0), (67797000,43694398136702,1), (68040000,36328696042952,1), (69497881,7250937672604,1),
  (69741000,64171049957327,0), (71707561,19393543097554,0), (72728161,21043460366554,0), (72899881,39218084759479,0), (73143000,40453489215452,0), (74600881,15500524017604,1),
  (74844000,68295843129827,1), (75109561,51360690184429,0), (76545000,16735928473577,0), (76810561,27643129442554,1), (77490961,2275651431679,1), (77831161,29293046711554,1),
  (78246000,44578282387952,0), (78511561,3925568700679,0), (79191961,57960359260429,0), (79704000,384069825452,0), (79947000,72420636302327,0), (81405000,28226423739827,0),
  (82493521,38846853373954,0), (82593961,10525237776679,1), (83105881,55717257449479,0), (83106000,56068777654202,1), (83349000,48703075560452,1), (84194521,15129292632079,1),
  (84294961,66209945605429,1), (84807000,4508862997952,1), (85050000,76545429474827,0), (85995961,42492384863554,1), (88014481,59871513430354,0), (88209000,60193570826702,0),
  (88452000,52827868732952,1), (89375281,9136557408604,1), (90395881,10786474677604,1), (90998521,79063586805829,1), (91076281,64821265237354,1), (91854000,29110307991077,1),
  (93555000,56952661905452,0), (93797881,42753621764479,1), (94400521,31628465322079,0), (95256000,5392747249202,0), (96519481,20685978291604,0), (96957000,33235101163577,0),
  (97802521,63595612408954,1), (100116000,16883242515452,1), (101817000,44725596429827,0), (102060000,37359894336077,0), (107428561,77140647512554,0), (108449161,78790564781554,1),
  (108864000,69327041422952,0), (110565000,17767126766702,0), (112022881,49530067690729,0), (112023000,52975182774827,1), (113723881,25812506948854,1), (115425000,29257622032952,1),
  (115668000,21891919939202,1), (117125881,57779654035729,1), (118314961,68272342191679,0), (118826881,34062093293854,1), (119070000,77576627767952,1), (119335561,69922259460679,1),
  (120356161,71572176729679,0), (120771000,26016713111702,0), (122057161,47854615987804,1), (122229000,61224769119827,1), (122472000,53859067026077,1), (122737561,22487137976929,0),
  (123395281,11198953994854,0), (123417961,76521928536679,0), (123758161,24137055245929,1), (124173000,2299152369827,1), (125459161,419494504054,0), (126116881,68533579092604,1),
  (126797281,43166101081729,0), (126819961,29086807052929,0), (127575000,57983860198577,1), (127817881,44816018350729,1), (128498281,19448540339854,1), (128520961,5369246311054,0),
  (129276000,6423945542327,0), (129518881,21098457608854,0), (130977000,34266299456702,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 61510305625007, [
  (1689660,118191434078957,1), (6729361,58943604155914,0), (6889860,100993819519832,1), (15138900,61534569114257,1), (22793400,68631639719882,1), (51635761,100179404136289,0),
  (52656361,17998966046539,0), (56763180,93988950173357,0), (74599261,16652342393164,0), (75780360,38757969593582,1), (83434860,45855040199207,0), (84199500,13468596910007,0),
  (87091200,2137547430257,1), (88377361,42201796573414,0), (90554641,68658705251614,1), (99338400,13492860399257,1), (113518141,111241128885364,1), (113984701,26832262618639,0),
  (120526261,101817189660664,0), (134304361,1257158464039,0), (136948201,69414686252389,1), (140962680,45947241458357,1), (144403560,26317732033832,0), (152325360,109728675649832,1),
  (159445141,70296490775989,1), (159979860,116825746255457,1), (160744500,84439302966257,1), (167634360,123922816861082,1), (180231361,86422005731539,1), (182875201,28470048143014,0),
  (205650900,42002460268007,1), (224117161,83728758424789,1), (226158361,45477367622164,0), (228603060,104385508695707,1), (238979160,85981652099582,1), (244179360,68784037540457,0),
  (247835700,25066544771507,1), (251765701,30107833667389,0), (257787241,24459293369989,0), (282195900,112973166324257,0), (297493560,42149658769457,1), (301707180,68876238799607,1),
  (305148060,49246729375082,0), (315524160,30842872778957,1), (316726200,88940180222132,1), (318415860,19511823299207,1), (320724360,13645258219832,1), (336627900,107392563796757,0),
  (340975861,6170515037164,1), (354379741,11409002366239,1), (358740900,57834387003632,0), (366395400,64931457609257,1), (370597680,6640388873357,1), (381693060,120217435431332,0),
  (384861661,3477267730414,1), (386902861,91335362304664,1), (395568241,27734864418739,1), (397269360,84615964276082,1), (398034000,52229520986882,0), (408580200,47995542112757,0),
  (441495241,112899711686239,0), (462451680,91805236140857,1), (464458741,29372649943114,0), (465892560,72175726716332,0), (468614160,46674799514582,1), (469197241,98211635158114,1),
  (473814360,29477184955457,0), (476715661,47697476888539,1), (479160360,42440820640457,0), (487422241,71955073576864,1), (492160741,14684573414989,1), (499679161,90279900522289,1),
  (519485400,80763384344882,1), (527139900,87860454950507,0), (531342180,29569386214607,0), (533349241,31010435467489,0), (538087741,99849420682489,1), (538996680,36666456820232,1),
  (542437560,17036947395707,1), (554015700,56730398242757,1), (559520341,13483530697114,1), (568569661,91917686046664,0), (579276241,116175282734989,0), (596030400,25624605024257,1),
  (603684900,32721675629882,1), (614496661,50973047937289,0), (628410841,15121316221489,0), (629358660,69603796855832,0), (629941741,17960144463739,0), (630560700,1591618922132,0),
  (632250360,58272747376082,1), (637013160,76700867461457,0), (670567592,75229822908272,1), (674337841,100286163488989,1), (676777680,38304242344607,1), (680229900,103692381686132,1),
  (692086680,52498383555857,0), (694093741,76868430149989,1), (694613761,31392412112539,1), (705903660,14465017535207,1), (714760200,79659395584007,0), (716449860,10231038661082,0),
  (718597861,117903883033414,0), (740020741,35923792040614,1), (760977180,116372019006482,1), (764524861,76959244924039,0), (779926201,627694228639,0), (789155341,60979310903989,1),
  (791305200,24520616263382,0), (800649360,88298815322957,1), (810451861,36014606814664,1), (825386641,44091922385989,0), (825853201,85792541496139,1), (845176680,68330310291482,0),
  (855358261,77250406795039,1), (878321761,119832830428789,0), (879342361,37652392339039,1), (881009341,105199520062114,0), (914563773,114088824529744,0), (917707201,3903265277389,0),
  (924248761,78888192319414,0), (925269361,122817239606539,0), (940204141,4785069800989,1), (940670701,46485688911139,0), (946084860,97033671452957,0), (953739360,104130742058582,0),
  (971196361,81872601497164,1), (986131141,89949917068489,1), (993139261,80525977843789,1), (1009561201,48123474435514,1), (1014975360,34797821526707,0), (1022629860,41894892132332,1),
  (1056184292,11671612817897,1), (1075807861,107713217548414,1), (1077985141,8060640849739,1), (1078451701,49761259959889,1), (1112006133,38622787158019,1), (1112175241,29424643134364,1),
  (1144698361,109351003072789,1), (1175719860,57726818867957,0), (1204029241,73644852292489,1), (1224720000,62056234133132,0), (1236552361,27461726854039,0), (1262159701,12092192899264,1),
  (1272919741,75282637816864,0), (1300500360,39303898101707,1), (1334054792,1307636695397,1), (1336464360,80655816209207,0), (1349328661,26406265071664,0), (1360035241,50663861759989,0),
  (1364773741,119502846974989,0), (1372292161,68988688705414,1), (1385464500,84985231474382,1), (1405962241,9719223650614,1), (1418219161,28044050596039,1), (1428925741,52301647284364,0),
  (1433664241,121140632499364,1), (1451889241,94884070918114,0), (1461244860,62232895442957,1), (1469493900,22773645037382,0), (1497208860,103584813550457,0), (1529868060,49792657883207,0),
  (1538554500,100817158210007,1), (1546038900,93744351093632,0), (1546950841,78994951672114,0), (1580505273,9270550969744,0), (1592877841,38050313562739,0), (1594408741,40889141804989,0),
  (1627963173,33400591028869,1), (1630238400,45702642378632,1), (1637892900,52799712984257,0), (1638804841,123215160830239,1), (1659080761,54321409453789,0), (1683064861,14723394997789,0),
  (1691644500,116649084945632,1), (1694536200,105318035465882,0), (1706188860,37120184069207,0), (1706953500,4733740780007,1), (1714437900,123770419040507,0), (1744393201,23556691569889,0),
  (1748407680,23018244117107,0), (1768189500,61510305625007,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 88732835633501, [
  (150660,69995875992101,1), (9729720,74693980753451,0), (18113220,24676530770951,0), (19391400,105729409853126,0), (23114160,53618020748351,1), (26059320,102281568030701,1),
  (46077660,37240165504601,1), (49022820,85903712786951,1), (77648101,3578856415252,0), (92004660,4484455017101,1), (124002900,101180005618751,1), (125289061,67265778539077,1),
  (125629261,36887889998077,1), (137887801,119293169754877,1), (149226181,43654861609477,0), (160511101,116915347808377,0), (170474220,86158479424076,1), (177074100,1675436204501,0),
  (189586861,771686249452,0), (192465601,92019274731502,1), (192893400,52046439887501,1), (210277620,74584795051826,1), (212051401,54606707414377,1), (215429101,59263564244002,0),
  (216401220,53402768936576,0), (233241120,58206939808076,1), (252749160,15948953687726,0), (262328220,20647058449076,1), (263410261,92572597826827,1), (270711720,96739093843451,1),
  (271989900,51682487548751,0), (275562000,18308058085376,0), (286033561,90194775880327,1), (298525500,1930202841626,1), (305946601,119644990349002,1), (321255601,13734859772752,0),
  (321489000,111661832974751,1), (340880400,2548921817501,1), (350331361,23700683590702,0), (367566660,60169162845851,0), (371593861,16724930431327,1), (372795901,77535704755627,0),
  (393475320,92454854884451,1), (413493660,27413452358351,1), (421104301,51598034747377,0), (428418601,29020858000252,0), (431469061,92924418420952,0), (432442681,102069211978852,1),
  (462876120,20537872747451,1), (472803361,59186036618827,0), (475682101,24324139724002,0), (491963220,109087476765326,1), (514926720,92709621521576,1), (523310220,42692171539076,0),
  (532338361,39653927772577,0), (546626761,24877462819327,0), (570223681,31644434430727,0), (581848801,74527032088627,1), (589163101,51949855341502,1), (592200720,119668091184701,0),
  (593187181,124998209320102,1), (626741613,119401444267192,0), (633048901,42596280235627,0), (633547861,82115033960077,1), (642978000,8481344939126,1), (654810361,75139280800702,0),
  (688364793,59526894006667,1), (691722061,57984993900952,0), (704320801,110012385116752,0), (705234600,3313221728876,1), (715474620,92600435819951,1), (728198100,113044851862001,0),
  (730968181,54573431771977,0), (733056361,24246612098827,1), (758898601,82738490093377,1), (766980900,20928514924376,0), (784365120,43466870088701,1), (790488720,22284843973451,0),
  (812907900,114282289813751,1), (813452220,5906988729701,1), (820052100,47533430887001,0), (829843261,83291813188702,1), (838131181,69859429999477,0), (846077400,20564562585626,1),
  (867762720,49243313636576,1), (890726220,32865458392826,0), (893800861,47175609440077,0), (898672320,110470495652576,1), (914967900,97540482231251,1), (915063361,40199856280702,1),
  (916265401,101010630605002,1), (944599320,77714785165076,1), (944660761,45622746128077,0), (951975061,23045569380952,0), (964233601,105450849137752,0), (964467000,31410342280376,1),
  (987581160,122405012772101,1), (996188101,80554776060877,0), (1019151601,47799065573377,0), (1019579400,92991077996876,1), (1026723600,26242219070126,1), (1031082901,63341563544377,1),
  (1031581861,102860317268827,1), (1065136293,44301554502292,0), (1075807861,63128853621952,1), (1082890620,82773722673701,1), (1089756061,78730277209702,1), (1090096261,48352388668702,0),
  (1097397720,11574246575951,1), (1105405261,68551743469327,0), (1134941220,28835986070951,1), (1141623601,83284418601502,1), (1154053861,12236184920077,0), (1157904720,12458130827201,1),
  (1166288220,88550166221576,0), (1167566400,43493559926876,0), (1171138500,10119130463501,1), (1176518401,66071206085002,1), (1189251720,72172310977826,0), (1198279861,98614206650077,1),
  (1212215220,55794455734076,1), (1217216160,84735945711476,1), (1220161320,7290007616951,0), (1235191561,81459919750327,0), (1247450101,37755714130252,1), (1247790301,7377825589252,0),
  (1250500561,101659274550952,1), (1258142220,23038745246576,1), (1259128681,57849002820727,1), (1274437681,78048357621352,1), (1279322100,98304782142626,1), (1298990401,101556559113127,1),
  (1302368101,106213415942752,0), (1318104900,6188445205001,0), (1325249100,65549071655126,0), (1335489120,28726800369326,1), (1336060861,28189429101952,0), (1350349261,13412964148702,1),
  (1373946181,20179935760102,0), (1386995400,83164364850626,1), (1392885601,40485356670877,1), (1396909681,113533710649477,1), (1408194601,60684711471502,1), (1440149101,35788638394627,1),
  (1458532861,63674782130077,0), (1464813720,1747533429701,1), (1466091900,82800412511876,1), (1489055400,66422557268126,0), (1492627500,33048127804751,1), (1492778160,14311168163351,0),
  (1508043301,98547886446127,1), (1515741660,124042798296476,1), (1518686820,46596860201951,0), (1530666601,96170064499627,0), (1534690681,43108933101352,1), (1538705160,107664943052726,0),
  (1553630101,63414354012127,0), (1562621101,71273991422752,0), (1575051361,225757741327,0), (1577930101,91473346223377,1), (1600811100,121233779483876,1), (1617174720,63229482082826,0),
  (1619277361,86603779471327,0), (1623774600,104855924240126,0), (1639593900,29117442546251,1), (1645824301,28123108898002,0), (1656189061,69449492571577,1), (1656978120,51655797710576,1),
  (1662557400,12739587302501,1), (1668447601,25745286951502,1), (1680126181,45838575641977,1), (1685093101,106759344450877,1), (1718647533,91845399525967,0), (1719987901,89546131934377,0),
  (1740375720,57432241258451,1), (1741653900,12375634963751,1), (1745226000,105110690877251,1), (1748383261,34158247457452,1), (1768189500,88732835633501,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 483945227567, [
  (850500,17650363871942,1), (1200539,2509064152996,1), (16159500,74426928716942,1), (45805500,42251808865067,0), (61114500,99028373710067,0), (70091039,4146849677371,0),
  (76545000,32147798698817,1), (82944000,119268167659442,1), (91854000,88924363543817,0), (98253000,49935247127567,1), (100804500,101434503060692,0), (116018039,89311696944871,0),
  (116113500,32101582528817,0), (124173119,3466432114546,0), (131422500,88878147373817,0), (157221000,21081914494442,1), (161945039,48367058835496,1), (170100119,88631279382046,1),
  (187839000,8525558807567,1), (193063619,5104217638921,1), (213111119,18258495025171,0), (216027119,47686641272671,1), (224977500,85541917601942,1), (258531932,63791697933707,0),
  (260432939,96481558018246,0), (264384000,40189412278817,1), (270904500,3652641383192,1), (304458932,114563049189332,1), (321367500,55354093060067,1), (321489000,57806438580692,0),
  (327928619,105061127817046,1), (336676500,112130657905067,0), (343197000,75593887009442,0), (350892119,21534066073921,0), (367294500,99574302218192,1), (373815000,63037531322567,0),
  (396819119,106698913341421,0), (404433000,50481175635692,0), (416340000,38592065903192,1), (418251719,70776817506796,1), (419742000,107257740480692,1), (421177439,16230067323871,1),
  (422293500,32647511036942,1), (444140939,58812490957621,0), (452911500,20091155350067,0), (457919039,8696253911746,0), (468220500,76867720195067,1), (478710000,78404407847567,0),
  (487098479,8918438149021,1), (487142219,72414603031171,0), (488673119,24809637122671,0), (490067939,17867852848246,0), (503846039,93861101179246,0), (533025479,94083285416521,1),
  (533069219,31469964921796,1), (538682519,25064403759796,1), (540077339,18122619485371,1), (546466500,16754925578192,1), (549773039,52916463069871,0), (561646019,67646827393546,1),
  (563040839,60705043119121,0), (595700039,11971824960496,1), (607573019,26702189284171,1), (608967839,19760405009746,0), (624879479,12194009197771,1), (627547500,55900021568192,1),
  (647842979,54776432831521,1), (647886719,118272597713671,0), (649660500,123898450191317,1), (664686000,6806894985692,1), (664969500,54565529659442,1), (676593000,121027270630067,1),
  (691902000,51694350098192,0), (707211000,108470914943192,1), (710517539,98774457752371,1), (716733479,56414218355896,1), (722520000,39137994411317,1), (739740719,36383321494921,1),
  (743782500,89970004390067,0), (756444539,57829819642996,0), (759091500,20637083858192,1), (774400500,77413648703192,1), (785623979,58052003880271,1), (790114619,103371349101421,1),
  (804573000,97901854566317,1), (819882000,28568934034442,0), (850500000,16012578347567,0), (873813539,107327337712996,1), (881118000,3456222660692,0), (914672432,71740879173707,0),
  (927895619,106646920150171,0), (955840500,124444378699442,0), (965667539,25438061494246,1), (969331979,20382936819646,1), (970906619,36274135793296,0), (971149500,55111458167567,1),
  (973822619,65702282040796,1), (986458500,111888023012567,0), (996786119,108284705674546,0), (1011594539,110602908761746,1), (1019749619,24757643931421,0), (1028700000,39683922919442,1),
  (1059318000,27127567232567,1), (1062760619,80494344951421,0), (1064155439,73552560676996,0), (1065676619,109922491198921,1), (1068106500,120440902973192,0), (1101660932,35241658916207,1),
  (1109902500,81281364430067,1), (1111603619,68977853089546,1), (1126062000,29114862542567,0), (1131651119,82132130475796,1), (1155829500,125501573588192,1), (1171138500,56168653056317,1),
  (1171989000,73335071700692,0), (1183055339,75445112838496,0), (1186447500,112945217901317,1), (1201756500,43612297369442,1), (1216093500,80770098049442,1), (1217065500,100388862214442,0),
  (1217916000,117555280858817,0), (1223505119,242854257046,0), (1224899939,119410555359496,1), (1226421119,29671000504546,1), (1247863439,35883493616371,0), (1272348119,114835847772046,0),
  (1273514519,497620894171,0), (1282432500,32546413165067,0), (1292395619,1880639781421,1), (1292638500,112433951520692,0), (1293790439,121048340883871,0), (1313050500,19990057478192,0),
  (1323256500,99877595833817,0), (1343799839,121303107520996,0), (1350189000,97006416272567,1), (1362680939,122686126408246,0), (1365498000,27673495740692,1), (1388332019,87300253686046,1),
  (1389595500,51653910949442,0), (1405682219,10178753104921,0), (1411425000,71893704898817,0), (1426734000,2560784366942,1), (1434259019,46355615576671,1), (1435653839,39413831302246,1),
  (1445349539,74207674886746,1), (1447551000,86437355895692,1), (1451565479,31847435490271,0), (1451609219,95343600372421,0), (1453140119,47738634463921,0), (1458617339,81996254935996,0),
  (1461888000,123595156575692,0), (1468408500,87058385680067,1), (1477318500,56714581564442,0), (1492627500,113491146409442,1), (1493478000,4548079676942,1), (1497536219,54398962263046,1),
  (1507936500,44158225877567,0), (1514240039,75845460411121,0), (1526113019,90575824734796,0), (1527507839,83634040460371,0), (1554714000,105544853680067,1), (1560262500,49389318619442,0),
  (1573434839,42689402350996,0), (1589346479,35123006539021,1), (1606094039,120065669569246,1), (1612309979,77705430172771,0), (1619230500,20535985986317,0), (1652784932,13950447099332,0),
  (1658236979,36760792063396,1), (1665157500,64756195144442,0), (1671678000,28219424248817,1), (1677536039,84398340371746,0), (1680466500,121532759989442,1), (1711084500,108976404302567,0),
  (1723463039,43453702262371,0), (1727127479,38398577587771,0), (1732914000,3106712875067,0), (1748223000,59883277720067,1), (1768189500,483945227567,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 129246192050329, [
  (9323280,27975535888654,0), (9588841,31123511694983,0), (12231961,19182126339083,1), (14315400,77787760400704,1), (14691841,43497891212483,0), (16127280,36225122233654,1),
  (18130680,49241136244654,1), (19190041,170862338172233,0), (22592041,179111924517233,0), (23006880,166316515790779,0), (26676000,108654962641579,0), (29810880,174566102135779,1),
  (32021881,152925598676558,0), (35140680,69865102107154,1), (40526881,173549564539058,1), (40621680,208847716502779,1), (44591641,105415619835233,0), (45025081,62707205786933,0),
  (45044280,71285864199904,0), (47557681,206479163366183,0), (50036400,121098088711954,0), (51029881,146083679842808,0), (51848280,79535450544904,1), (53851680,92551464555904,1),
  (57369600,29413102694329,0), (57536881,214797496264058,1), (58199641,138413965215233,0), (58727880,209626844102029,1), (59534881,166707645705308,0), (61165681,1270703034308,0),
  (66663961,151175507859083,1), (66704641,159037931077733,0), (67046400,141722054574454,0), (69670681,21894668896808,1), (70861680,113175430418404,1), (75168961,171799473721583,0),
  (78953400,156158830678204,1), (79649881,30213001794683,1), (80765280,114596192511154,0), (81648000,228241228190329,0), (82585440,119273358779929,1), (83673961,192423439584083,1),
  (84148081,157577448754433,1), (85757400,164408417023204,1), (89389440,127522945124929,1), (99741841,11530744125608,1), (103558680,46949584482154,0), (105786961,7838945114708,1),
  (106582680,156485758729654,0), (109607641,130737266810858,1), (111458880,35354332563904,1), (112745041,159519156947858,1), (116486280,157906520822404,0), (116751841,52778675850608,0),
  (117369000,33344750789704,0), (118112641,151361232673358,0), (122269680,69635946930904,0), (123215641,163735612190858,0), (125334000,228273964644079,0), (130169880,58040695012654,0),
  (132138000,236523550989079,0), (134379000,53968716652204,1), (136079881,114116532755933,0), (139184881,174580762832183,0), (142586881,182830349177183,1), (143249641,106446818128358,0),
  (144584881,134740498618433,1), (147085081,71987990425058,1), (149148000,18940711139704,1), (149687881,147114878135933,1), (151091881,203454315039683,1), (151389000,74592682514704,0),
  (154720681,228134327521808,1), (161055000,33377487243454,1), (161594881,175988430343433,0), (163225681,10551487672433,0), (164189880,99288626737654,0), (169198081,125610301667558,1),
  (170100000,97279044963454,0), (171037440,226517981264929,0), (175000680,133570241104654,0), (175202881,208986775723433,0), (182331961,193454637877208,0), (184791841,217770402750608,1),
  (184869000,62251039450954,1), (186227280,4257975146779,0), (189748440,10997538001804,0), (191748600,192342433008079,1), (198552600,200592019353079,1), (199910880,142598955048904,1),
  (205240680,37897955020279,1), (206758440,31621503864304,1), (208265641,131768465103983,0), (210626881,109615270365308,0), (212949961,29494109270333,0), (213786000,97311781417204,1),
  (216770641,152392430966483,1), (219908041,181174321103483,1), (220136400,89130941625079,1), (220590000,105561367762204,1), (221948280,47568303458029,1), (222831000,161213339137204,0),
  (223914841,74433840006233,1), (228413041,201798286965983,0), (232497000,119998143865954,0), (234738000,175650115240954,0), (236804641,95103636903983,0), (236918041,222422252828483,1),
  (241244881,183861547470308,0), (242479440,74931832175554,1), (245309641,115727602766483,0), (245743081,73019188718183,1), (248275681,216791146297433,1), (251747881,156395662774058,1),
  (252685440,87306211693054,1), (256311000,148871696073454,0), (258917641,148725948146483,0), (272484961,173861870307833,0), (272867400,153065235798829,0), (273658680,14982437395279,1),
  (276499440,116179763900554,0), (276682680,124518611642779,1), (280200600,61380249781204,0), (282365881,230641939879058,0), (284391961,202735422515333,0), (285228000,183932438039704,0),
  (287398681,73454583553058,1), (288362880,11636771822029,0), (288406440,130616540004304,0), (289494961,215109802032833,0), (291954841,1218761194358,0), (292369680,37668799844029,1),
  (293692680,145142577505279,1), (295210440,138866126349304,1), (301820641,120425283879608,1), (302238000,204556403902204,0), (304479000,22001569565329,1), (304958041,149207174016608,0),
  (308588400,196375564110079,1), (309379680,58292765706529,0), (310325641,141049249742108,0), (317789881,131270434520933,1), (320606280,167187305460529,1), (321489000,42625535427829,0),
  (323933641,174047595122108,1), (324127440,173926868315554,1), (328292881,103804549824683,0), (331077841,96089004161858,1), (332931600,125314543954954,1), (336797881,124428515687183,1),
  (340200000,65311897876579,0), (343967641,116758801059608,1), (344081041,5870611272233,1), (345100680,101603094017779,1), (345302881,145052481549683,1), (350405881,157426861067183,1),
  (350406000,77686277394079,0), (351642600,148000906403704,0), (352472641,137382766922108,0), (352906081,94674352873808,0), (355438681,239504741183,1), (356912881,226140677488433,0),
  (359848440,217237196626804,0), (361411081,115298318736308,1), (362110680,122227059880279,0), (365417881,8557837639058,1), (366039961,162518689083458,0), (368652600,168624872266204,1),
  (375340680,5930807933404,1), (385509841,228082385681858,0), (386127000,120996605705329,0), (386870641,88458136792733,1), (387020880,131255773824529,1), (390008041,117240026929733,0),
  (391554961,224390586670958,1), (392931000,129246192050329,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1, [
  (33554432,66168956280046,1), (67108864,1015990836710866,0), (100663296,78660889983586,0), (134217728,1955845540098706,0), (167772160,1948775162373601,1), (201326592,139661722504396,1),
  (234881024,233829451338466,1), (268435456,1797757494873811,0), (301989888,1380591789529681,1), (325503479,725576444805713,1), (356944439,1489179762958388,0), (362070119,1607038853207288,0),
  (395624551,911550666339623,0), (415044119,1854821071641038,0), (417357479,447152905661963,1), (445662119,1762013225259788,1), (449841719,912217443299663,0), (451520039,59113970052638,1),
  (453924119,1328615314063538,0), (476280119,1669205378878538,1), (479416439,1117948377433388,0), (480096839,830037813992888,1), (480459719,819409596918413,1), (484542119,1235807467682288,1),
  (485540039,670614557875763,0), (509211479,168729366518213,1), (510034439,1025140531052138,0), (510714839,737229967611638,0), (511077719,726601750537163,1), (512756039,2017359528697013,1),
  (515840519,855089057860538,1), (543374039,1924551682315763,1), (545778119,1050191774919788,1), (546458519,762281211479288,1), (546776039,484998865113263,1), (580330471,396680233237598,0),
  (613884903,1545251854521383,0), (647439335,1119193835172368,1), (680993767,1481832651724553,0), (714548199,691066758539438,1), (748102631,774445413844148,1), (781657063,1168407786112058,0),
  (815211495,1995987500439668,1), (848765927,32452064884103,0), (882320359,1120551468259988,1), (915874791,1319332559666948,1), (949429223,1742176855173983,1), (968481479,920472922206338,1),
  (970347719,1478345306225288,1), (974430119,1894743176989163,0), (996786119,91471990397288,0), (999922439,1684076240359013,0), (1000602839,1396165676918513,0), (1034157271,1468713978770348,0),
  (1035666119,1709127484226663,1), (1060335479,642049383062588,1), (1061838839,1210549984156013,0), (1066964519,1328409074404913,1), (1091776439,1405652701215263,0), (1094498039,254010447453263,1),
  (1097582519,1235601228023663,0), (1123074839,1024934291393513,0), (1123437719,1014306074319038,0), (1125116039,161202601072013,0), (1128518039,865511035276388,1), (1149876119,1771294009897913,0),
  (1153692839,932126445012263,1), (1155734039,68394754690763,0), (1158818519,1049985535261163,1), (1159136039,772703188895138,0), (1180494119,1678486163516663,0), (1182807479,270817997537588,0),
  (1184673719,828690381556538,1), (1188756119,1245088252320413,1), (1222310551,1607609514198998,1), (1255864983,1558134958530158,0), (1289419415,1913931485028518,1), (1322973847,258721481593703,1),
  (1356528279,1258322064932213,1), (1390082711,1214038371548048,0), (1423637143,239806848497708,0), (1457191575,1168650235210193,1), (1490746007,896486240038253,0), (1524300439,1460943150165263,1),
  (1557854871,851471019420848,0), (1591409303,1471480428573383,1), (1611459479,1115369399606963,1), (1617408119,2089639654389788,1), (1639764119,286368467797913,1), (1642077479,1022561553225713,0),
  (1642900439,1878972717759638,0), (1643580839,1591062154319138,1), (1677135271,104438636965973,1), (1679324519,1616113398186788,1), (1712878951,1805393346820373,1), (1746433383,1062953538171533,0),
  (1779987815,790750304156768,1), (1813542247,911263761483203,0), (1847096679,438313182239213,1), (1880651111,935408592745673,0), (1914205543,2126693485257833,0), (1947759975,998296277185943,0),
  (1981314407,1072614908504003,1), (2014868839,879141073184138,0), (2048423271,1525668463465973,1), (2081977703,738092202502883,1), (2115532135,495744628403243,0), (2149086567,49098325434803,1),
  (2182640999,2103173046036563,1), (2216195431,1008430839504398,1), (2249749863,1100953006703558,0), (2283304295,611376044116793,0), (2316858727,1069309069428728,0), (2350413159,770883187281488,0),
  (2383967591,1981957839889073,1), (2417522023,89870011722983,1), (2451076455,1889097940212218,1), (2484630887,112009645912028,0), (2518185319,866026761748913,0), (2551739751,554262296134373,0),
  (2585294183,951741985249283,0), (2618848615,224948939514518,0), (2652403047,953089677974078,0), (2685957479,1290609263781338,0), (2719511911,253524337429673,1), (2753066343,830762884776833,0),
  (2786620775,1581311479360568,0), (2796201119,660398820118538,0), (2797199039,95205910312013,0), (2830753471,981369665439473,0), (2864307903,1740148331922008,1), (2897862335,1898779744774868,1),
  (2931416767,312453787320803,0), (2964971199,301273803738188,0), (2998525631,1359134846046023,1), (3032080063,1363304263512683,0), (3065634495,631712158635293,0), (3099188927,1006934451887228,1),
  (3132743359,730758513458738,0), (3166297791,1904021991868823,1), (3199852223,1937073332574608,0), (3216591119,1938348133384163,1), (3218904479,530679967405088,0), (3224853119,1504950222187913,1),
  (3249522479,437872121023838,1), (3250345439,1294283285557763,1), (3251025839,1006372722117263,1), (3284580271,2053403410972223,1), (3286089119,1319334529425413,0), (3308445119,1659924594240413,0),
  (3310758479,252256428261338,0), (3317705039,661333773237638,0), (3339063119,1567116747859163,1), (3344921039,2008078744058888,0), (3348005519,845808273222413,1), (3348323039,568525926856388,1),
  (3369681119,1474308901477913,1), (3371994479,66640735498838,0), (3372817439,923051900032763,0), (3373860719,624513119517788,1), (3375539039,1915270897677638,0), (3378941039,475718080475138,1),
  (3400299119,1381501055096663,1), (3403435439,830244053651513,0), (3404478719,531705273136538,0), (3406157039,1822463051296388,0), (3409559039,382910234093888,0), (3430917119,1288693208715413,1),
  (3434733839,449525643829763,0), (3439179119,855295297519163,1), (3472733551,48437694993998,0), (3506287983,1753031435930783,0), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1780400817279431, [
  (26937360,1896574634889281,1), (30618000,1687592970898181,0), (57555360,1803766788508031,0), (72961560,76008779781281,0), (88173360,1710958942126781,1), (121727792,1778674588066301,1),
  (134197560,2034254338425656,0), (167751992,1785539422417676,1), (195955200,1615202850720806,0), (229509632,995462788846451,0), (234472439,2125481615812228,1), (264601080,1242877412911481,1),
  (295219080,1150069566530231,0), (295549679,1250008014259678,1), (329104111,75325789013938,1), (330833160,818884030148531,0), (331173360,293797859289281,1), (356785679,1157200167878428,1),
  (361451160,726076183767281,1), (373614239,509181411168103,1), (407168671,313518845415238,1), (422687160,540460491004781,1), (434850239,416373564786853,1), (441981479,1970697769920553,1),
  (475535911,385451309969188,1), (479416439,1754250230287228,1), (496086239,323565718405603,1), (497787239,440091125528728,1), (503217479,1877889923539303,1), (520506000,202667428798181,1),
  (540652439,1661442383905978,1), (550783800,634945753276181,1), (559023239,347283279147478,1), (564453479,1785082077158053,1), (581401800,542137906894931,0), (590104559,1141160614999078,1),
  (608679360,133225553645531,1), (612360000,2068105141061306,0), (620259239,254475432766228,0), (653813671,1438556183214613,1), (662625479,241083604266178,0), (681495239,161667586384978,1),
  (715049671,1067324797689613,1), (716461200,37469462239556,1), (747079200,2088522867265181,0), (761769360,1813047573146156,1), (769788479,1150600498802428,1), (773812559,862737075855328,0),
  (777697200,1995715020883931,1), (785097479,55467911503678,0), (792387360,1720239726764906,1), (808315200,1902907174502681,0), (841869632,2418832567076,0), (875424064,1157838457099871,1),
  (890219279,396382067210803,0), (923773711,91000003069438,1), (943193160,1106588353930406,1), (976747592,647508986124926,0), (1010302024,1994525253520346,1), (1018756559,491505690330328,1),
  (1030880639,1371056944561978,0), (1064435071,330842976739738,0), (1071289800,1201073616201806,1), (1091277479,1735289931004303,0), (1092116639,1278249098180728,0), (1125671071,2103472842621613,1),
  (1132525800,1015457923439306,0), (1163484000,397563906198806,1), (1193761800,829842230676806,1), (1196399279,2076204086711428,0), (1224379800,737034384295556,1), (1251657360,328122031046156,0),
  (1285211792,535049446557551,0), (1318766224,258370344406721,1), (1318871279,1890588393948928,0), (1338081239,119388456366853,0), (1371635671,898208277617113,0), (1397797679,1723328030804053,0),
  (1399317239,26580609985603,0), (1420675200,46750246877681,0), (1454229632,1153236127694576,0), (1459033679,1630520184422803,0), (1460553239,2077634015011228,0), (1481911200,2004995805522056,1),
  (1509966360,1008418276424906,0), (1520428439,176516841805978,0), (1529539200,1384214433060806,0), (1554571559,751367660197828,0), (1560157200,1291406586679556,0), (1581505679,1444904491660303,0),
  (1590775200,1198598740298306,0), (1605465479,207348688676803,1), (1615807559,658559813816578,0), (1627092479,1995151900871803,0), (1660646911,483267833774188,0), (1694201343,1013860900927648,1),
  (1704136439,2041954554069103,0), (1714267800,1395970093602431,1), (1738279559,472944121054078,1), (1749564479,1809536208109303,0), (1783118911,1884666314131063,1), (1816673343,187871068134523,0),
  (1850227775,2023750150954933,1), (1860751559,287328428291578,0), (1872046080,658187980709606,0), (1876060559,1336057092399703,1), (1902664080,565380134328356,0), (1906215239,449371910166853,0),
  (1911645479,1887170708177428,1), (1937296559,1243249246018453,0), (1938618360,1852969678494281,1), (1948581479,435980081666803,1), (1963900080,379764441565856,0), (1972881479,1794362861796178,0),
  (1999854360,1667353985731781,0), (2025136080,194148748803356,0), (2028687239,263756217404353,1), (2055744479,1345496976203053,1), (2063653200,241646724278306,1), (2071892639,1937184807487603,1),
  (2094271200,148838877897056,0), (2127825632,1561590651772076,1), (2152944360,1203314753825531,0), (2160866279,1686411131910178,1), (2172517200,1579110910461431,1), (2194364639,1751569114725103,1),
  (2222102279,1593603285528928,0), (2233753200,1393495217698931,0), (2264371200,1300687371317681,1), (2297925632,1881262122640826,1), (2316836639,1565953421962603,1), (2323384560,1830077076386906,0),
  (2354002560,1737269230005656,0), (2378072639,1473145575581353,1), (2411627071,739197500817238,1), (2423500679,1240727229621553,0), (2457055111,38202650461438,0), (2484895439,1930585138411603,1),
  (2508696479,2054224831663678,1), (2515024080,853084458110231,0), (2548578512,148020103181876,1), (2582132944,82324171804421,1), (2606878080,574660918966481,1), (2611874160,336283228966031,1),
  (2612214360,1955058309513656,0), (2622517679,2011032354585928,1), (2624037239,314284933767478,1), (2657591671,1677794187219613,1), (2691146103,1275565278412198,1), (2692404479,1775801292519928,0),
  (2698732080,296237379822731,1), (2704068360,1676634770369906,0), (2729839439,1559353752886603,1), (2734686360,1583826923988656,0), (2746509239,128669241004978,1), (2753640479,1682993446138678,1),
  (2770929000,1956735725403806,0), (2791075439,1466545906505353,1), (2795922360,1398211231226156,0), (2806384439,371413319206603,0), (2807745239,35861394623728,1), (2814876479,1590185599757428,0),
  (2815495200,1774007387862056,1), (2828484360,1980101696632406,1), (2840527559,946264137598453,0), (2846113200,1681199541480806,0), (2876112479,1497377753376178,0), (2876731200,1588391695099556,0),
  (2891421479,402245166077428,0), (2893401000,1585504339878806,1), (2920338360,1701678157488656,1), (2924019000,1492696493497556,0), (2935744560,2117781400168781,1), (2937348479,1404569906994928,1),
  (2950956360,1608870311107406,0), (2966362560,2024973553787531,1), (2974284479,2097240531891178,1), (2981574360,1516062464726156,1), (2993154239,2017824514009978,0), (2996980560,1932165707406281,0),
  (3012192360,1423254618344906,1), (3024235559,667840598454703,0), (3036359639,1547391852686353,1), (3042810360,1330446771963656,1), (3076364792,256625907413801,1), (3109919224,1288537439238596,1),
  (3143473656,779038482086666,1), (3157992479,1818816992747428,1), (3158002080,1047980935510856,1), (3191556512,927606012784376,1), (3192171239,644268387567478,1), (3207943559,389417059310953,0),
  (3219228479,1726009146366178,1), (3224574360,98901381888656,0), (3249856080,769557396367106,1), (3253407239,551460541186228,0), (3285810360,2057146940533031,0), (3316088160,345564013604156,0),
  (3321712800,811280661400556,1), (3341700479,1540393453603678,1), (3346706160,252756167222906,0), (3357848639,2132081284888228,1), (3372328080,398326010842106,1), (3385586279,1974115455692053,0),
  (3403775639,990544774398853,0), (3413907000,7770951397556,0), (3438900360,1593107708626781,0), (3446822279,1881307609310803,1), (3456250560,540048011687531,0), (3489804992,96436618278926,1),
  (3505420800,254433583113056,0), (3508058279,1788499762929553,0), (3536379000,1780400817279431,1)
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

private def list_0 : List ℕ := [863025, 863333, 992775, 993489, 995325, 1002939, 1003193, 1003403, 1014225, 1021125, 1021839, 1023983, 1030575, 1032383, 1033335, 1033433, 1040025, 1040739, 1040993, 1041315, 1041833, 1042883, 1049475, 1050443, 1050765, 1051283, 1052333, 1058925, 1060103, 1061475]
private def rows_ok_0 : PLift (checkRows orbitTable list_0 [
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,84,4),(18,53,114),(8,15,54),(16,62,19),(20,157,80),(15,24,16),(5,24,99),(6,33,103),(9,2,133),(10,74,27),(19,66,161),(21,107,31),(12,160,33),(11,35,63),(17,90,143),(22,94,116),(24,85,47),(23,0,128),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,31,4),(18,98,157),(8,162,38),(16,14,142),(20,64,169),(14,22,16),(4,68,48),(3,8,62),(9,30,157),(10,31,161),(19,134,48),(21,39,145),(12,87,124),(11,91,139),(17,3,78),(22,172,16),(24,9,179),(23,0,129),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,13,1),(18,68,2),(8,124,17),(16,69,152),(20,160,128),(15,19,27),(5,38,49),(6,6,20),(9,111,19),(10,126,38),(19,39,177),(21,109,84),(12,111,169),(11,113,21),(17,75,25),(22,75,106),(24,164,139),(23,0,142),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,45,62),(18,41,130),(8,134,29),(16,94,0),(20,73,44),(13,17,19),(5,76,101),(6,27,43),(9,80,166),(10,83,163),(19,107,62),(21,85,49),(12,3,69),(11,31,82),(17,156,118),(22,125,163),(24,105,88),(23,0,143),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,52,15),(18,38,133),(8,32,94),(16,170,79),(20,36,2),(15,52,61),(5,63,95),(6,50,82),(9,155,64),(10,158,67),(19,138,110),(21,128,95),(12,91,159),(11,87,2),(17,40,164),(22,71,105),(24,111,94),(23,0,144),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,25,1),(18,97,65),(8,143,69),(16,88,6),(20,130,97),(13,2,7),(5,43,2),(6,9,72),(9,59,145),(10,164,82),(19,113,78),(21,86,54),(12,24,120),(11,25,105),(17,65,12),(22,42,87),(24,107,93),(23,0,145),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,2,22),(18,125,101),(8,122,44),(16,153,66),(20,127,96),(14,44,54),(4,58,33),(3,54,30),(9,85,5),(10,6,95),(19,99,60),(21,135,105),(12,94,14),(11,171,75),(17,68,16),(22,2,53),(24,157,138),(23,0,146),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,0,57),(18,126,105),(8,56,147),(16,147,63),(20,110,81),(14,63,10),(4,38,11),(3,11,59),(9,21,107),(10,105,20),(19,32,178),(21,152,116),(12,125,48),(11,116,48),(17,101,59),(22,9,60),(24,199,183),(23,0,147),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,19,82),(18,150,9),(8,58,9),(16,162,89),(20,143,114),(15,41,67),(5,87,3),(6,14,30),(9,103,31),(10,144,72),(19,141,126),(21,132,104),(12,132,85),(11,73,39),(17,5,142),(22,65,126),(24,115,100),(23,0,149),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,59,9),(18,74,122),(8,161,139),(16,60,163),(20,144,121),(15,49,74),(5,16,65),(6,46,102),(9,40,139),(10,23,127),(19,57,28),(21,113,91),(12,162,136),(11,90,65),(17,117,82),(22,155,55),(24,171,150),(23,0,150),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,90,67),(18,48,94),(8,0,146),(16,78,16),(20,61,40),(13,25,9),(5,58,17),(6,70,21),(9,4,109),(10,148,84),(19,120,97),(21,87,65),(12,64,41),(11,9,152),(17,29,163),(22,36,110),(24,113,99),(23,0,151),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,46,22),(18,89,140),(8,52,34),(16,110,43),(20,103,79),(14,1,25),(4,12,56),(3,49,27),(9,101,42),(10,8,118),(19,14,171),(21,72,46),(12,65,49),(11,145,119),(17,0,147),(22,56,132),(24,44,28),(23,0,152),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,47,49),(18,129,51),(8,6,4),(16,56,166),(20,24,3),(15,2,36),(5,71,69),(6,28,23),(9,9,118),(10,103,46),(19,61,36),(21,114,97),(12,8,6),(11,83,79),(17,4,152),(22,67,151),(24,175,156),(23,0,153),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,41,70),(18,135,66),(8,63,68),(16,124,65),(20,55,38),(14,7,37),(4,25,32),(3,46,50),(9,77,23),(10,119,62),(19,103,74),(21,11,172),(12,106,112),(11,163,173),(17,74,44),(22,111,24),(24,87,76),(23,0,154),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,74,93),(18,107,32),(8,16,24),(16,150,98),(20,58,43),(15,58,12),(5,9,21),(6,42,57),(9,152,96),(10,54,1),(19,112,92),(21,151,127),(12,25,37),(11,34,42),(17,13,159),(22,68,158),(24,144,136),(23,0,155),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,26,57),(18,146,75),(8,66,73),(16,106,50),(20,159,140),(14,30,66),(4,51,63),(3,38,45),(9,72,20),(10,90,37),(19,20,179),(21,73,53),(12,90,98),(11,134,144),(17,83,57),(22,141,57),(24,45,33),(23,0,156),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,27,75),(18,27,142),(8,20,45),(16,52,2),(20,75,60),(15,39,78),(5,39,79),(6,10,55),(9,154,105),(10,10,133),(19,70,47),(21,117,101),(12,35,56),(11,77,103),(17,89,62),(22,150,79),(24,178,162),(23,0,157),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,56,49),(18,6,123),(8,30,57),(16,68,23),(20,171,152),(13,22,10),(5,77,32),(6,29,83),(9,121,74),(10,136,87),(19,130,114),(21,89,76),(12,104,133),(11,166,23),(17,166,139),(22,31,134),(24,116,104),(23,0,158),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,34,64),(18,31,153),(8,2,36),(16,137,84),(20,167,149),(14,27,67),(4,21,50),(3,70,34),(9,158,108),(10,155,108),(19,116,101),(21,141,125),(12,170,26),(11,126,167),(17,167,140),(22,170,101),(24,170,153),(23,0,159),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,76,70),(18,151,118),(8,159,23),(16,1,129),(20,42,22),(15,14,62),(5,57,10),(6,26,84),(9,94,54),(10,142,93),(19,87,64),(21,69,50),(12,173,32),(11,112,150),(17,175,153),(22,113,44),(24,132,124),(23,0,160),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,23,15),(18,34,4),(8,79,102),(16,119,67),(20,105,89),(14,34,5),(4,0,37),(3,32,0),(9,56,3),(10,26,152),(19,106,85),(21,13,175),(12,123,154),(11,154,15),(17,134,123),(22,17,122),(24,89,79),(23,0,161),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,10,93),(18,43,16),(8,80,107),(16,103,55),(20,39,21),(14,65,31),(4,26,70),(3,23,66),(9,53,0),(10,172,123),(19,29,5),(21,74,59),(12,109,141),(11,124,174),(17,148,127),(22,50,154),(24,49,39),(23,0,162),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,0,22),(7,11,20),(18,82,76),(8,35,85),(16,44,8),(20,133,115),(15,72,47),(5,103,93),(6,89,85),(9,127,84),(10,91,50),(19,76,58),(21,118,106),(12,50,105),(11,70,123),(17,151,130),(22,63,0),(24,181,167),(23,0,163),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,18,4),(18,86,83),(8,19,76),(16,132,90),(20,47,34),(14,57,32),(4,60,55),(3,56,51),(9,131,90),(10,59,22),(19,121,109),(21,142,131),(12,18,70),(11,117,13),(17,72,53),(22,84,23),(24,172,158),(23,0,164),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,63,15),(18,46,45),(8,3,64),(16,165,133),(20,91,77),(15,54,21),(5,19,18),(6,8,2),(9,70,35),(10,49,11),(19,94,79),(21,71,55),(12,20,75),(11,106,0),(17,81,67),(22,20,139),(24,133,127),(23,0,165),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,6,51),(18,93,95),(8,88,144),(16,116,73),(20,163,148),(14,69,42),(4,42,44),(3,18,19),(9,28,162),(10,109,71),(19,111,96),(21,15,2),(12,144,27),(11,142,33),(17,39,19),(22,107,49),(24,91,83),(23,0,166),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,91,33),(18,103,109),(8,90,150),(16,95,58),(20,87,76),(14,23,0),(4,1,5),(3,10,15),(9,24,159),(10,80,44),(19,33,16),(21,77,62),(12,127,13),(11,115,17),(17,49,31),(22,135,81),(24,52,42),(23,0,167),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,92,53),(18,136,18),(8,48,126),(16,39,13),(20,9,175),(15,30,5),(5,55,102),(6,71,5),(9,102,71),(10,174,140),(19,83,67),(21,120,110),(12,68,149),(11,62,151),(17,55,36),(22,147,102),(24,184,174),(23,0,168),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,94,70),(18,141,23),(8,137,49),(16,122,92),(20,82,72),(14,39,18),(4,10,43),(3,67,28),(9,41,6),(10,68,40),(19,72,59),(21,162,150),(12,67,152),(11,71,170),(17,169,158),(22,174,128),(24,211,205),(23,0,169),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,34,64),(18,116,153),(8,123,39),(16,143,115),(20,59,52),(15,64,34),(5,91,41),(6,15,64),(9,144,115),(10,25,171),(19,157,148),(21,139,129),(12,52,142),(11,49,127),(17,18,174),(22,142,100),(24,123,118),(23,0,170),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_1 : List ℕ := [1191939, 1201643, 1203225, 1219575, 1220289, 1229025, 1230315, 1230833, 1231575, 1238475, 1239443, 1239653, 1239765, 1241025, 1241333, 1248639, 1248893, 1249103, 1249215, 1249733, 1250685, 1259183, 1259925, 1260135, 1260233, 1390389, 1390965, 1392225, 1399125, 1400093]
private def rows_ok_1 : PLift (checkRows orbitTable list_1 [
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,85,28),(18,102,20),(8,72,11),(16,169,96),(20,155,10),(13,3,0),(5,47,44),(6,12,3),(9,57,149),(10,36,128),(19,180,42),(21,111,147),(12,66,5),(11,46,158),(17,104,138),(22,175,146),(24,140,165),(23,0,10),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,50,82),(18,25,137),(8,61,31),(16,59,161),(20,33,65),(14,6,9),(4,34,67),(3,41,2),(9,61,165),(10,130,65),(19,173,37),(21,171,25),(12,157,126),(11,12,147),(17,165,50),(22,54,39),(24,206,11),(23,0,11),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,73,15),(18,154,120),(8,153,125),(16,71,9),(20,170,28),(15,42,44),(5,94,45),(6,16,66),(9,95,33),(10,17,121),(19,50,102),(21,167,21),(12,172,145),(11,98,72),(17,54,107),(22,26,11),(24,145,177),(23,0,12),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,15,13),(7,7,67),(18,131,7),(8,98,117),(16,140,85),(20,51,86),(15,3,18),(5,73,12),(6,32,63),(9,1,120),(10,149,97),(19,150,3),(21,153,14),(12,53,72),(11,108,128),(17,52,112),(22,29,40),(24,1,24),(23,0,14),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,27,19),(7,39,37),(18,112,132),(8,106,133),(16,159,111),(20,142,7),(13,11,16),(5,26,59),(6,47,88),(9,147,93),(10,101,51),(19,18,75),(21,115,164),(12,129,148),(11,26,45),(17,133,27),(22,83,92),(24,143,182),(23,0,15),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,3,7),(7,87,9),(18,29,96),(8,112,155),(16,136,91),(20,99,146),(15,40,65),(5,42,20),(6,13,93),(9,150,106),(10,55,14),(19,154,11),(21,154,18),(12,71,122),(11,100,156),(17,124,6),(22,114,137),(24,3,29),(23,0,16),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,48,4),(18,155,63),(8,87,140),(16,83,42),(20,63,106),(15,15,33),(5,60,50),(6,31,18),(9,88,55),(10,16,147),(19,165,34),(21,92,140),(12,45,96),(11,140,27),(17,47,116),(22,76,99),(24,173,204),(23,0,17),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,80,42),(18,39,115),(8,169,53),(16,29,160),(20,137,4),(14,36,53),(4,3,65),(3,36,24),(9,51,7),(10,73,33),(19,174,52),(21,43,88),(12,163,46),(11,7,53),(17,1,79),(22,159,7),(24,125,147),(23,0,18),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,30,22),(18,5,73),(8,22,77),(16,61,21),(20,154,25),(15,70,10),(5,66,62),(6,56,45),(9,18,151),(10,85,45),(19,71,125),(21,170,34),(12,57,115),(11,76,133),(17,97,154),(22,109,136),(24,152,188),(23,0,19),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,66,49),(18,84,28),(8,130,33),(16,131,97),(20,158,30),(15,73,23),(5,0,29),(6,91,19),(9,119,86),(10,137,102),(19,158,26),(21,157,22),(12,97,164),(11,92,6),(17,17,94),(22,22,62),(24,5,34),(23,0,20),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,71,33),(18,88,33),(8,109,18),(16,38,10),(20,68,117),(14,58,13),(4,62,15),(3,60,7),(9,123,91),(10,111,76),(19,9,80),(21,177,44),(12,60,137),(11,149,52),(17,111,172),(22,46,86),(24,0,26),(23,0,21),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,69,64),(18,90,37),(8,46,120),(16,36,4),(20,56,101),(14,11,33),(4,41,64),(3,13,37),(9,58,26),(10,32,175),(19,152,12),(21,8,61),(12,93,166),(11,102,19),(17,136,41),(22,52,90),(24,32,61),(23,0,22),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,29,42),(18,49,0),(8,96,5),(16,76,49),(20,118,168),(15,55,77),(5,22,54),(6,11,44),(9,65,38),(10,94,64),(19,167,43),(21,96,148),(12,62,139),(11,129,44),(17,121,10),(22,161,21),(24,176,208),(23,0,23),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,14,57),(18,58,13),(8,37,108),(16,57,25),(20,35,78),(15,26,57),(5,33,67),(6,37,79),(9,171,135),(10,166,131),(19,77,132),(21,173,37),(12,76,158),(11,68,161),(17,157,69),(22,15,61),(24,154,193),(23,0,24),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,54,57),(18,106,55),(8,14,93),(16,5,146),(20,113,165),(14,24,49),(4,4,28),(3,12,40),(9,16,161),(10,122,92),(19,139,170),(21,102,158),(12,165,79),(11,148,54),(17,92,155),(22,97,140),(24,80,108),(23,0,25),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,83,49),(18,121,100),(8,149,84),(16,145,123),(20,129,1),(13,20,6),(5,5,80),(6,92,69),(9,68,50),(10,169,145),(19,38,105),(21,121,176),(12,10,117),(11,1,88),(17,171,85),(22,167,45),(24,151,192),(23,0,26),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,60,64),(18,144,127),(8,128,59),(16,35,15),(20,124,177),(14,20,50),(4,35,22),(3,42,25),(9,99,73),(10,13,165),(19,19,90),(21,178,52),(12,84,7),(11,137,64),(17,173,87),(22,131,6),(24,2,31),(23,0,27),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,58,4),(18,147,128),(8,60,157),(16,33,12),(20,108,161),(14,40,3),(4,13,71),(3,68,53),(9,32,8),(10,114,88),(19,155,27),(21,10,64),(12,116,44),(11,94,37),(17,42,120),(22,138,12),(24,35,65),(23,0,28),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,12,70),(18,110,87),(8,110,47),(16,72,53),(20,174,49),(15,6,46),(5,81,61),(6,90,73),(9,44,14),(10,4,154),(19,172,54),(21,98,156),(12,88,12),(11,121,56),(17,11,98),(22,73,119),(24,180,212),(23,0,29),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,52,15),(18,152,133),(8,27,132),(16,20,167),(20,66,116),(14,28,60),(4,16,6),(3,4,65),(9,172,143),(10,57,41),(19,2,73),(21,45,93),(12,36,138),(11,165,81),(17,149,58),(22,152,35),(24,128,155),(23,0,30),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,91,33),(18,119,109),(8,151,86),(16,47,28),(20,69,123),(15,1,38),(5,97,75),(6,87,75),(9,69,52),(10,168,146),(19,17,88),(21,4,60),(12,130,63),(11,36,135),(17,102,168),(22,112,168),(24,198,14),(23,0,31),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,36,51),(18,47,71),(8,42,168),(16,17,3),(20,120,176),(14,61,26),(4,54,8),(3,63,14),(9,140,125),(10,139,124),(19,7,84),(21,47,100),(12,51,9),(11,155,104),(17,51,128),(22,66,133),(24,129,161),(23,0,32),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,71,33),(18,14,33),(8,62,25),(16,46,34),(20,141,17),(15,17,63),(5,51,83),(6,99,24),(9,112,100),(10,151,138),(19,89,140),(21,174,51),(12,118,80),(11,59,30),(17,129,38),(22,13,85),(24,159,200),(23,0,33),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,69,64),(18,15,37),(8,160,127),(16,41,32),(20,126,6),(15,35,0),(5,52,90),(6,65,101),(9,49,34),(10,78,63),(19,25,100),(21,5,63),(12,147,114),(11,29,162),(17,162,77),(22,18,89),(24,201,18),(23,0,34),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,21,33),(18,54,79),(8,43,1),(16,164,155),(20,50,100),(14,15,55),(4,17,40),(3,52,5),(9,138,122),(10,112,96),(19,143,4),(21,103,165),(12,39,168),(11,125,84),(17,61,132),(22,93,165),(24,84,117),(23,0,35),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,35,88),(18,1,61),(8,8,163),(16,74,18),(20,57,156),(13,14,8),(5,8,86),(6,97,74),(9,22,132),(10,160,98),(19,124,22),(21,146,67),(12,134,121),(11,55,47),(17,34,170),(22,48,129),(24,189,36),(23,0,48),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,55,22),(18,145,52),(8,141,135),(16,11,120),(20,102,26),(15,68,50),(5,84,64),(6,95,76),(9,169,104),(10,167,107),(19,81,162),(21,119,40),(12,29,19),(11,22,11),(17,46,9),(22,127,37),(24,209,55),(23,0,49),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,44,42),(18,158,64),(8,81,71),(16,157,99),(20,16,111),(15,43,20),(5,98,78),(6,17,0),(9,89,36),(10,61,3),(19,145,69),(21,16,112),(12,43,40),(11,122,114),(17,95,66),(22,166,74),(24,194,41),(23,0,50),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,18,31),(7,81,62),(18,78,21),(8,12,26),(16,54,168),(20,20,119),(15,51,32),(5,23,48),(6,49,78),(9,25,141),(10,116,60),(19,63,159),(21,0,99),(12,82,92),(11,146,164),(17,15,160),(22,82,171),(24,37,92),(23,0,51),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,89,51),(18,80,24),(8,166,13),(16,139,82),(20,107,37),(14,35,21),(4,9,27),(3,31,47),(9,29,148),(10,86,35),(19,115,13),(21,23,123),(12,47,61),(11,28,40),(17,110,86),(22,103,19),(24,30,86),(23,0,52),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_2 : List ℕ := [1400303, 1411125, 1418739, 1419203, 1420785, 1428443, 1429283, 1430235, 1438103, 1438215, 1438733, 1439783, 1446375, 1447553, 1448183, 1449135, 1449233, 1455825, 1456539, 1457115, 1458375, 1588839, 1590675, 1597575, 1598289, 1598543, 1598753, 1609785]
private def rows_ok_2 : PLift (checkRows orbitTable list_2 [
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,86,82),(18,81,26),(8,97,115),(16,135,77),(20,93,18),(14,52,46),(4,52,7),(3,57,3),(9,129,76),(10,9,129),(19,55,153),(21,33,134),(12,78,95),(11,160,4),(17,135,119),(22,108,28),(24,63,120),(23,0,53),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,8,15),(18,111,91),(8,100,148),(16,148,107),(20,125,53),(15,31,28),(5,13,100),(6,80,59),(9,46,174),(10,48,7),(19,151,91),(21,19,122),(12,86,131),(11,107,168),(17,64,37),(22,162,96),(24,197,50),(23,0,55),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,6,25),(7,77,1),(18,10,22),(8,50,113),(16,64,30),(20,48,150),(13,24,23),(5,92,7),(6,34,48),(9,113,78),(10,53,18),(19,136,53),(21,155,83),(12,16,89),(11,38,97),(17,80,63),(22,130,80),(24,195,48),(23,0,56),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,54,57),(18,35,55),(8,129,28),(16,126,87),(20,29,135),(14,47,48),(4,2,18),(3,26,43),(9,75,48),(10,173,135),(19,68,163),(21,36,144),(12,119,11),(11,136,43),(17,115,100),(22,104,51),(24,67,126),(23,0,57),(0,0,0)],
  [(0,0,0),(0,1,0),(1,11,5),(2,17,25),(7,86,82),(18,8,26),(8,51,121),(16,141,108),(20,166,92),(15,9,13),(5,70,4),(6,22,58),(9,116,81),(10,52,21),(19,123,35),(21,29,138),(12,135,38),(11,61,141),(17,161,146),(22,78,25),(24,16,78),(23,0,58),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,43,57),(18,92,143),(8,40,136),(16,125,100),(20,94,32),(14,59,68),(4,66,45),(3,61,35),(9,117,92),(10,153,125),(19,129,45),(21,27,136),(12,107,28),(11,5,85),(17,141,131),(22,5,143),(24,38,97),(23,0,59),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,31,4),(18,98,157),(8,105,38),(16,109,80),(20,41,147),(14,71,8),(4,46,24),(3,21,1),(9,13,167),(10,24,0),(19,117,31),(21,79,6),(12,55,155),(11,24,109),(17,122,109),(22,32,169),(24,163,20),(23,0,60),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,65,22),(18,60,124),(8,65,158),(16,138,114),(20,45,153),(15,48,59),(5,37,11),(6,1,86),(9,87,67),(10,132,113),(19,128,44),(21,32,143),(12,151,83),(11,57,172),(17,70,56),(22,164,123),(24,19,82),(23,0,61),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,2,1),(7,21,33),(18,149,79),(8,154,103),(16,117,101),(20,138,70),(14,41,51),(4,14,23),(3,71,9),(9,27,10),(10,159,141),(19,82,175),(21,38,160),(12,156,110),(11,118,67),(17,88,76),(22,98,77),(24,69,131),(23,0,62),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,68,4),(18,113,40),(8,41,156),(16,158,144),(20,23,136),(15,7,22),(5,85,1),(6,96,4),(9,39,17),(10,47,34),(19,108,23),(21,130,68),(12,128,77),(11,153,95),(17,60,48),(22,34,4),(24,4,70),(23,0,63),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,32,16),(7,16,42),(18,156,85),(8,118,78),(16,105,86),(20,90,31),(14,29,43),(4,19,30),(3,6,20),(9,163,146),(10,106,89),(19,122,40),(21,81,12),(12,74,31),(11,16,130),(17,14,2),(22,117,91),(24,166,23),(23,0,64),(0,0,0)],
  [(0,0,0),(0,1,0),(1,1,5),(2,5,19),(7,2,22),(18,3,101),(8,122,82),(16,81,66),(20,19,134),(14,56,2),(4,47,61),(3,69,16),(9,160,142),(10,77,58),(19,49,160),(21,135,75),(12,58,14),(11,171,111),(17,24,16),(22,145,120),(24,119,191),(23,0,65),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,3,49),(18,42,12),(8,83,55),(16,31,22),(20,112,54),(15,69,8),(5,25,74),(6,52,7),(9,66,60),(10,170,162),(19,98,10),(21,7,124),(12,2,150),(11,101,74),(17,28,21),(22,156,144),(24,46,109),(23,0,66),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,23,28),(7,5,64),(18,44,19),(8,164,145),(16,112,104),(20,13,131),(14,4,19),(4,53,29),(3,58,29),(9,175,168),(10,66,56),(19,86,0),(21,41,163),(12,0,153),(11,110,86),(17,150,145),(22,8,173),(24,71,134),(23,0,67),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,94,70),(18,50,23),(8,137,111),(16,102,92),(20,145,84),(14,62,12),(4,59,36),(3,64,39),(9,136,128),(10,12,5),(19,127,51),(21,82,17),(12,100,73),(11,8,157),(17,93,91),(22,27,14),(24,168,27),(23,0,68),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,40,93),(18,17,148),(8,89,75),(16,128,121),(20,151,88),(15,37,66),(5,53,27),(6,67,40),(9,43,37),(10,120,117),(19,135,65),(21,35,159),(12,17,174),(11,50,32),(17,33,30),(22,160,149),(24,22,90),(23,0,69),(0,0,0)],
  [(0,0,0),(0,1,0),(1,3,5),(2,26,13),(7,78,57),(18,57,30),(8,138,116),(16,75,70),(20,74,11),(14,17,38),(4,20,69),(3,55,33),(9,134,124),(10,156,150),(19,56,164),(21,137,80),(12,81,59),(11,159,132),(17,103,99),(22,58,47),(24,121,196),(23,0,70),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,5),(2,12,28),(7,79,75),(18,99,104),(8,91,92),(16,26,27),(20,172,109),(15,25,53),(5,82,89),(6,35,39),(9,45,47),(10,79,81),(19,104,24),(21,9,126),(12,22,23),(11,93,96),(17,105,106),(22,70,72),(24,51,114),(23,0,71),(0,0,0)],
  [(0,0,0),(0,1,0),(1,8,5),(2,24,1),(7,17,49),(18,70,72),(8,95,101),(16,45,48),(20,83,27),(13,18,1),(5,30,36),(6,53,60),(9,11,12),(10,28,30),(19,144,95),(21,161,94),(12,99,102),(11,10,14),(17,7,8),(22,118,121),(24,203,60),(23,0,72),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,20,10),(7,41,70),(18,59,66),(8,67,74),(16,149,151),(20,132,71),(15,76,29),(5,6,15),(6,51,61),(9,153,156),(10,39,42),(19,118,41),(21,133,78),(12,161,167),(11,131,138),(17,22,23),(22,30,33),(24,7,75),(23,0,73),(0,0,0)],
  [(0,0,0),(0,1,0),(1,6,5),(2,14,7),(7,24,93),(18,67,77),(8,167,7),(16,127,130),(20,46,162),(15,56,79),(5,14,31),(6,81,94),(9,79,82),(10,104,110),(19,168,131),(21,26,149),(12,4,15),(11,69,78),(17,71,73),(22,64,69),(24,207,64),(23,0,74),(0,0,0)],
  [(0,0,0),(0,1,0),(1,2,5),(2,21,16),(7,72,53),(18,56,108),(8,114,152),(16,156,113),(20,139,122),(13,26,15),(5,68,35),(6,77,38),(9,164,114),(10,115,69),(19,21,181),(21,1,166),(12,21,54),(11,66,99),(17,137,35),(22,95,115),(24,12,106),(23,0,87),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,5),(2,11,22),(7,84,4),(18,53,114),(8,15,54),(16,62,19),(20,95,80),(15,75,45),(5,56,28),(6,100,68),(9,62,15),(10,15,143),(19,66,46),(21,48,31),(12,108,146),(11,143,18),(17,26,96),(22,38,59),(24,17,112),(23,0,88),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,30,4),(7,32,28),(18,134,62),(8,119,10),(16,134,93),(20,98,85),(15,4,60),(5,88,96),(6,36,41),(9,170,126),(10,70,29),(19,156,146),(21,30,20),(12,143,30),(11,169,51),(17,126,20),(22,124,157),(24,72,169),(23,0,89),(0,0,0)],
  [(0,0,0),(0,1,0),(1,4,5),(2,9,10),(7,61,88),(18,117,36),(8,131,21),(16,154,118),(20,15,5),(13,12,4),(5,34,40),(6,54,62),(9,137,98),(10,19,157),(19,30,8),(21,3,169),(12,42,103),(11,60,120),(17,43,113),(22,3,41),(24,13,110),(23,0,90),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,38,15),(18,138,69),(8,104,165),(16,40,7),(20,12,0),(14,70,45),(4,49,57),(3,17,22),(9,173,130),(10,43,2),(19,6,176),(21,58,42),(12,113,171),(11,41,89),(17,45,114),(22,148,1),(24,68,160),(23,0,91),(0,0,0)],
  [(0,0,0),(0,1,0),(1,9,5),(2,29,31),(7,36,51),(18,139,71),(8,42,99),(16,37,3),(20,178,164),(14,14,64),(4,31,39),(3,44,48),(9,97,63),(10,134,99),(19,149,142),(21,70,57),(12,140,34),(11,3,58),(17,84,144),(22,153,10),(24,98,202),(23,0,92),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,5),(2,8,4),(7,52,15),(18,11,133),(8,142,70),(16,51,24),(20,14,8),(15,11,71),(5,72,46),(6,25,98),(9,110,83),(10,100,75),(19,15,1),(21,66,56),(12,1,101),(11,80,20),(17,32,108),(22,43,88),(24,57,146),(23,0,94),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rows_ok_0.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_1.down) (checkRows_sound orbitTable_ok rows_ok_2.down))

end A249609CertH1

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  A249609CertH1.all_rows
