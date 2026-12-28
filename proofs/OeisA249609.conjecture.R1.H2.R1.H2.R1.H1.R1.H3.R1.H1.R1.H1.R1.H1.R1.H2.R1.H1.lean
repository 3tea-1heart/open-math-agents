import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificates for column 22.
   Uses 2^22-bit folded block division along shared <2>-orbits and
   compact data-driven arc verification for all 97 rows of H1. -/
-- Credit: @benfavre
-- Engine adapted from @Cameron-Lyons (Apache-2.0):
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace A249609OrbitCert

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

private def checkSegQM (d q m a e : ℕ) : ℕ × ℕ :=
  if e < 4194304 then
    let n := a <<< e
    (n % d, folded 22 (n / d))
  else
    let s := blocks22 d q m (e / 4194304) a 0
    let n := s.1 <<< (e % 4194304)
    (n % d, (s.2 + folded 22 (n / d)) % 2)

private theorem segmentQM {d a e r p : ℕ} (hd : 0 < d) (ha : a < d)
    (h : checkSegQM d (2 ^ 4194304 / d) (2 ^ 4194304 % d) a e = (r, p)) : run d a e = (r, p) := by
  rw [← h]
  unfold checkSegQM
  by_cases hlt : e < 4194304
  · rw [if_pos hlt]
    simp only [run, state, Nat.shiftLeft_eq, folded_spec]
  · rw [if_neg hlt]
    simp only [Nat.shiftLeft_eq, blocks22_spec d 4194304 hd _ _ _ ha,
      folded_spec, show wt 0 = 0 by rfl, Nat.zero_add]
    conv_lhs => rw [← Nat.div_add_mod' e 4194304]
    simpa only [Nat.add_mod_mod] using
      (chain (d := d) (a := a) (w := e / 4194304 * 4194304) (u := e % 4194304) hd rfl rfl)

private abbrev Point := ℕ × ℕ × ℕ

private abbrev edge (d : ℕ) (s t : Point) : Prop :=
  s.1 ≤ t.1 ∧ s.2.1 < d ∧ t.2.2 < 2 ∧
    checkSegQM d (2 ^ 4194304 / d) (2 ^ 4194304 % d) s.2.1 (t.1 - s.1) = (t.2.1, (s.2.2 + t.2.2) % 2)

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
    checkPathQM d (2 ^ 4194304 / d) (2 ^ 4194304 % d) s ts = true → Path d s ts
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

private def checkOrbit (o : Orbit) : Bool :=
  let base := (1 : ℕ) <<< 4194304
  decide (0 < o.1) && decide (o.2.1 < o.1) &&
    ((pick o.2.1 o.2.2 o.2.2.length).2.1 == o.2.1) &&
    checkPathQM o.1 (base / o.1) (base % o.1) (0, o.2.1, 0) o.2.2

private theorem checkOrbit_sound {o : Orbit} (h : checkOrbit o = true) : OrbitValid o := by
  unfold checkOrbit at h
  dsimp only at h
  rw [Nat.shiftLeft_eq, Nat.one_mul] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨h1, h2, checkPathQM_sound h4, h3⟩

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

private def columnSpec : List (Bool × ℕ) := [(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma falling22 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    (columnSpec : List (Bool × ℕ)).foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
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

private theorem expandCol (w : ℕ) : word w columnSpec = (2 ^ (w + 90)).descFactorial 22 := by
  rw [pow_add]
  exact falling22 (2 ^ w) (2 ^ 90) (by positivity) (by decide)

private def checkRow (orbs : List Orbit) (w : ℕ) (ws : List StepRef) : Bool :=
  match checkSteps orbs 2143861251406875 w columnSpec ws with
  | some (_, 0) => true
  | _ => false

private theorem checkRow_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {w : ℕ} {ws : List StepRef} (h : checkRow orbs w ws = true) :
    (Nat.digits 2 ((2 ^ (w + 90)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  unfold checkRow at h
  cases hcs : checkSteps orbs 2143861251406875 w columnSpec ws with
  | none => rw [hcs] at h; cases h
  | some sp =>
    rcases sp with ⟨s, p⟩
    rw [hcs] at h
    cases p with
    | zero =>
      have hst := checkSteps_sound horbs (by decide : 0 < 2143861251406875) hcs
      have hpar : wt (word w columnSpec / 2143861251406875) % 2 = 0 := congrArg Prod.snd hst
      rw [expandCol] at hpar
      exact hpar
    | succ _ => cases h

private def checkRows (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow orbs (3240 * r + 2705 - 90) ws && checkRows orbs rs wss
  | _, _ => false

private theorem checkRows_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)},
      checkRows orbs rs wss = true →
        ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have hr := checkRow_sound horbs h.1
      rwa [show 3240 * r + 2705 - 90 + 90 = 3240 * r + 2705 by omega] at hr
    · exact checkRows_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

private lemma valid_cons {o : Orbit} {os : List Orbit}
    (ho : OrbitValid o) (hos : ∀ x ∈ os, OrbitValid x) : ∀ x ∈ o :: os, OrbitValid x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ho
  · exact hos x hx'

private lemma forall_append {xs ys : List ℕ} {P : ℕ → Prop}
    (hx : ∀ j ∈ xs, P j) (hy : ∀ j ∈ ys, P j) : ∀ j ∈ xs ++ ys, P j := by
  intro j h
  rcases List.mem_append.mp h with h | h
  · exact hx j h
  · exact hy j h

set_option maxRecDepth 4096 in
private def orb0 : Orbit := (2143861251406875, 1, [
  (18055895,1963567193050418,1), (140527895,1787232284926043,1), (152775095,697668168410168,0), (214011095,1681431340051418,1), (226258295,591867223535543,1), (232381895,1119015790981043,0), (287494295,1575630395176793,0), (305865095,1013214846106418,1),
  (385471895,1434562468677293,0), (416089895,1926444054497918,1), (428337095,836879937982043,1), (458955095,1328761523802668,0), (489573095,1820643109623293,0), (501820295,731078993107418,0), (520191095,168663444037043,0), (532438295,1222960578928043,1),
  (538561895,1750109146373543,1), (630415895,1081892652428543,1), (661033895,1573774238249168,1), (722269895,413676158483543,1), (765135095,1959854879195168,0), (783505895,1397439330124793,1), (814123895,1889320915945418,1), (948843095,623421891305168,0),
  (997831895,552887928055418,0), (1028449895,1044769513876043,1), (1059067895,1536651099696668,0), (1083562295,1501384118071793,0), (1101933095,938968569001418,0), (1114180295,1993265703892418,1), (1132551095,1430850154822043,1), (1163169095,1922731740642668,0),
  (1255023095,1254515246697668,1), (1304011895,1183981283447918,1), (1408113095,1570061924393918,0), (1426483895,1007646375323543,1), (1438731095,2061943510214543,1), (1450978295,972379393698668,0), (1481596295,1464260979519293,1), (1499967095,901845430448918,0),
  (1512214295,1956142565339918,1), (1548955895,831311467199168,1), (1573450295,796044485574293,1), (1640809895,163094973254168,0), (1671427895,654976559074793,0), (1702045895,1146858144895418,1), (1744911095,549175614200168,0), (1757158295,1603472749091168,0),
  (1775529095,1041057200020793,1), (1806147095,1532938785841418,1), (1824517895,970523236771043,1), (1898001095,864722291896418,1), (1916371895,302306742826043,1), (1971484295,758921347021793,1), (2008225895,1777951500287918,0), (2081709095,1672150555413293,0),
  (2093956295,582586438897418,1), (2100079895,1109735006342918,1), (2112327095,20170889827043,1), (2124574295,1074468024718043,0), (2155192295,1566349610538668,1), (2216428295,406251530773043,0), (2234799095,1987697233109543,0), (2283787895,1917163269859793,0),
  (2314405895,265183604273543,0), (2326653095,1319480739164543,0), (2387889095,159382659398918,0), (2449125095,1143145831040168,0), (2540979095,474929337095168,1), (2614462295,369128392220543,0), (2755305095,1774239186432668,0), (2785923095,122259520846418,0),
  (2859406295,16458575971793,0), (2939013095,437806198542668,0), (2988001895,367272235292918,0), (3000249095,1421569370183918,1), (3012496295,332005253668043,0), (3030867095,1913450956004543,1), (3043114295,823886839488668,1), (3061485095,261471290418293,0),
  (3079855895,1842916992754793,1), (3092103095,753352876238918,0), (3104350295,1807650011129918,1), (3110473895,190937327168543,0), (3183957095,85136382293918,0), (3202327895,1666582084630418,0), (3257440295,2123196688826168,0), (3337047095,400683059990168,0),
  (3355417895,1982128762326668,0), (3367665095,892564645810793,0), (3379912295,1946861780701793,0), (3386035895,330149096740418,1), (3398283095,1384446231631418,1), (3441148295,786763700936168,0), (3447271895,1313912268381668,0), (3477889895,1805793854202293,1),
  (3502384295,1770526872577418,0), (3536379000,1,1)
])
private lemma orb0_ok : OrbitValid orb0 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (2143861251406875, 833469765853526, [
  (18055895,813472266528868,0), (18370800,1128598717345901,1), (39803400,400985201716901,1), (48988800,1620480303166526,1), (79606800,2112361888987151,1), (94600895,1574496606855118,1), (122472000,657134857729151,0), (131342495,310453739142493,0),
  (140842800,952263809221526,0), (192578495,1776817711966243,1), (207887495,1071478079468743,1), (214326000,2132779615191026,1), (223511400,1208413465233776,0), (253814495,1099320433383118,0), (259938095,1245956830665493,1), (262999895,247344403603243,1),
  (278308895,1685866022512618,1), (315050495,421823154799993,1), (324550800,1759692072738401,1), (367416000,304465041480401,0), (376601400,1523960142930026,1), (391595495,1182847495126243,1), (398034000,796346627301026,0), (407219400,2015841728750651,1),
  (437837400,363862063164401,0), (446707895,358713819260743,0), (462016895,1797235438170118,1), (514067495,1971714189366868,1), (520506000,620011719176651,1), (529691400,1839506820626276,1), (538876800,915140670669026,0), (612360000,2095656476638526,0),
  (636539495,616719632200618,0), (642978000,443676811052276,1), (645724895,1908604853827618,1), (661348800,738805762544651,0), (682781400,11192246915651,0), (691966800,1230687348365276,1), (704214000,1427439982693526,0), (713399400,503073832736276,1),
  (722584800,1722568934185901,1), (734517095,819040737311743,0), (749826095,113701104814243,0), (752887895,1258949929158868,0), (765450000,267341902927901,0), (774635400,1486837004377526,0), (783820800,562470854420276,0), (795753095,141543458728618,1),
  (796068000,759223488748526,1), (804938495,1433428680355618,0), (814123895,581452650575743,0), (820247495,728089047858118,0), (979776000,1566651752265401,1), (1010394000,2058533338086026,0), (1013140895,2131343685142618,0), (1019579400,1134167188128776,1),
  (1041012000,406553672499776,1), (1050197400,1626048773949401,1), (1056006095,1013937214712368,1), (1059067895,15324787650118,0), (1074376895,1453846406559493,1), (1080815400,2117930359770026,0), (1117242095,336439936129243,0), (1172354495,1656167511670618,1),
  (1172669400,1449713865825026,0), (1181854800,525347715867776,0), (1239714095,1125306630369868,0), (1242775895,126694203307618,1), (1248899495,273330600589993,0), (1285956000,53883856251026,0), (1304011895,1593058176131368,0), (1310135495,1739694573413743,1),
  (1356377400,113280877935026,0), (1386995400,605162463755651,0), (1408428000,2021410199533526,0), (1426483895,238063618965118,0), (1426798800,172677899619026,1), (1469349095,1264518399941743,1), (1478534495,412542370161868,0), (1509467400,428827555631276,0),
  (1530585095,587021121358618,1), (1530900000,1845075291409151,0), (1539770495,1878906342985618,1), (1545894095,2025542740267993,0), (1548955895,1026930313205743,1), (1579888800,488224577315276,1), (1591821095,2053385094182368,0), (1601006495,1201409064402493,1),
  (1601321400,1904472313093151,0), (1610191895,349433034622618,1), (1610506800,980106163135901,0), (1616315495,496069431904993,0), (1622754000,1176858797464151,1), (1653372000,1668740383284776,0), (1662557400,744374233327526,1), (1671742800,1963869334777151,0),
  (1683990000,16760717698526,0), (1714293095,698390537016118,1), (1723793400,1728137404968776,0), (1738787495,1284936126145618,1), (1784714495,1312778480059993,0), (1790838095,1459414877342368,1), (1800023495,607438847562493,1), (1806462000,1984287060981026,1),
  (1815647400,1059920911023776,0), (1824832800,135554761066526,1), (1861259495,2073802820386243,0), (1898316000,1316070567036026,0), (1913310095,104420320176118,0), (1922495495,1396305541803118,0), (1947304800,2103081104349026,1), (1977607895,572171865937618,1),
  (1990170000,647854073091026,1), (2008540800,942983024583401,0), (2029973400,215369508954401,0), (2035782095,893287014416743,0), (2038843895,2038535838761368,0), (2060591400,707251094775026,0), (2069776800,1926746196224651,0), (2081709095,921129368331118,0),
  (2082024000,2123498830552901,0), (2090894495,69153338551243,0), (2100079895,1361038560178243,1), (2106203495,1507674957460618,1), (2152130495,1535517311374993,0), (2213681400,1022797772471276,0), (2265732000,787065842662901,1), (2274602495,180522754208743,0),
  (2274917400,2006560944112526,0), (2296350000,1278947428483526,0), (2305535400,354581278526276,1), (2330029800,748086547182776,0), (2336153400,846462864346901,1), (2366771400,1338344450167526,1), (2391265800,1731849718824026,0), (2412383495,264049815951868,0),
  (2421568895,1555935037578868,0), (2458625400,670127956222526,0), (2473619495,1730413788775618,0), (2510361095,466370921062993,1), (2534855495,1052916510192493,0), (2556288095,494213274977368,1), (2589967895,228782834326993,1), (2605276895,1667304453236368,0),
  (2605591800,887298316754651,1), (2611715400,985674633918776,0), (2636209800,1379179902575276,1), (2642333400,1477556219739401,1), (2666512895,989807174653243,1), (2672951400,1969437805560026,0), (2678760095,1283079969217993,0), (2755305095,2044104309544243,0),
  (2764490495,1192128279764368,1), (2816541095,1366607030961118,0), (2825726495,514631001181243,0), (2834911895,1806516222808243,0), (2850220895,1101176590310743,0), (2877777095,689109752377993,1), (2886962495,1980994974004993,0), (2963822400,1282659742338776,0),
  (2969946000,1381036059502901,1), (3000249095,1477976446618618,0), (3025058400,122561662573151,0), (3061800000,712819565557901,1), (3070670495,2092364389662493,0), (3079855895,1240388359882618,1), (3092418000,1204701151378526,1), (3107412095,828321521949868,0),
  (3116597495,2120206743576868,1), (3116912400,1598206420035026,0), (3156400895,2001412700208868,1), (3168648095,150824243366743,1), (3184272000,536484657433526,1), (3187333800,1657603441719026,1), (3217636895,1323915421625743,0), (3217951800,5623776132776,1),
  (3239069495,765212186410618,0), (3239384400,1421871511910651,1), (3263563895,1351757775540118,1), (3270002400,1913753097731276,0), (3300620400,261773432145026,0), (3324799895,674260496956993,0), (3331238400,753655017965651,0), (3337362000,852031335129776,0),
  (3340108895,2112782115866368,0), (3367980000,1343912920950401,1), (3386035895,2140624469780743,1), (3401344895,1435284837283243,0), (3422777495,876581602068118,0), (3429216000,183814841184776,1), (3438086495,171241969570618,1), (3459834000,675696427005401,1),
  (3499322495,1637605942394368,0), (3536379000,833469765853526,1)
])
private lemma orb1_ok : OrbitValid orb1 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (79402268570625, 28224140845591, [
  (1045895,37008572327663,0), (2268000,55722761995591,0), (2406695,72688033269788,1), (3540695,36252360246038,0), (3767495,28965225641288,0), (3969000,76346727858091,1), (4309200,32830159888216,1), (7144200,67203436325716,1),
  (7257600,52697913669091,0), (7282895,74819176408913,1), (7711200,74078091613216,0), (8416895,38383503385163,0), (8505000,51941701587466,1), (9412200,15299788905091,0), (10004495,66775829722538,0), (10546200,29049099480091,0),
  (10659600,14543576823466,0), (11138495,30340156698788,0), (11340000,6912709454341,0), (13494600,48916853260966,0), (14540495,435406198163,0), (14742000,48160641179341,0), (14880695,68906972861663,1), (15195600,69540819123466,1),
  (15674495,43402001745038,1), (16443000,68784607041841,1), (17148695,75437895384788,1), (18055895,46289356965788,1), (18509495,31715087756288,0), (19731600,45135792852841,0), (20550695,45533144884163,0), (20777495,38246010279413,1),
  (20890895,34602442977038,0), (21117695,27315308372288,1), (21546000,51254236058716,1), (21886200,7737668088841,0), (22680000,65003546633716,0), (23045495,44776932802538,1), (23385695,33846230895413,1), (23587200,28361633951341,0),
  (25968600,41354732444716,0), (26535600,48229387732216,0), (26787695,3941480394788,0), (28123200,3956607680716,1), (28236600,68853353594716,0), (31071600,23824361461591,1), (31890695,78187757499788,0), (32230895,67257055592663,0),
  (32319000,23068149379966,1), (33226200,65828505268216,0), (33251495,34464949871288,0), (33906600,58197637899091,0), (36174600,6293990478466,0), (36766895,916632068288,0), (36855000,78065391679966,1), (36993695,73031766034163,1),
  (37308600,20043301053466,1), (38127695,36596093010413,0), (38354495,29308958405663,1), (38556000,19287088971841,0), (39261695,160419986663,0), (39601895,68631986650163,1), (41958000,60535020696841,1), (42865200,23893108014466,1),
  (43545600,16262240645341,1), (44137895,2291563125788,1), (44364695,74406697091663,0), (44591495,67119562486913,0), (45498695,37971024067913,0), (45700200,58266384451966,0), (45838895,27040322160788,0), (46494000,36129994426216,1),
  (46859495,73650485010038,1), (47401200,78890350314466,1), (48106895,33571244683913,1), (49240895,76537840230788,0), (49467695,69250705626038,0), (49896000,77377926151216,1), (51508895,3666494183288,1), (52050600,39979801387216,0),
  (52869695,39345955125413,1), (53209895,28415253218288,1), (54230495,75025416067538,1), (54885600,74353077824716,0), (54999000,59847555168091,1), (55339200,16330987198216,0), (55704695,27659041136663,0), (56133000,73596865743091,0),
  (56838695,70625636683538,0), (57040200,36954953060716,0), (57632495,45120665566913,1), (58287600,36198740979091,1), (59988600,56822706841591,1), (61122600,70572017416591,1), (61374695,4285213159163,0), (61576200,12549926790091,0),
  (61689600,77446672704091,0), (62823600,11793714708466,1), (63075695,29033972194163,1), (64071000,11037502626841,0), (64524600,32417680570966,0), (65116895,42852029322038,1), (67611695,42095817240413,0), (67926600,73665612295966,1),
  (68972495,77775278182538,0), (69627600,14887309587841,0), (70081200,36267487531966,0), (70219895,37696037856413,1), (70308000,7256442218716,1), (72487895,44226960379538,0), (72576000,34755063368716,0), (73710000,48504373943716,1),
  (73848695,504152751038,1), (74982695,43470748297913,1), (75864600,11106249179716,0), (76683695,68219507332913,1), (77590895,39070968913913,0), (78699600,45479525617216,1), (78724895,2635295890163,0), (79153200,66859703561341,1),
  (79266600,52354180904716,0), (79858895,45601891437038,0), (79947000,44723313535591,1), (80085695,38314756832288,0), (80425895,27384054925163,1), (80854200,8081400853216,1), (81446495,73994217774413,1), (82101600,7325188771591,0),
  (82215000,72221934685591,0), (82580495,37558544750663,0), (83349000,6568976689966,1), (83802600,27949154634091,0), (83827895,76881572995163,1), (84054695,69594438390413,1), (84961895,40445899971413,1), (86322695,76125360913538,1),
  (86637600,62322431071591,0), (88338600,3544128363466,1), (89586000,2787916281841,1), (92332895,41820831028913,1), (92559695,34533696424163,0), (92988000,44035848006841,0), (93328200,519280036966,1), (93466895,5385158005163,0),
  (94033895,66569590063913,0), (94689000,64659813869341,0), (94827695,41064618947288,1), (96301895,73100512587038,1), (96843600,27261689105341,1), (97322495,40308406865663,1), (97524000,19630821736216,1), (97662695,29377704958538,1),
  (98456495,3872733841913,1), (98796695,72344300505413,1), (99792000,47129442886216,1), (103080600,23480628697216,0), (103899695,67188309039788,1), (105033695,30752636016038,1), (105235200,65484772503841,0), (106394495,66432096958163,0),
  (107163000,57097693053091,1), (107616600,78477870997216,1), (108775895,69319452178913,1), (109569695,43814481062288,1), (109796495,36527346457538,0), (111043895,75850374702038,0), (112404695,32127567073538,1), (113311895,2979028654538,1),
  (113765495,67807028015663,0), (114420600,2169197305966,1), (116033495,74337950538788,0), (116940695,45189412119788,1), (117167495,37902277515038,0), (117255600,36542473743466,0), (117709200,57922651687591,1), (119548895,40789632735788,0),
  (120204000,56410227524341,0), (120544200,12893659554466,0), (120682895,4353959712038,1), (121111200,19768314841966,1), (121136495,69181959073163,1), (121905000,77034193386841,0), (122043695,40033420654163,0), (122383895,29102718747038,0),
  (123039000,11381235391216,0), (124059600,39636068622841,1), (124651895,35633641270163,0), (125307000,38879856541216,1), (126894600,74009345060341,0), (128482200,29736565008841,1), (129729600,28980352927216,0), (130548695,4972678687913,1),
  (130750200,57235186158841,0), (130977000,28224140845591,0)
])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (54970801318125, 42183125772181, [
  (1020600,45133939349431,1), (3061800,51035566503931,1), (7849895,13713512529158,0), (12952895,46077274344158,1), (18055895,23470234841033,0), (58879895,7526322770408,0), (71442000,28856870907181,0), (74188895,49646806897283,0),
  (79606800,52463379525181,1), (84394895,4432727891033,0), (87771600,21099086825056,0), (89497895,36796489706033,1), (97977600,50607222597556,0), (99703895,46553212017908,1), (108183600,25144557051931,0), (109909895,1339133011658,0),
  (115012895,33702894826658,1), (120430800,5583518660806,0), (128595600,29190027278806,1), (130321895,20852577635408,0), (130636800,35091654433306,0), (135424895,53216339450408,1), (145630895,8002260444158,0), (145945800,24383056773931,1),
  (147987000,30284683928431,1), (150733895,40366022259158,1), (166042895,27515705067908,1), (176248895,37272427379783,1), (186769800,32473997227681,0), (188811000,38375624382181,1), (206866895,11571792997283,0), (210243600,45371908186306,1),
  (212284800,51273535340806,1), (222175895,53692277124158,0), (232381895,8478198117908,0), (237484895,40841959932908,1), (242902800,29856340022056,0), (244944000,35757967176556,0), (253108800,4393674476431,1), (262999895,37748365053533,1),
  (265356000,39803437403431,1), (273520800,8439144703306,1), (280665000,29094839744056,1), (299035800,27238682816431,0), (308926895,54168214797908,1), (311283000,7677644425306,1), (317406600,25382525888806,0), (319132895,8954135791658,1),
  (319447800,31284153043306,1), (321489000,37185780197806,1), (324235895,41317897606658,1), (329338895,18710858103533,1), (331695000,11723114652181,1), (334441895,51074619918533,1), (339544895,28467580415408,0), (344647895,5860540912283,0),
  (349750895,38224302727283,1), (375580800,28666495837681,0), (385471895,44887430159783,0), (390574895,22280390656658,0), (406198800,7249300518931,0), (408240000,13150927673431,0), (410986895,41793835280408,0), (419466600,45609877023181,1),
  (429672600,20147211477556,0), (431713800,26048838632056,0), (436501895,38700240401033,0), (441919800,586173086431,0), (446707895,48456962712908,1), (451810895,25849923209783,0), (482743800,8677113540181,1), (487531895,32513050642283,1),
  (496011600,47037690044431,0), (497737895,42269772954158,1), (502840895,19662733451033,1), (507943895,52026495266033,0), (508258800,27476651653306,0), (510300000,33378278807806,1), (513046895,29419455762908,1), (516423600,51083160271306,1),
  (523252895,39176178074783,1), (526629600,25620494725681,1), (528355895,16569138571658,1), (538561895,26325860883533,0), (540918000,11961083489056,0), (543664895,3718821380408,1), (548767895,36082583195408,0), (549082800,35567592107056,0),
  (556227000,1252485829681,1), (558973895,45839305507283,1), (564391800,24858994447681,1), (574282895,32988988316033,1), (574597800,54367130220181,0), (582762600,23002837520056,0), (586845000,34806091829056,0), (595009800,3441799128931,0),
  (603174600,27048307746931,0), (604900895,7288353933533,0), (615106895,17045076245408,0), (615421800,7487269355806,1), (625312895,26801798557283,1), (632772000,2680298850931,0), (635518895,36558520869158,0), (650827895,23708203677908,1),
  (659307600,24430650541306,1), (661033895,33464925989783,1), (663390000,36233904850306,1), (671554800,4869612150181,0), (673596000,10771239304681,0), (686548895,30371331110408,0), (697069800,23669150263306,0), (717166895,4670696727908,1),
  (717481800,27714620490181,0), (727687800,2251954944556,1), (729729000,8153582099056,0), (737578895,24184141351658,1), (748099800,6297425171431,1), (750141000,12199052325931,0), (752887895,11333824160408,1), (757990895,43697585975408,0),
  (760347000,41707188098431,0), (771573600,19195336130056,1), (773614800,25096963284556,0), (793711895,50360713407908,0), (798814895,27753673904783,0), (804232800,3679767965806,0), (816480000,39089530892806,0), (822603600,1823611038181,0),
  (824329895,24660079025408,0), (829432895,2053039522283,0), (837912600,46085814696931,0), (839638895,11809761834158,1), (854947895,53930245961033,1), (858324600,50131284923806,1), (860365800,1062110760181,0), (862407000,6963737914681,0),
  (865153895,8716166954783,0), (870256895,41079928769783,0), (880462895,50836651081658,0), (895771895,37986333890408,1), (900874895,15379294387283,1), (908334000,29808746254681,0), (916183895,2528977196033,0), (916498800,53415254872681,0),
  (926389895,12285699507908,1), (931492895,44649461322908,0), (936910800,2489923781431,1), (938952000,8391550935931,1), (951904895,9192104628533,1), (957007895,41555866443533,0), (965487600,30141902626306,0), (972316895,28705549252283,0),
  (974673000,1728423503431,1), (980796600,19433304966931,1), (982837800,25334932121431,1), (995085000,5773893730306,0), (1003249800,29380402348306,1), (1011414600,52986910966306,1), (1013140895,12761637181658,1), (1023346895,22518359493533,0),
  (1033552895,32275081805408,0), (1035909000,13864834184056,1), (1038655895,9668042302283,0), (1043758895,42031804117283,0), (1049176800,52225410688306,1), (1051218000,3156236524681,1), (1064170895,6574447422908,0), (1067547600,50369253760681,0),
  (1069273895,38938209237908,1), (1074376895,16331169734783,1), (1081836000,36709842524056,1), (1087959600,54414723987556,1), (1100206800,34853685596431,0), (1102248000,40755312750931,1), (1115200895,387257664158,0), (1137969000,34092185318431,0),
  (1140715895,52264464102908,1), (1145818895,29657424599783,0), (1150921895,7050385096658,1), (1156339800,32236028390806,0), (1158381000,38137655545306,0), (1161127895,16807107408533,0), (1168587000,12674989999681,1), (1174710600,30379871463181,1),
  (1178793000,42183125772181,1)
])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (14012165041875, 10637925531628, [
  (850500,1114506001003,0), (1701000,5603251512253,1), (1726295,12384733247129,1), (1896395,7483508418629,1), (3402000,568577492878,0), (5953500,22648984753,0), (6148895,11062373083004,0), (6489095,1259923426004,1),
  (7654500,9000140007253,1), (9355500,3965465987878,1), (11056500,12942957010378,0), (11592095,8356994031629,0), (12757500,7908282991003,0), (13608000,12397028502253,1), (14143595,4899446813504,0), (14653895,4207937369879,0),
  (14994095,8417652754754,0), (17010000,2327680463503,1), (17205395,750390151754,1), (17860500,6816425974753,0), (18055895,4268596093004,0), (19561500,1781751955378,0), (19586795,2194067762129,1), (22113000,1235823447253,0),
  (24859895,4389913539254,1), (25515000,5178640450378,0), (26365500,9667385961628,1), (27216000,143966431003,1), (27411395,932366321129,1), (28091795,9351797090879,0), (28602095,8660287647254,1), (30303095,1684534487879,0),
  (31153595,5202740429129,1), (31468500,8575528945378,0), (32319000,13064274456628,1), (32854595,12239152311629,1), (33194795,2436702654629,1), (33364895,11547642868004,1), (33705095,1745193211004,1), (35721000,2994926417878,0),
  (37422000,11972417440378,0), (39123000,6937743421003,0), (41869895,4693207154879,0), (43375500,1357140893503,1), (44226000,5845886404753,0), (45076500,10334631916003,1), (45952295,13173296647754,1), (46777500,5299957896628,0),
  (46972895,11790277760504,0), (48478500,265283877253,1), (49329000,4754029388503,0), (49354295,13233955370879,0), (49524395,8332730542379,1), (49864595,12542445927254,0), (51880500,4208100880378,1), (52416095,9084898709129,1),
  (53581500,13185591902878,1), (54432000,3662172372253,0), (55282500,8150917883503,0), (57834000,7604989375378,0), (59560295,13415931540254,1), (60070595,12724422096629,1), (62086500,2024386847878,0), (62937000,6513132359128,1),
  (65173595,5809327660379,0), (67189500,932529831628,0), (67214795,3043289885879,1), (67384895,12154230099254,1), (67725095,2351780442254,1), (68235395,1660270998629,1), (69741000,386601323503,1), (70616795,3103948609004,0),
  (70786895,12214888822379,1), (72292500,13852837857253,0), (73143000,4329418326628,0), (73993500,8818163837878,0), (75889895,5299794386129,0), (77931095,2533756611629,1), (78441395,1842247168004,0), (79947000,12215052332878,0),
  (80992895,12396864991754,1), (81673295,6804130719629,0), (82498500,11669123824753,1), (85925795,10382995384004,0), (86436095,9691485940379,0), (86946395,8999976496754,1), (88452000,1053847277878,1), (88477295,6925448165879,1),
  (89327795,10443654107129,0), (89497895,5542429278629,0), (91003500,507918769753,1), (91198895,12578841161129,1), (91854000,4996664281003,1), (93555000,13974155303503,1), (93750395,9121293943004,0), (94405500,4450735772878,1),
  (94941095,2837050227254,0), (95256000,8939481284128,1), (96957000,3904807264753,0), (98658000,12882298287253,0), (99533795,10625630276504,0), (101745095,2958367673504,1), (102595595,6476573614754,0), (102935795,10686288999629,0),
  (104806895,12821476053629,1), (105147095,3019026396629,0), (105487295,7228741781504,1), (106312500,11244512762878,1), (107188295,252988622129,1), (108864000,10698584254753,1), (109714500,1175164724128,1), (112266000,629236216003,1),
  (112801595,6658549784129,1), (117904595,13755620389754,1), (118414895,13064110946129,0), (118755095,3261661289129,1), (120456095,10298073171629,0), (120771000,3480196202878,0), (120796295,495623514629,0), (120966395,9606563728004,1),
  (123007595,6840525953504,0), (125023500,11911758717253,0), (125874000,2388339186628,0), (126724500,6877084697878,1), (127575000,11365830209128,0), (129276000,6331156189753,0), (130126500,10819901701003,0), (130977000,1296482170378,1),
  (131002295,677599684004,1), (131512595,13998255282254,1), (131827500,5785227681628,0), (132022895,13306745838629,0), (133723895,6330992679254,1), (134574395,9849198620504,1), (136275395,2873445461129,0), (136615595,7083160846004,1),
  (140017595,7143819569129,1), (141718595,168066409754,1), (142033500,3601513649128,0), (142058795,4377781794629,0), (142228895,13488722008004,1), (144780395,10031174789879,0), (145435500,7544330652253,0), (147136500,2509656632878,1),
  (147987000,6998402144128,0), (148837500,11487147655378,1), (150538500,6452473636003,1), (151389000,10941219147253,1), (152239500,1417799616628,0), (153940500,10395290639128,0), (155326595,410701302254,0), (157342500,325942600378,0),
  (157878095,10965319126004,1), (158218295,1162869469004,1), (158388395,10273809682379,0), (160769795,11717487292754,0), (160939895,6816262464254,0), (162445500,13246250626003,1), (162981095,4050224689754,1), (166383095,4110883412879,0),
  (166698000,7665648098503,1), (167548500,12154393609753,1), (169249500,7119719590378,1), (170950500,2085045571003,0), (170975795,11899463462129,0), (171486095,11207954018504,0), (171801000,6573791082253,0), (171996395,10516444574879,1),
  (174037595,7750406800379,1), (174547895,7058897356754,1), (177754500,9970679577253,0), (179140595,835312364129,0), (180306000,9424751069128,0), (182007000,4390077049753,0), (182857500,8878822561003,1), (184583795,12142098354629,1),
  (187110000,3298220033503,1), (187960500,7786965544753,1), (190197095,4535494474754,1), (191362500,11729782547878,1), (192748595,1077947256629,0), (193063500,6695108528503,1), (193088795,5287662641504,0), (195615000,6149180020378,0),
  (196465500,10637925531628,0)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (14012165041875, 9570254606309, [
  (195395,2922897361537,0), (1896395,3893436931537,0), (3912300,8939403885809,0), (6123600,1272141282809,0), (6148895,6319785856537,0), (6804000,9691572052559,1), (9355500,6234024834434,0), (9550895,8260864996537,0),
  (10401395,8746134781537,0), (11251895,9231404566537,1), (12952895,10201944136537,0), (13803395,10687213921537,1), (14653895,11172483706537,1), (14968800,12639585996434,0), (15309000,2837136339434,1), (17205395,12628293061537,1),
  (17520300,9182038778309,1), (18055895,13113562846537,1), (18906395,13598832631537,1), (19756895,71937374662,0), (22283100,12069393999059,1), (23814000,9994865668184,1), (24834600,8611846780934,1), (24859895,2983556084662,1),
  (26560895,3954095654662,1), (27411395,4439365439662,0), (27726300,9364014947684,0), (28917000,3079771231934,1), (29112395,5409905009662,0), (30813395,6380444579662,0), (31468500,13634389055684,0), (32514395,7350984149662,1),
  (32829300,2448920511434,0), (34215395,8321523719662,0), (35040600,8793822950309,1), (35065895,8806793504662,1), (35380800,13003538335184,1), (36231300,2509579234559,1), (36766895,9777333074662,1), (40168895,11718412214662,0),
  (43570895,13659491354662,1), (48648600,9036457842809,1), (49329000,3443723570684,1), (49839300,2752214127059,1), (50179500,6961929511934,1), (50374895,3529484592787,1), (51540300,9788626009559,0), (52075895,4500024162787,1),
  (52390800,13306831950809,0), (52731000,3504382293809,0), (52926395,4985293947787,1), (54091800,6331078791434,1), (54942300,9849284732684,1), (55477895,6441103302787,0), (56328395,6926373087787,0), (57153600,2182022129684,0),
  (57178895,7411642872787,1), (57834000,10601452899434,0), (59730395,8867452227787,1), (60385500,7143905681309,1), (61431395,9837991797787,1), (62256600,9279092735309,1), (62937000,3686358463184,0), (63132395,10808531367787,1),
  (67384895,13234880292787,1), (68235395,13720150077787,1), (68890500,289469968184,1), (70786895,1163794390912,0), (71101800,6634372407059,0), (71442000,10844087791934,1), (71637395,1649064175912,0), (72487895,2134333960912,0),
  (73143000,3868334632559,1), (73653300,3176825188934,1), (75694500,410787414434,1), (77590895,5045952670912,0), (78441395,5531222455912,0), (80117100,13100592292184,1), (80992895,6987031810912,0), (81307800,6816348576434,0),
  (84394895,8928110950912,1), (85245395,9413380735912,1), (86095895,9898650520912,1), (86410800,13913419182059,0), (86751000,4110969525059,0), (88622100,6246156579059,0), (88962300,10455871963934,0), (90348395,12324999445912,0),
  (93725100,13343227184684,0), (95451395,1224453114037,1), (98002895,2680262469037,1), (99168300,10637848133309,1), (100359000,4353604417559,0), (102910500,896057199434,1), (106482600,10067656135934,1), (107358395,8018230104037,0),
  (107673300,3783412420184,0), (108208895,8503499889037,1), (109059395,8988769674037,0), (109884600,10128314859059,0), (113967000,4596239310059,0), (115012895,12385658169037,1), (115668000,11632651192559,0), (116178300,10941141748934,1),
  (116518500,1138692091934,1), (116713895,13356197739037,0), (118219500,8175103974434,0), (120090600,10310291028434,1), (120966395,1770381622162,0), (121816895,2255651407162,1), (122982300,11062459195184,0), (123832800,568500094559,1),
  (124173000,4778215479434,0), (124368395,3711460762162,0), (126384300,11123117918309,0), (126724500,1320668261309,1), (127745100,13949814415934,1), (127770395,5652539902162,0), (128620895,6137809687162,1), (131147100,14010473139059,0),
  (132022895,8078888827162,0), (133723895,9049428397162,0), (134038800,750476263934,0), (135424895,10019967967162,1), (137976395,11475777322162,1), (139141800,7847546869559,0), (139677395,12446316892162,0), (139992300,11365752810809,0),
  (140332500,1563303153809,1), (141378395,13416856462162,0), (141693300,4389999651434,1), (142203600,3698490207809,1), (142884000,12117920977559,1), (143079395,375230990287,1), (143929895,860500775287,1), (144244800,932452433309,0),
  (144780395,1345770560287,1), (145630895,1831040345287,1), (146456100,7277354872184,1), (149007600,3819807654059,1), (149032895,3772119485287,0), (149858100,7338013595309,0), (151584395,5227928840287,0), (152749800,8090181762059,0),
  (153940500,1805938046309,1), (154135895,6683738195287,0), (155836895,7654277765287,1), (156492000,12360555870059,0), (157537895,8624817335287,1), (157852800,1175087325809,0), (159238895,9595356905287,0), (160064100,7519989764684,0),
  (161254800,1235746048934,0), (162955800,8272157931434,1), (163466100,7580648487809,1), (163491395,12021705830287,0), (166017600,4123101269684,1), (167718600,11159513152184,0), (169444895,1406429283412,1), (170295395,1891699068412,0),
  (174547895,4318047993412,1), (175398395,4803317778412,1), (176248895,5288587563412,1), (176563800,8514792823934,1), (177949895,6259127133412,1), (179115300,5057245605809,0), (179650895,7229666703412,1), (180306000,12785166931934,1),
  (180501395,7714936488412,1), (181326600,11402148044684,1), (181351895,8200206273412,1), (183052895,9170745843412,1), (184218300,12154316211434,0), (184558500,2351866554434,0), (186454895,11111824983412,1), (187620300,12214974934559,1),
  (189006395,12567634338412,1), (191532600,11584124214059,1), (192723300,5299880498309,1), (193063500,9509595883184,0), (193258895,981818221537,1), (195274800,1842333280184,0), (195615000,6052048665059,0), (195810395,2437627576537,0),
  (196465500,9570254606309,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (126109485376875, 39158156287142, [
  (7654500,90475436050892,0), (18055895,36675613475356,1), (38272500,43525584352142,0), (45612095,96946120772356,1), (45927000,94842864115892,0), (50204795,22918215070606,0), (61236000,71367938266517,1), (76545000,47893012417142,0),
  (91539095,113323976016106,0), (91854000,24418086567767,0), (107163000,943160718392,0), (119095295,47484997936231,1), (122472000,103577720245892,0), (137466095,3592345882981,0), (160429595,11781273504856,0), (168399000,33152942697767,0),
  (178800395,93998106828481,1), (183708000,9678016848392,1), (199017000,112312576375892,1), (201763895,102187034450356,1), (229320095,36348056370481,0), (237289500,116680004440892,0), (244944000,41887798827767,0), (260253000,18412872978392,1),
  (275247095,52725911614231,0), (275562000,121047432505892,0), (279839795,104807491289356,0), (298210595,60914839236106,0), (302803295,112996418911231,0), (306180000,74097580807142,1), (321174095,69103766857981,1), (321489000,50622654957767,1),
  (339544895,25211114804731,0), (348730295,3264788778106,0), (352107000,3672803259017,1), (359761500,54990083022767,0), (362508395,33400042426606,1), (382725000,82832436937142,0), (390064595,93670549723606,0), (394657295,19642644021856,0),
  (398034000,59357511087767,1), (420997500,87199865002142,1), (436306500,63724939152767,0), (451615500,40250013303392,1), (458955095,118237332589231,1), (463547795,44209426887481,1), (481918595,316774834231,0), (482233500,119409646981517,0),
  (486511295,52398354509356,0), (489888000,44617441368392,0), (497542500,95934721132142,1), (505197000,21142515519017,1), (520506000,123777075046517,0), (546216395,98911463401606,1), (555401795,76965137374981,1), (558778500,2035017734642,1),
  (569179895,107100391023481,1), (573772595,33072485321731,1), (574087500,104669577262142,0), (589396500,81194651412767,1), (601328795,93342992618731,1), (604705500,57719725563392,1), (615106895,123478246267231,0), (619699595,49450340565481,0),
  (620014500,34244799714017,1), (642978000,62087153628392,0), (647255795,109720847862481,1), (650632500,113404433392142,0), (665626595,65828195809231,0), (681250500,66454581693392,1), (683997395,21935543755981,0), (688590095,74017123431106,0),
  (704214000,94296935607767,1), (727177500,122139289522142,1), (729924395,38313398999731,1), (734517095,90394978674856,1), (765450000,397232210267,0), (775851395,54691254243481,1), (798814895,62880181865356,0), (803407595,114961761540481,1),
  (811377000,56081940039017,0), (819031500,107399219802767,1), (826371095,123150689162356,1), (826686000,32607014189642,1), (841995000,9132088340267,0), (895576500,116134075932767,1), (903231000,41341870319642,1), (910885500,92659150083392,1),
  (926194500,69184224234017,1), (936595895,112013747596606,1), (941188595,37985841894856,0), (949158000,97026578148392,0), (959559395,120202675218481,1), (964467000,73551652299017,0), (972121500,124868932062767,1), (982522895,2282117463481,1),
  (987115595,54363697138606,0), (995085000,26601800600267,0), (1033042595,70741552382356,0), (1037635295,122823132057481,0), (1041012000,82286508429017,1), (1048666500,7494302815892,0), (1063975500,110128862343392,1), (1074376895,35037827950981,1),
  (1078969595,87119407626106,1), (1083562295,13091501924356,0), (1094593500,63179010644642,1), (1097340395,43226755572856,0), (1106525795,21280429546231,1), (1120303895,51415683194731,1), (1124896595,103497262869856,0), (1129489295,29469357168106,0),
  (1132866000,67546438709642,0), (1148175000,44071512860267,1), (1152452795,37658284789981,1), (1166230895,67793538438481,1), (1193787095,1954560358606,0), (1198379795,54036140033731,1), (1212157895,84171393682231,1), (1216750595,10143487980481,1),
  (1217065500,1489089226517,0), (1232374500,104123648754017,1), (1235121395,92360321304106,1), (1239714095,18332415602356,1), (1240029000,29331443140892,1), (1247683500,80648722904642,0), (1255338000,5856517291517,0), (1258084895,100549248925981,0),
  (1285641095,34710270846106,1), (1290233795,86791850521231,1), (1293610500,10223945356517,1), (1308604595,42899198467981,0), (1354531595,59277053711731,1), (1372902395,15384401658481,0), (1385464500,121593361014017,1), (1400458595,75654908955481,1),
  (1400773500,98118435164642,0), (1423422095,83843836577356,1), (1423737000,125960789079017,0), (1439046000,102485863229642,0), (1446385595,92032764199231,1), (1450978295,18004858497481,0), (1454355000,79010937380267,1), (1462009500,4218731767142,1),
  (1484973000,32061085681517,1), (1487719895,56329039767856,0), (1492312595,108410619442981,1), (1496905295,34382713741231,0), (1507936500,59903439595892,1), (1530900000,87745793510267,1), (1533646895,72706895011606,0), (1538554500,12953587897142,1),
  (1546209000,64270867660892,1), (1565795795,58949496606856,1), (1569172500,92113221575267,1), (1576827000,17321015962142,0), (1579573895,89084750255356,0), (1584166595,15056844553606,0), (1592136000,119955575489642,0), (1615099500,21688444027142,0),
  (1625500895,105462605499106,1), (1648464395,113651533120981,0), (1668681000,2580946242767,0), (1671427895,121840460742856,1), (1680613295,99894134716231,1), (1683990000,105215505770267,1), (1694391395,3919902987856,0), (1698984095,56001482662981,0),
  (1714608000,58265654071517,0), (1722262500,109582933835267,0), (1726540295,116271989959981,1), (1729917000,34790728222142,1), (1737571500,86108007985892,0), (1744911095,72379337906731,1), (1745226000,11315802372767,0), (1760535000,113950361900267,0),
  (1767874595,80568265528606,0), (1768189500,39158156287142,1)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (126109485376875, 105088067581429, [
  (2746895,55863612569822,0), (10401395,17102688492947,1), (18055895,104451249792947,1), (27556200,64470986576929,0), (32148900,15664977950554,1), (73483200,80848841820679,1), (101039400,40231760816179,0), (119410200,97226697064429,1),
  (142058795,81849809556572,0), (142373700,105415624686304,1), (143589695,48875727665822,0), (160744500,36301075557679,1), (163491395,124650604593572,1), (166553195,58702440812072,0), (183708000,44490003179554,0), (211264200,3872922175054,1),
  (218603795,72569024918447,0), (226258295,33808100841572,0), (240036395,115369819955447,0), (243098195,49421656173947,0), (257191200,20250777418804,1), (261783900,97554254169304,0), (280154700,28439705040679,0), (284747400,105743181791179,1),
  (289025195,69075082466447,0), (302803295,24527316203447,1), (303118200,36628632662554,0), (304334195,117662719689572,0), (308926895,18740474017322,0), (310457795,111875877503447,0), (321489000,93623568910804,1), (324235895,67328111240447,0),
  (330674400,122121037034929,0), (344452500,101812496532679,1), (370162895,86981537532947,0), (372008700,61195415528179,1), (376601400,12389406901804,1), (377817395,48220613456072,0), (387002795,102595092865322,1), (440899200,85762198393804,0),
  (442115195,50513513190197,0), (445491900,36956189767429,0), (454362395,38939828817947,1), (463862700,93951126015679,1), (468455400,45145117389304,0), (471202295,54553384150322,1), (528160500,41214432130804,0), (537345900,69711900254929,1),
  (538561895,117007605479822,1), (540092795,84033523589072,1), (551124000,49403359752679,1), (553870895,39485757326072,0), (555716700,597351126304,0), (583272900,86089755498679,1), (595205195,31951943913947,1), (597051000,65781214996429,1),
  (599797895,59139183618572,0), (601328795,26165101727822,1), (601643700,16975206370054,0), (608983295,113513663027822,1), (610514195,80539581137072,1), (615106895,107726820841697,0), (629199900,102467610742429,1), (647570700,33353061613804,0),
  (665941500,90347997862054,0), (670534200,41541989235679,0), (676342895,49858398980447,0), (687059195,71258796498947,1), (691651895,98446036203572,1), (699306395,59685112126697,0), (708491795,114059591535947,1), (711868500,106725853105804,0),
  (716461200,57919844479429,0), (754418795,7603532451572,0), (755949695,100738935937697,1), (757795500,123103708349554,1), (763604195,61978011860822,0), (771258695,23217087783947,1), (775851395,50404327488572,0), (780759000,5183150594554,0),
  (785351700,82486627345054,0), (808315200,90675554966929,1), (830963795,124432233190322,1), (838618295,85671309113447,1), (847803695,13936303145822,1), (852396395,41123542850447,0), (861581795,95498022259697,0), (905977895,22016045066072,0),
  (907508795,115151448552197,1), (916694195,43416442584572,1), (918540000,54316716325804,1), (923132700,5510707699429,0), (924348695,4655518507697,1), (930472295,124978161698447,0), (936595895,119191319512322,1), (941503500,62505643947679,0),
  (964467000,70694571569554,0), (969059700,21888562943179,0), (984053795,105870663914072,0), (991708295,67109739837197,1), (997831895,61322897651072,1), (1013140895,109910534874197,1), (1014986700,38266418186929,0), (1019579400,115569894937429,0),
  (1056321000,103450282057054,0), (1060913700,54644273430679,0), (1065506400,5838264804304,0), (1077438695,112203434608322,1), (1079284500,111639209678929,1), (1088469900,14027192426179,0), (1091216795,67655668345322,0), (1102248000,119828137300804,1),
  (1106840700,71022128674429,1), (1111433400,22216120048054,0), (1134396900,30405047669929,1), (1138674695,54335012747072,0), (1144798295,48548170560947,1), (1148175000,10096507167679,1), (1152452795,9787246484072,0), (1175731200,95588911540054,0),
  (1180323900,46782902913679,1), (1194102000,26474362411429,1), (1198694700,103777839161929,1), (1213688795,78028309999697,1), (1215219695,45054228108947,0), (1217065500,34663290033304,0), (1221658200,111966766783804,1), (1227466895,33480543736697,0),
  (1228997795,506461845947,1), (1240029000,42852217655179,1), (1245837695,16120017178322,1), (1267585200,2235136650679,0), (1272177900,79538613401179,0), (1288702895,101721607252322,1), (1290548700,10424064272554,1), (1305542795,117335162584697,0),
  (1313197295,78574238507822,1), (1319320895,72787396321697,0), (1336475700,26801919516304,1), (1354846500,83796855764554,1), (1365247895,92440822614197,0), (1368309695,26492658832697,0), (1374433295,20705816646572,1), (1382402700,43179774760054,0),
  (1389742295,69293453869697,0), (1397396795,30532529792822,1), (1398927695,123667933278947,1), (1405366200,51368702381929,0), (1428329700,59557630003804,0), (1432922400,10751621377429,1), (1457101895,5638189822322,0), (1464756395,92986751122322,0),
  (1466287295,60012669231572,0), (1469664000,124741493873929,0), (1473941795,21251745154697,0), (1474256700,75935485247554,0), (1478849400,27129476621179,0), (1515591000,15009863740804,1), (1518337895,73879253337947,0), (1535177795,89492808670322,1),
  (1536708695,56518726779572,1), (1547739900,51696259486804,1), (1548955895,44945042407322,0), (1550486795,11970960516572,0), (1561518000,31387718984554,0), (1566110700,108691195735054,1), (1594882895,64598468699822,1), (1596413795,31624386809072,1),
  (1607445000,47765574228304,0), (1620908195,8477018064572,0), (1625500895,35664257769197,1), (1627031795,2690175878447,1), (1630408500,55954501850179,0), (1653372000,64143429472054,1), (1662557400,92640897596179,0), (1672958795,22343602170947,1),
  (1676335500,72332357093929,1), (1680928200,23526348467554,1), (1686736895,103905321284822,1), (1695922295,32170315317197,1), (1697453195,125305718803322,0), (1708484400,109018752839929,1), (1726855200,39904203711304,1), (1749503795,13062817532822,1),
  (1749818700,48093131333179,1), (1751034695,106198221018947,1), (1768189500,105088067581429,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 262836129439, [
  (195395,2245655500502,1), (4082400,2247776192314,1), (7654500,346825130689,0), (10911695,2774786208377,1), (12757500,402817798189,1), (17350200,3040072437439,1), (18055895,2049681164252,0), (22453200,3096065104939,0),
  (25004700,3124061438689,0), (25515000,542799466939,1), (30107700,3180054106189,1), (35916395,1853706828002,0), (44906400,2695717532314,0), (47968200,142451894314,0), (50204795,403496739752,1), (53776895,1657732491752,0),
  (63787500,962744473189,1), (68065295,207522403502,1), (68380200,366422564314,1), (70421400,2975680869814,0), (73483200,422415231814,1), (78586200,478407899314,1), (81137700,506404233064,0), (82353695,1990888863377,0),
  (83178900,3115662538564,0), (88281900,3171655206064,0), (89497895,1265783819252,1), (94405500,1298700478189,0), (98998200,702378569314,1), (100214195,1794914527127,1), (102060000,1382689479439,0), (103786295,3049150279127,0),
  (107358395,1069809483002,1), (111755700,842360238064,0), (118074695,1598940190877,1), (121646795,2853175942877,1), (121961700,954345573064,0), (124513200,982341906814,1), (125218895,873835146752,0), (129616200,1038334574314,1),
  (139507295,2657201606627,1), (142884000,1830630819439,1), (143079395,677860810502,0), (152069400,637987001689,0), (155641500,1970612488189,0), (157367795,2461227270377,1), (163296000,2054601489439,0), (164826900,777968670439,1),
  (168399000,2110594156939,1), (171656195,1011017182127,0), (175228295,2265252934127,0), (177584400,917950339189,0), (178094700,1570264915564,0), (181156500,2250575825689,1), (182687400,973943006689,0), (187790400,1029935674189,0),
  (188811000,2334564826939,0), (190852200,1710246584314,0), (193088795,2069278597877,1), (193914000,2390557494439,1), (195444900,1113924675439,0), (196660895,89937801752,1), (201568500,2474546495689,0), (208712700,1906220920564,0),
  (214521395,3127540013627,1), (228809795,1677329925377,1), (234227700,2186184258064,1), (238820400,1589862349189,1), (241882200,2270173259314,0), (243098195,227119837127,0), (246670295,1481355589127,0), (246985200,2326165926814,0),
  (250242395,2735591341127,0), (259742700,2466147595564,1), (264530795,1285381252877,1), (267907500,3202451173189,0), (278819195,3068747712752,1), (280665000,108856293814,0), (282391295,1089406916627,0), (288319500,192845295064,1),
  (290360700,2802103600564,0), (293422500,248837962564,0), (298015200,2886092601814,1), (303823895,2147668332377,0), (312813900,2401756027939,1), (314540195,2676799040252,1), (315875700,3082066938064,0), (321684395,1951693996127,0),
  (324040500,584793967564,0), (325571400,2541737696689,0), (329143500,640786635064,1), (332400695,2480824704002,0), (341390700,128453727439,1), (341901000,780768303814,0), (343431900,2737712032939,1), (346493700,184446394939,0),
  (350261195,2284850367752,0), (351596700,240439062439,1), (353833295,305509571627,1), (356189400,2877693701689,0), (357405395,1559745323627,0), (368121695,2088876031502,1), (375265895,1363770987377,0), (385276500,1256705977564,0),
  (385982195,1892901695252,0), (389554295,3147137447252,0), (393126395,1167796651127,0), (394972200,716376736189,0), (397523700,744373069939,1), (399564900,120054827314,0), (402626700,800365737439,0), (403842695,1696927359002,0),
  (407219400,204043828564,0), (407414795,2951163111002,1), (410986895,971822314877,1), (419976900,344025497314,0), (420487200,996340073689,1), (421703195,1500953022752,1), (423549000,1676650983814,0), (425275295,2755188774752,0),
  (428652000,1732643651314,1), (428847395,775847978627,0), (436306500,1816632652564,0), (441409500,1872625320064,1), (443135795,2559214438502,1), (450594900,679981502314,0), (458759700,1416285079939,0), (460800900,791966837314,1),
  (460996295,2363240102252,0), (461821500,2096595990064,1), (463352400,819963171064,1), (464568395,383899306127,1), (484785000,2348562993814,0), (493145195,717055677752,0), (496717295,1971291429752,1), (500289395,3225527181752,1),
  (502135200,1892222753689,0), (502645500,2544537330064,1), (506727900,1295900844814,1), (507238200,1948215421189,1), (511830900,1351893512314,1), (514577795,1775317093502,1), (514892700,2032204422439,0), (515403000,2684518998814,0),
  (517954500,2712515332564,1), (518149895,3029552845502,0), (527650200,2172186091189,1), (528866195,325107005252,0), (532438295,1579342757252,1), (536010395,2833578509252,1), (545510700,2368160427439,1), (546726695,129132669002,1),
  (548572500,3048471337564,1), (550298795,1383368421002,1), (561330000,3188453006314,1), (564587195,3166734880877,0), (568159295,1187394084752,1), (568474200,2620127431189,0), (571731395,2441629836752,0), (580721400,2107794523564,0),
  (582447695,2970760544627,0), (589396500,262836129439,1)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 2912395136911, [
  (6829295,2439991944548,1), (9380795,3083907620798,1), (11932295,494246748923,0), (14288400,1893328588411,1), (17860500,1638561951286,1), (18055895,2039644371923,1), (19586795,2425993777673,1), (22138295,3069909453923,0),
  (23158895,93899176298,1), (25004700,1129028677036,0), (30813395,2025646205048,0), (32148900,619495402786,0), (33875195,2798345016548,0), (35721000,364728765661,1), (38978195,852599820923,0), (42865200,3088772039536,0),
  (43570895,2011648038173,1), (46122395,2655563714423,1), (56838695,2126433006548,0), (60725700,1814938853911,1), (62962295,438254081423,1), (68065295,1726085433923,0), (70616795,2370001110173,0), (73168295,3013916786423,0),
  (78271295,1068171590798,1), (78586200,541105668286,1), (89302500,3010382305036,0), (92049395,1311739694423,0), (97662695,2728354182173,1), (103590900,1991315756536,0), (104806895,1297741527548,1), (107163000,1736549119411,0),
  (110420195,2714356015298,0), (113992295,382261413923,0), (114307200,1227015845161,1), (116543795,1026177090173,1), (121451400,717482570911,0), (121646795,2314008442673,0), (124198295,2957924118923,1), (125023500,462715933786,0),
  (126749795,368263247048,0), (132167700,3186759207661,1), (142884000,2422459296286,0), (150028200,1912926022036,0), (153285395,597833183798,0), (157172400,1403392747786,1), (164001695,68702475923,1), (167888700,639092836411,1),
  (175228295,2901931451423,1), (176759195,54704309048,1), (178605000,3108369473161,1), (180331295,956186255798,0), (182882795,1600101932048,1), (185749200,2598836198911,1), (190537295,298272412673,1), (192893400,2089302924661,1),
  (195640295,1586103765173,1), (196465500,1834536287536,1), (196660895,1843670035673,0), (199212395,2487585711923,0), (203609700,1325003013286,1), (210753900,815469739036,1), (219624395,1171758025673,1), (221470200,51169827661,0),
  (230340695,642627317798,1), (231361295,900193588298,0), (232186500,2520446464411,0), (233912795,1544109264548,0), (236464295,2188024940798,0), (250047000,1246613278786,1), (257191200,737080004536,1), (260448395,1773679201298,0),
  (265551395,3061510553798,0), (275051700,2696823367036,0), (283922195,1230550326548,0), (285768000,1932523455661,1), (292597295,186287077673,0), (292912200,1422990181411,1), (294128195,572636483423,1), (300056400,913456907161,1),
  (303628500,658690270036,0), (315560795,2747951615798,0), (317916900,2873200269661,1), (319132895,415857014423,0), (326787395,2347604043173,0), (329338895,2991519719423,0), (331890395,401858847548,0), (335777400,1599367084036,0),
  (337503695,1818473335298,0), (346493700,835067172661,0), (350261195,1804475168423,1), (357210000,70767261286,1), (364354200,2794810535161,0), (366590795,2691958948298,0), (369142295,102298076423,0), (371498400,2285277260911,1),
  (372714395,1003780023173,1), (375070500,2030510623786,1), (380368895,2935527051923,1), (385471895,989781856298,0), (389358900,1011444075286,0), (390574895,2277613208798,1), (392931000,756677438161,0), (398229395,975783689423,0),
  (400075200,247144163911,0), (401291195,1748482500923,0), (410791500,2716420800661,0), (411497195,1090568657798,0), (422723795,690221085173,0), (425079900,1697354252161,0), (433950395,289873512548,1), (435796200,933054340786,0),
  (436501895,933789188798,1), (439053395,1577704865048,0), (442940400,423521066536,1), (444156395,2865536217548,1), (444666695,2994319352798,1), (453656700,2892797703286,0), (454872695,2336405509673,1), (459465395,261877178798,0),
  (459975695,390660314048,1), (460800900,2383264429036,1), (464373000,2128497791911,1), (467630195,2322407342798,1), (473753795,634228417673,1), (476305295,1278144093923,1), (482233500,854664606286,0), (489062795,1264145927048,0),
  (489377700,345131332036,0), (491614295,1908061603298,1), (492634895,2165627873798,1), (494165795,2551977279548,0), (497737895,219882678173,1), (500094000,2814407968786,1), (500289395,863798354423,0), (505392395,2151629706923,0),
  (513557195,978583322798,0), (517954500,1540574783161,0), (518149895,2137631540048,1), (518660195,2266414675298,0), (525098700,1031041508911,0), (526314695,964585155923,0), (527335295,1222151426423,0), (532242900,521508234661,1),
  (542959200,2990784871411,1), (545195795,2495984612048,0), (547747295,3139900288298,1), (550103400,2481251597161,1), (550298795,550239416423,0), (552850295,1194155092673,0), (553675500,2226484960036,1), (553870895,1451721363173,1),
  (560819700,1716951685786,0), (562035695,278674979048,0), (564587195,922590655298,1), (567963900,1207418411536,0), (571536000,952651774411,1), (572241695,2854337684048,0), (574282895,135893676923,1), (574793195,264676812173,0),
  (585824400,3167161774036,1), (589396500,2912395136911,0)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (1077858849375, 297307852309, [
  (365495,549998919662,1), (3231900,299174274559,1), (3597395,1040867971412,0), (3937595,922350158537,0), (4447895,205644014537,1), (4788095,87126201662,0), (8164800,585670089934,1), (8700395,340959627662,0),
  (9865800,870299483059,0), (11251895,1068864305162,0), (11592095,950346492287,0), (11736900,644462390809,0), (13973495,120721802162,0), (14118300,1042943541184,0), (16354895,368955961412,0), (18055895,854225746412,1),
  (18370800,137728749934,1), (22648595,871023546662,0), (22793400,877765172059,0), (24349595,278434482287,0), (25200095,521069374787,1), (26195400,369165108934,0), (28066500,143328016684,1), (29112395,774902800787,0),
  (29452595,656384987912,1), (30447900,541809167059,0), (31833995,904619147162,0), (32684495,69395190287,0), (32999400,429823832059,0), (33534995,312030082787,1), (34215395,74994457037,0), (35550900,317838497059,0),
  (35916395,560264242037,0), (37251900,602467890184,0), (38952900,887097283309,0), (39123000,376630797934,0), (42720395,345625683287,0), (43885800,95734249309,0), (44055900,663126613309,1), (44591495,232707137162,1),
  (45076500,833904249184,0), (46972895,480941296412,0), (48308400,835770671434,1), (49329000,1006548307309,0), (50544995,853292535287,0), (51880500,894562972309,0), (52560900,1008414729559,0), (53096495,503338363412,0),
  (53581500,101333516059,0), (54261900,215185273309,0), (54432000,782577637309,1), (54627395,508937630162,1), (58199495,881288869037,0), (58514400,387829331434,0), (59049995,46064912162,0), (60921095,1011005215412,1),
  (61771595,175781258537,1), (62086500,446621632309,0), (62937000,50006904184,1), (63447300,674325146809,1), (64152995,424015417787,0), (64638000,334636297309,1), (65318400,448488054559,0), (65683895,429614684537,1),
  (65853995,909285202787,1), (67384895,914884469537,0), (67699800,846969204934,0), (70106495,1044600815912,1), (70591500,791909748559,0), (70956995,209376859037,0), (71271900,905761505809,1), (71952300,1019613263059,1),
  (73678595,339093205412,1), (74188895,700245910787,0), (75379595,824362990412,1), (76059995,587327364662,0), (76910495,829962257162,1), (78441395,835561523912,1), (79632095,959678603537,0), (79776900,173190772684,1),
  (79947000,740583136684,0), (80457300,287042529934,1), (81648000,1025212529809,1), (82158300,571671923059,1), (83349000,231983073559,1), (84564995,857958590912,1), (86580900,233849495809,0), (87286595,987674937287,1),
  (88452000,8012403559,1), (88817495,993274204037,1), (90153000,292641796684,1), (90833400,406493553934,1), (92049395,406284406412,1), (92534400,691122947059,1), (93750395,891554191412,0), (94090595,773036378537,0),
  (94941095,1015671271037,1), (95085900,579137612059,0), (98658000,637929912934,1), (99168300,184389306184,1), (100018800,865633427434,0), (101574995,321362194037,0), (103275995,806631979037,0), (103420800,357033364309,0),
  (104126495,1049266871537,0), (104271300,1038277485559,0), (105147095,693713432912,0), (105291900,131196272059,1), (107163000,983218029184,1), (111610895,597592687037,0), (112095900,191854995184,0), (114477300,590336145559,0),
  (116713895,975543192662,1), (117028800,478350810559,1), (118755095,264436315412,1), (118899900,252513718309,0), (119265395,625589020787,1), (120285995,270035582162,1), (121136495,512670474662,0), (121986995,755305367162,1),
  (122301900,821772504559,1), (122837495,997940259662,1), (123152400,425157776434,0), (124173000,595935412309,1), (124853400,709787169559,0), (125218895,168315569537,1), (126554400,994416562684,1), (128425500,768579470434,0),
  (129471395,303631182662,1), (131512595,670383154787,0), (132022895,1031535860162,1), (133213595,77794090412,0), (133358400,1055075285809,1), (134038800,91068193684,1), (135229500,829238193559,1), (136615595,1048333660412,0),
  (139992300,548341644934,1), (140162400,37875159559,1), (140697995,703978755287,0), (141183000,208652795434,0), (143564400,607133945809,1), (143929895,116988957662,1), (144414900,210519217684,1), (145120595,241106037287,0),
  (147501995,489340196537,1), (147816900,779778003934,0), (148352495,731975089037,0), (149883395,737574355787,0), (151074095,861691435412,0), (153940500,726584969809,1), (154791000,329970241684,0), (156492000,614599634809,1),
  (158558495,410017250912,1), (158873400,1013080785184,1), (159043500,502614299809,1), (159408995,652652143412,1), (160259495,895287035912,1), (161109995,60063079037,0), (161424900,901095450184,0), (161790395,900886302662,1),
  (163491395,308297238287,1), (165362495,195378692162,1), (168058800,394361809309,0), (169249500,54672959809,0), (169444895,928882636412,1), (170610300,282376474309,1), (170950500,339302352934,0), (171801000,1020546474184,1),
  (174862800,455020532434,0), (175883400,625798168309,1), (177269495,358690639037,0), (177754500,399961076059,1), (178119995,601325531537,0), (178434900,513812833309,1), (178970495,843960424037,0), (179115300,627664590559,0),
  (180135900,798442226434,1), (180306000,287975741059,0), (181351895,14335733912,1), (182007000,572605134184,1), (182202395,256970626412,1), (182517300,119064527434,1), (182542595,138452813537,0), (187305395,634921132037,1),
  (187620300,972952706809,0), (187960500,1029878585434,1), (190197095,166449147287,1), (191727995,172048414037,0), (192408395,1012871637662,1), (192578495,414683306537,0), (193573800,352367308684,0), (194449595,301764760412,1),
  (194959895,662917465787,0), (196465500,297307852309,1)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1077858849375, 471124920458, [
  (3767495,924681766069,1), (4592700,272350950833,1), (4617995,66127531069,1), (4958195,584992916569,1), (6293700,757620735833,1), (7144200,1000255628333,0), (7509695,165047910319,0), (8360195,384352524694,1),
  (9210695,603657139069,0), (10061195,822961753444,1), (11056500,391801974833,1), (11396700,57712392083,1), (13778100,952661860958,1), (14628600,117437904083,0), (15164195,1060930590319,1), (15479100,360072796583,0),
  (16159500,769752480458,1), (17715695,640985584069,1), (17860500,177163416083,0), (18055895,81992120194,1), (18566195,860290198444,0), (19416695,1735963444,0), (21117695,440345192194,0), (21457895,959210577694,1),
  (22308395,100656342694,0), (24664500,1040383706708,0), (26535600,280749850958,0), (26560895,119320565194,1), (27411395,338625179569,1), (28917000,97840470458,0), (29112395,777234408319,1), (30813395,137984787694,1),
  (31833995,616722094819,0), (32489100,901335249083,1), (35040600,551381077208,1), (35065895,156649010194,0), (36571500,125836804208,1), (36766895,595258238944,0), (37787495,1073995546069,0), (40143600,929331582833,0),
  (40338995,654050539819,1), (40994100,94107625958,1), (42380195,533666304694,0), (42865200,412332619583,1), (43230695,752970919069,1), (43715700,654967512083,0), (44081195,972275533444,1), (44591495,672714762319,0),
  (45782195,333025912819,0), (46097100,472058131583,1), (47628000,46513858583,0), (47798100,957327916583,1), (49329000,531783643583,0), (52050600,14784680333,1), (52901100,257419572833,0), (55137695,589658972194,1),
  (55622700,818279458958,0), (56133000,317145084833,1), (56838695,1028268200944,0), (57323700,225690394583,0), (58004100,635370078458,1), (58029395,688579351444,1), (58539695,389018580319,0), (58854600,878004970958,1),
  (60240695,827627809069,0), (60385500,452460697958,0), (61576200,361006007708,1), (63132395,926548188319,0), (66509100,906001304708,1), (66534395,725907796444,1), (66704495,985340489194,1), (67384895,945212410819,1),
  (69230700,389002341458,0), (69936395,525267404569,1), (70761600,1041316917833,1), (73508495,584059705444,1), (73993500,23183580458,0), (75039395,763236241444,0), (75694500,508453365458,0), (75889895,982540855819,1),
  (76034700,174363782708,0), (76059995,164114699194,0), (76885200,416998675208,1), (76910495,383419313569,1), (82013495,621388150444,1), (83204195,281699300944,1), (83519100,369404907833,1), (84564995,201443144194,1),
  (85220100,854674692833,0), (86070600,19450735958,0), (87091200,95040837083,1), (89157695,738972752194,0), (90858695,99723131569,0), (92559695,538332360319,1), (93555000,214491861083,1), (97662695,776301197194,1),
  (98513195,995605811569,0), (98658000,592442366708,0), (98853395,436612347694,1), (99363695,137051576569,1), (100554395,875221576444,1), (100699200,743622568958,1), (101209500,242488194833,0), (102230100,318078295958,0),
  (102255395,235971955819,0), (103080600,560713188458,1), (103931100,803348080958,0), (104781600,1045982973458,0), (105657395,35331563944,1), (107163000,863073592958,0), (108208895,693245407069,0), (111415500,998389206083,0),
  (112631495,971342322319,0), (113456700,71710558958,0), (113967000,648435034208,1), (115157700,556980343958,0), (115863395,511269237694,1), (116033495,770701930444,1), (118559700,449661064583,1), (120285995,789366152944,0),
  (121136495,1008670767319,1), (122642100,752021469083,1), (125874000,811746981083,0), (126579695,687646140319,0), (127064700,720292290833,1), (129446100,537382910333,0), (129981695,487005748444,0), (130296600,780017802833,1),
  (131682695,925614977194,0), (131827500,354473529833,1), (132533195,67060742194,0), (133018200,263018839583,0), (133383695,286365356569,0), (134234195,505669970944,1), (136785695,85724964694,0), (137125895,604590350194,0),
  (137976395,823894964569,0), (138826895,1043199578944,1), (140502600,458059964708,1), (141353100,700694857208,1), (141378395,623254572694,1), (142203600,943329749708,1), (143054100,108105792833,0), (143079395,1061863801444,1),
  (143734500,517785476708,1), (144950495,682046873569,0), (145435500,1003055261708,1), (146481395,861223409569,1), (146651495,42797252944,0), (147306600,243421405958,1), (151389000,545781810458,1), (151754495,280766089819,0),
  (152434895,240638011444,0), (153455495,719375318569,1), (154986395,898551854569,1), (156006995,299430312319,1), (159213600,406733352833,0), (160064100,649368245333,1), (160599695,836959920319,1), (160914600,892003137833,0),
  (162300695,197710299694,0), (162810995,976008377944,0), (163296000,709093757333,0), (164146500,951728649833,0), (164486700,617639067083,0), (165702695,1074928757194,0), (167403695,435679136569,1), (169104695,874288365319,0),
  (169249500,251820306083,0), (169955195,15734130319,0), (172141200,645635400833,1), (173672100,220091127833,1), (174352500,629770811708,0), (174522600,462726020333,0), (176393700,780951013958,0), (176904000,279816639833,0),
  (178775100,598041633458,0), (178800395,571927960819,1), (179650895,791232575194,0), (182007000,657767145458,1), (182347200,323677562708,0), (182857500,900402037958,1), (183052895,590592183319,0), (183197700,566312455208,0),
  (185774495,430079869819,1), (187110000,1035717651083,0), (189176495,229439477944,0), (189661500,685763479208,1), (190001700,351673896458,1), (191727995,887353321069,1), (192383100,168764515958,1), (192408395,847225242694,0),
  (194764500,1063713984833,0), (196465500,471124920458,0)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (25221897075375, 9796178292223, [
  (1530900,5101193122348,0), (2746895,4382388369839,0), (3665435,20170640824814,0), (7654500,11543149518223,1), (10401395,9841673451089,1), (11022480,1214182144498,0), (11319935,408028830689,0), (11634840,24558085151923,1),
  (13463195,12025387483589,0), (14381735,2591742863189,1), (18055895,15300958532339,0), (18974435,5867313911939,0), (21738780,18793080106123,0), (22954775,23839280399414,1), (24485675,24931137415664,1), (24800580,9403109766373,0),
  (26025300,5647121630473,0), (30609275,4076668405289,1), (34283435,16785884074439,1), (34598340,4577101754548,1), (34895795,2089488635714,1), (40109580,12897052218373,0), (41640480,8202067048498,1), (42550295,7548773716964,1),
  (44999735,24428883188189,1), (48980075,17178952600289,0), (52654235,4666271194064,1), (53581500,22024976874223,1), (56634575,22638237681539,1), (60921095,20651057911964,0), (61227275,691911654914,0), (62451995,21742914928214,1),
  (63073080,18137965896373,1), (66747240,6870001488673,0), (70106495,1980302934089,1), (71339940,18006943054423,0), (80822795,9623302047839,1), (81741335,189657427439,1), (82056240,10363943940673,1), (82974780,7546952838748,0),
  (84803135,2373371459939,0), (86334035,3465228476189,1), (87252575,19253480931164,1), (88179840,16805900336548,1), (89710740,12110915166673,0), (90323100,10232921098723,0), (92457635,7832656541189,0), (93384900,842950758973,1),
  (94600895,19450015194089,1), (94907075,24712766012414,0), (100112135,13291941622439,0), (103488840,20299842788548,0), (105623375,7133868050789,1), (106550640,10909872448798,1), (106848095,2962974248714,0), (108693900,4336893210973,0),
  (109909895,5146688281214,1), (110224800,24863805116473,0), (110828435,20934940736189,1), (111755700,20168819946598,1), (112359335,22026797752439,1), (113277875,12593153132039,0), (114502595,8422259329964,1), (115123680,9839852572873,0),
  (115421135,24210511784939,0), (117564395,10605973362464,0), (118185480,449882233123,1), (118482935,1172328742064,1), (121859640,14403814900798,1), (125533800,3135850493098,0), (130730135,9907184872064,0), (135025380,24470736590623,0),
  (135637740,22592742522673,0), (137168640,17897757352798,0), (138699540,13202772182923,1), (140527895,1761931530839,1), (141446435,17550183985814,1), (142373700,1934807775223,1), (143904600,22461719680723,0), (144508235,19733898018314,0),
  (146039135,20825755034564,1), (149100935,23009469067064,0), (150028200,3681779001223,1), (150334380,2742781967248,1), (153396180,18574708702873,0), (155539440,12001729465048,0), (157673975,19035109527914,0), (160744500,21260676962848,0),
  (166553195,20323500807089,0), (166868100,2480736283348,1), (170236080,17373665984998,0), (170848440,15495671917048,1), (172064435,14165427235439,0), (174207695,560888812964,1), (177269495,2744602845464,0), (180646200,10669663905223,1),
  (183699275,12374781728789,0), (184014180,340696531498,0), (185238900,21806605470973,1), (185545080,20867608436998,1), (185842535,23992140381689,1), (188291975,15650352777539,1), (191353775,17834066810039,0), (194415575,20017780842539,0),
  (195342840,16041600425173,1), (195640295,15846887040464,0), (196558835,6413242420064,0), (198702095,18030601072964,0), (199017000,4773636017473,0), (199323180,3834638983498,0), (202070075,255168848414,0), (202384980,19666565719123,0),
  (203294795,21306172121714,1), (204213335,11872527501314,0), (208806035,15148098550064,0), (209724575,5714453929664,1), (210651840,19535542877173,1), (210949295,1543560127589,1), (211867835,17331812582564,1), (217387800,24099505205098,0),
  (223817580,4380567491623,1), (227491740,18334500159298,1), (231165900,7066535751598,0), (236064780,17264480283373,1), (237289500,13508492147473,1), (237893135,10671484783439,1), (242800740,21828442611298,1), (247393440,7743487101673,0),
  (247997075,7788982260539,0), (248924340,3048501931798,0), (249536700,1170507863848,0), (250752695,4709945474714,0), (251058875,9972696293039,0), (251067600,21697419769348,0), (255345395,7985516523464,0), (255966480,6673467225748,1),
  (258407195,10169230555964,1), (258713375,15431981374289,0), (260856635,1827442951814,1), (262999895,13444801604714,1), (264233340,6542444383798,1), (265764240,1847459213923,0), (269438400,15801391881598,0), (270654395,18904086685964,1),
  (270969300,11106406711723,0), (271572935,9470442065564,0), (273716195,21087800718464,1), (274022375,1128654461414,1), (274634735,11654156098064,1), (275868180,21304351243498,1), (276165635,12746013114314,0), (278308895,24363371767214,0),
  (279542340,10036386835798,0), (281073240,5341401665923,0), (283216500,23990319503473,1), (284135040,21173328401548,1), (285963395,4600759773089,1), (290871000,515393654098,0), (296382240,8835344117923,0), (297913140,4140358948048,1),
  (298516775,18598366721414,1), (299444040,24667270853548,1), (300974940,19972285683673,1), (301587300,18094291615723,0), (302190935,6085685315189,1), (303118200,13399306445848,1), (304649100,8704321275973,0), (305252735,8269399347689,1),
  (306171275,24057651802664,0), (308017080,23597250977623,0), (308314535,10453113380189,0), (309241800,19841262841723,1), (310457795,22070472033089,0), (311691240,12329286569923,0), (314753040,2939316230173,0), (315050495,124146006464,0),
  (321489000,7503278558098,1), (323019900,2808293388223,1), (323623535,21371683542689,1), (330062040,6433258682173,1), (331592940,1738273512298,1), (333421295,13226430201464,1), (334339835,3792785581064,1), (334654740,17570200247923,1),
  (336185640,12875215078048,0), (338932535,7068356629814,1), (340165980,668253636373,1), (343227780,16500180371998,0), (344758680,11805195202123,1), (346901940,5232215964298,1), (347505575,3093997090664,1), (348432840,537230794423,0),
  (350567375,5277711123164,1), (353637900,9796178292223,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (126109485376875, 28013694359587, [
  (8870495,66265456245866,1), (13463195,10253191312241,1), (18055895,80350411755491,0), (31833995,38423102331491,1), (44396100,110667270489712,0), (59390195,80677968860366,1), (63982895,24665703926741,1), (75014100,93743486737837,1),
  (76545000,48758977668337,0), (82353695,52835614945991,0), (86946395,122932835389241,0), (91854000,103351828480837,0), (99508500,4538768510212,0), (122472000,86428044728962,0), (151244195,95418038579741,1), (155836895,39405773646116,0),
  (192578495,95745595684616,1), (201763895,109830551194241,0), (205140600,53344777136587,0), (215541995,67903241770241,0), (220134695,11890976836616,1), (224727395,81988197279866,1), (235758600,36420993384712,1), (237289500,117545969692087,0),
  (244944000,18732909721462,0), (247690895,54145843365491,1), (252598500,46029335127712,1), (260253000,73325760533962,1), (261468995,12218533941491,0), (266061695,82315754384741,1), (267907500,100622185940212,1), (284432495,110485665403991,0),
  (287809200,20261509544212,1), (289025195,54473400470366,0), (293617895,124570620913616,0), (295463700,47557934950462,0), (319958100,84462702099712,1), (326081700,30634151198587,0), (327612600,111759127505962,0), (334952195,124898178018491,1),
  (335267100,12946067535337,1), (385471895,13201205256116,1), (398034000,60223476338962,1), (403842695,41371116275366,0), (405688500,87519901745212,1), (408435395,111468336718616,1), (431398895,83625982804241,0), (445176995,41698673380241,1),
  (448553700,89048501567962,1), (449769695,111795893823491,0), (456208200,116344926974212,1), (457739100,71360417904712,0), (468140495,13856319465866,0), (480702600,27140208746587,1), (488357100,54436634152837,0), (495696695,56111185994741,1),
  (496011600,81733059559087,0), (500289395,98921061116,1), (511320600,10216424994712,1), (512851500,91341401302087,1), (518660195,28268832080366,0), (537030995,56438743099616,1), (546216395,70523698609241,1), (563371200,120166426531087,1),
  (571025700,21353366560462,1), (582957995,754035270866,1), (587550695,70851255714116,0), (587865600,30961708303462,1), (595520100,58258133709712,1), (605921495,99021166733366,1), (610514195,43008901799741,0), (618483600,14037924551587,0),
  (626138100,41334349957837,0), (633477695,15166547885366,1), (638070395,85263768328616,0), (649101600,123223626176587,0), (650632500,78239117107087,1), (656441195,113433679347866,0), (661033895,57421414414241,1), (679404695,85591325433491,0),
  (706960895,1736706585491,1), (724115700,62843933177962,0), (725331695,29906617604741,0), (731770200,90140358584212,1), (748610100,99748700327212,0), (750141000,54764191257712,1), (766665995,30234174709616,0), (771258695,100331395152866,1),
  (779228100,82824916575337,0), (796068000,92433258318337,0), (798814895,16476776304866,0), (803722500,119729683724587,0), (812592995,100658952257741,0), (817185695,44646687324116,1), (835556495,72816598343366,1), (840149195,16804333409741,1),
  (844741895,86901553852991,1), (863112695,115071464872241,0), (869551200,77038074389212,1), (877205700,104334499795462,0), (887922000,41661907062712,1), (890668895,31216846024241,0), (892514700,32817865231087,0), (917009100,69722632380337,1),
  (927410495,87556668062741,0), (932003195,31544403129116,1), (936595895,101641623572366,0), (950373995,59714314148366,1), (954966695,3702049214741,0), (959559395,73799269657991,1), (969059700,53563148539837,1), (977930195,101969180677241,1),
  (996300995,4029606319616,1), (1016517600,46247706530962,1), (1039481100,2027497372837,0), (1056321000,11635839115837,0), (1069784195,116709250396616,0), (1092747695,88866896482241,0), (1129804200,122350140563587,1), (1138989600,104662056900337,0),
  (1143267395,103279409096741,0), (1154298600,33145422335962,1), (1157045495,61352099672741,0), (1160422200,105426356811712,1), (1169607600,87738273148462,1), (1180008995,33509745758366,1), (1207565195,75764612287241,1), (1209411000,53126405733337,0),
  (1217065500,80422831139587,0), (1235121395,118019478816116,0), (1269116100,64263347299087,1), (1276455695,118347035920991,1), (1276770600,91559772705337,0), (1281048395,62334770987366,0), (1284425100,118856198111587,1), (1293610500,101168114448337,0),
  (1299419195,90504682006616,1), (1299734100,47339563547212,0), (1301265000,2355054477712,1), (1315043100,101932414359712,0), (1316574000,56947905290212,0), (1330352100,30415779795337,1), (1340753495,90832239111491,1), (1345346195,34819974177866,0),
  (1372902395,77074840706741,0), (1374748200,113069355925462,0), (1382402700,14256295954837,0), (1413020700,123441997579837,0), (1418829395,21390132877991,1), (1420675200,24628937609212,0), (1422206100,105753913916587,1), (1431391500,88065830253337,0),
  (1439046000,115362255659587,1), (1445169600,61533704758462,0), (1455570995,77729954916491,1), (1460478600,116126555570962,1), (1464756395,91814910426116,1), (1477318500,125734897313962,1), (1483127195,119984821445366,0), (1520183700,1154011759837,1),
  (1527838200,28450437166087,0), (1533646895,8287848682991,0), (1535492700,55746862572337,1), (1552332600,65355204315337,0), (1570388495,64627670721491,1), (1573765200,66119504226712,1), (1574981195,8615405787866,1), (1582950600,48431420563462,1),
  (1590605100,75727845969712,1), (1592136000,30743336900212,0), (1597944695,106882537250366,1), (1599790500,58039762306462,0), (1602537395,50870272316741,0), (1607445000,85336187712712,1), (1620908195,79040183335991,0), (1643871695,51197829421616,1),
  (1662242495,79367740440866,0), (1671427895,93452695950491,1), (1673273700,42644578377337,1), (1682459100,24956494714087,0), (1703891700,25720794625462,1), (1706953500,61861261863337,1), (1729917000,17641052705212,1), (1735725695,65937899140991,1),
  (1752880500,99530328923962,1), (1760535000,717268953337,0), (1768189500,28013694359587,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (42036495125625, 3886468437503, [
  (2746895,25549492408129,1), (3061800,25068494552753,0), (10401395,38651776603129,0), (10716300,35987064715253,1), (13778100,15132595704878,1), (18055895,9717565672504,0), (25710395,22819849867504,0), (26025300,15787709914628,1),
  (30618000,5524253961878,1), (33364895,35922134062504,0), (38272500,16442824124378,1), (41334300,37624850239628,1), (45927000,27361394286878,1), (48673895,20090207326879,0), (48988800,6506925276503,1), (53581500,38279964449378,1),
  (56328395,33192491521879,1), (63982895,4258280591254,1), (64297800,28344065601503,0), (68890500,18080609648753,1), (71637395,17360564786254,0), (71952300,39262635764003,0), (79291895,30462848981254,0), (79606800,8144710800878,0),
  (84199500,39917749973753,1), (86946395,1528638050629,1), (94600895,14630922245629,0), (99508500,19718395173128,1), (102570300,40900421288378,1), (109909895,40835490635629,0), (117879300,20701066487753,1), (125218895,25003563900004,0),
  (132873395,38105848095004,1), (133188300,501711687128,1), (137781000,32274750860003,0), (140527895,9171637164379,0), (143904600,32602307964878,1), (148497300,22338852012128,1), (155836895,35376205554379,0), (159213600,12402953164253,1),
  (163806300,2139497211503,0), (174522600,34240093489253,0), (176053500,2794611421253,0), (183708000,13713181583753,0), (186454895,3712352083129,0), (191362500,24631751746253,1), (194109395,16814636278129,1), (197486100,24959308851128,1),
  (201763895,29916920473129,0), (202078800,14695852898378,1), (205140600,35877879013628,0), (206671500,4432396945628,0), (209733300,25614423060878,0), (217072895,14084993737504,0), (221980500,26269537270628,0), (224727395,27187277932504,0),
  (228104100,26597094375503,0), (229635000,37188107433128,0), (232696800,16333638422753,1), (237289500,6070182470003,0), (240036395,11355351196879,1), (243413100,6397739574878,1), (247690895,24457635391879,1), (248005800,38170778747753,1),
  (255345395,37559919586879,0), (255660300,7052853784628,0), (258722100,28234879899878,1), (262999895,8625708656254,0), (266376600,39153450062378,1), (267907500,7707967994378,1), (270654395,21727992851254,0), (270969300,28889994109628,0),
  (275562000,18626538156878,0), (278308895,34830277046254,1), (283216500,29545108319378,0), (286278300,8690639309003,0), (293617895,18998350310629,0), (301272395,32100634505629,1), (316896300,10328424833378,0), (319958100,31510450948628,1),
  (324235895,29370991965004,0), (324550800,21246994995878,0), (329143500,10983539043128,0), (331890395,436781034379,1), (336798000,21902109205628,1), (339544895,13539065229379,0), (342921600,22229666310503,0), (347199395,26641349424379,1),
  (347514300,11966210357753,0), (352107000,1702754405003,0), (354853895,39743633619379,1), (367416000,23539894730003,0), (370162895,23911706883754,0), (370477800,2685425719628,0), (373539600,23867451834878,0), (377817395,37013991078754,0),
  (378132300,13603995882128,0), (385471895,8079780148129,0), (385786800,24522566044628,1), (388848600,3668097034253,1), (390379500,14259110091878,0), (393126395,21182064343129,0), (400780895,34284348538129,1), (401095800,4323211244003,1),
  (405688500,36096250416878,0), (408435395,5350137607504,1), (413343000,4978325453753,1), (416089895,18452421802504,0), (423744395,31554705997504,1), (424059300,37078921731503,0), (427121100,16224452721128,0), (431398895,2620495066879,0),
  (431713800,5960996768378,1), (439053395,15722779261879,1), (447022800,27798137093378,1), (450084600,6943668083003,0), (454362395,41927347651879,0), (462331800,7598782292753,1), (465393600,28780808408003,1), (469671395,26095420916254,1),
  (474579000,8253896502503,0), (477325895,39197705111254,1), (477640800,29435922617753,0), (482233500,19172466665003,1), (485295300,40354492780253,0), (492634895,23365778375629,1), (500289395,36468062570629,0), (500604300,20155137979628,0),
  (507943895,7533851640004,0), (515598395,20636135835004,1), (518975100,21137809294253,1), (523252895,33738420030004,1), (528160500,610897388753,0), (535815000,11529467551253,1), (538561895,17906493294379,1), (538876800,32711493666503,1),
  (549593100,22775594818628,1), (553870895,2074566558754,0), (561525395,15176850753754,0), (564902100,2576240018003,1), (569179895,28279134948754,0), (569494800,34349279190878,1), (572556600,13494810180503,0), (576834395,41381419143754,1),
  (580211100,24413380343003,1), (584488895,12447208213129,0), (584803800,14149924390253,0), (587865600,35331950505503,0), (589396500,3886468437503,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (1077858849375, 880665086449, [
  (195395,344634336932,1), (1726295,770178609932,1), (2551500,992650421449,1), (4788095,543408306557,0), (5103000,26776907074,1), (5298395,1044542680682,1), (7654500,138762242074,1), (7849895,316638003182,0),
  (10206000,250747577074,1), (11932295,14277598682,0), (12442595,515411972807,0), (12757500,362732912074,0), (12952895,1016546346932,0), (14994095,865366144682,1), (15309000,474718247074,1), (17545595,137461467182,1),
  (18055895,638595841307,1), (19586795,1064140114307,0), (20412000,698688917074,0), (25200095,109465133432,1), (25515000,922659587074,1), (25710395,610599507557,1), (28066500,1034644922074,0), (30303095,809373477182,0),
  (30618000,68771407699,0), (32854595,81468799682,1), (33169500,180756742699,1), (33364895,582603173807,1), (37957595,781377143432,0), (38272500,404727412699,0), (40509095,53472465932,1), (40824000,516712747699,1),
  (43375500,628698082699,1), (45612095,753380809682,1), (45927000,740683417699,0), (48163595,25476132182,1), (48478500,852668752699,0), (50204795,952154779307,0), (50715095,375430304057,0), (53581500,1076639422699,1),
  (53776895,148660000682,1), (55307795,574204273682,1), (56133000,110765908324,1), (56328395,498614172557,0), (57859295,924158445557,0), (58684500,222751243324,0), (60921095,697388142182,0), (61236000,334736578324,1),
  (63787500,446721913324,0), (66024095,319437636557,1), (66339000,558707248324,1), (68890500,670692583324,1), (70616795,518211606182,0), (71127095,1019345980307,1), (75719795,140261100557,0), (76230095,641395474682,1),
  (76545000,1006648588324,1), (76740395,64670999432,1), (78781595,991349646557,0), (79096500,40775073949,0), (79291895,414625171307,0), (81648000,152760408949,0), (83374295,112264766807,1), (86751000,376731078949,1),
  (88987595,235448635307,1), (89302500,488716413949,1), (91539095,585402807182,0), (91854000,600701748949,0), (92049395,8678331932,1), (93580295,434222604932,0), (94600895,358632503807,0), (96642095,207452301557,1),
  (96957000,824672418949,0), (99193595,557406473432,1), (99703895,1058540847557,0), (101234795,406226271182,1), (101745095,907360645307,1), (104611500,82769574574,0), (106337795,28275765557,1), (106848095,529410139682,1),
  (107163000,194754909574,1), (108889295,378229937432,1), (109714500,306740244574,0), (111440795,728184109307,1), (112266000,418725579574,0), (112461395,652594008182,0), (114817500,530710914574,1), (115012895,1002548180057,1),
  (117054095,851367977807,0), (117369000,642696249574,1), (119095295,700187775557,1), (121646795,1050141947432,1), (122472000,866666919574,1), (122667395,974551846307,1), (124198295,322237269932,0), (124708595,823371644057,1),
  (125023500,978652254574,1), (127260095,95466966557,1), (127575000,12778740199,1), (129811595,445421138432,1), (132678000,236749410199,0), (137466095,417424804682,1), (137781000,460720080199,0), (137976395,918559178807,1),
  (140332500,572705415199,1), (140527895,190654501307,1), (142569095,39474299057,0), (142884000,684690750199,0), (143079395,540608673182,0), (145120595,389428470932,1), (147161795,238248268682,1), (150538500,1020646755199,0),
  (150733895,512612339432,1), (152264795,938156612432,0), (153285395,862566511307,0), (154816295,210251934932,1), (155326595,711386309057,1), (155641500,166758575824,0), (158193000,278743910824,1), (158388395,484616005682,0),
  (160429595,333435803432,1), (162470795,182255601182,0), (163296000,502714580824,1), (165847500,614699915824,0), (166042895,456619671932,0), (168399000,726685250824,1), (170125295,154259267432,1), (170950500,838670585824,1),
  (173187095,1005347813432,1), (173502000,950655920824,1), (173697395,428623338182,1), (175738595,277443135932,1), (176053500,1062641255824,0), (176248895,778577510057,1), (178605000,96767741449,0), (178800395,50672832557,0),
  (180841595,977351479682,1), (181156500,208753076449,1), (183708000,320738411449,0), (183903395,750581176307,0), (186259500,432723746449,0), (186454895,22676498807,1), (188811000,544709081449,0), (190537295,798174943682,0),
  (193599095,571404640307,1), (193914000,768679751449,0), (194109395,1072539014432,1), (196150595,921358812182,0), (196465500,880665086449,1)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (79402268570625, 71266492670089, [
  (1045895,11135154590327,1), (1360800,63841864959589,0), (1701000,61985708031964,0), (2746895,31759120452827,1), (6148895,73007052177827,0), (6463800,35999511045214,0), (7849895,14228749469702,1), (8505000,24862569479464,0),
  (9550895,34852715332202,0), (11226600,10013314058464,0), (12927600,732529420339,1), (12952895,76100647057202,1), (14628600,70854013352839,0), (14653895,17322344349077,1), (14968800,68997856425214,0), (15309000,67141699497589,1),
  (16329600,61573228714714,0), (16354895,37946310211577,1), (16669800,59717071787089,1), (17010000,57860914859464,1), (18055895,58570276074077,1), (18370800,50436287148964,0), (19756895,79194241936577,1), (20071800,41155502510839,0),
  (21457895,20415939228452,0), (21772800,31874717872714,1), (23133600,24450090162214,0), (23158895,41039905090952,0), (26535600,5888520885964,0), (26560895,2885568245327,1), (26875800,4032363958339,1), (27216000,2176207030714,0),
  (28917000,72297690963214,1), (29962895,44133499970327,0), (31978800,55592278614589,1), (33364895,5979163124702,0), (33679800,46311493976464,1), (35065895,26603128987202,0), (35380800,37030709338339,1), (35721000,35174552410714,1),
  (36766895,47227094849702,0), (37422000,25893767772589,0), (38442600,20325296989714,1), (38467895,67851060712202,0), (38782800,18469140062089,0), (39123000,16612983134464,0), (40168895,9072758004077,0), (43570895,50320689729077,1),
  (45246600,62604427007839,1), (45271895,70944655591577,1), (45586800,60748270080214,1), (46972895,12166352883452,1), (47287800,51467485442089,0), (47628000,49611328514464,1), (48648600,44042857731589,1), (48673895,32790318745952,1),
  (50349600,34762073093464,0), (50374895,53414284608452,1), (50689800,32905916165839,0), (52075895,74038250470952,0), (52390800,23625131527714,0), (52731000,21768974600089,0), (53751600,16200503817214,1), (53776895,15259947762827,1),
  (54091800,14344346889589,0), (54432000,12488189961964,0), (55477895,35883913625327,1), (57493800,75185046183964,1), (58879895,77131845350327,1), (59194800,65904261545839,1), (59535000,64048104618214,1), (61236000,54767319980089,1),
  (62256600,49198849197214,1), (62281895,38977508504702,1), (62596800,47342692269589,1), (63982895,59601474367202,0), (65658600,30637279920964,1), (65998800,28781122993339,1), (69085895,42071103384077,0), (69400800,10219553717089,1),
  (69741000,8363396789464,1), (70761600,2794926006589,1), (70786895,62695069246577,0), (71101800,938769078964,1), (72462600,72916409939089,0), (72487895,3916766538452,0), (72802800,71060253011464,1), (73143000,69204096083839,0),
  (74188895,24540732400952,0), (74844000,59923311445714,1), (75889895,45164698263452,1), (76545000,50642526807589,1), (77590895,65788664125952,1), (80992895,27634327280327,0), (81648000,22800172893214,0), (82693895,48258293142827,1),
  (83008800,15375545182714,1), (84369600,7950917472214,0), (84394895,68882259005327,0), (86095895,10103956297202,1), (86410800,76216244477089,1), (87796895,30727922159702,0), (89497895,51351888022202,0), (90153000,55798518273214,0),
  (91198895,71975853884702,0), (91513800,48373890562714,1), (92899895,13197551176577,1), (93214800,39093105924589,1), (94600895,33821517039077,1), (95256000,27956164358839,1), (96276600,22387693575964,1), (96301895,54445482901577,0),
  (96957000,18675379720714,0), (98002895,75069448764077,0), (98317800,11250752010214,1), (99678600,3826124299714,0), (99703895,16291146055952,0), (100018800,1969967372089,1), (100359000,113810444464,1), (101379600,73947608232214,1),
  (101719800,72091451304589,1), (103761000,60954509738839,1), (106482600,46105254317839,1), (106507895,19384740935327,1), (108208895,40008706797827,0), (109909895,60632672660327,1), (110224800,25687528113964,1), (110565000,23831371186339,0),
  (111925800,16406743475839,0), (115012895,43102301677202,1), (116688600,69822815059714,1), (116713895,63726267539702,0), (117028800,67966658132089,1), (118389600,60542030421589,1), (118414895,4947964831577,1), (120090600,51261245783464,0),
  (120115895,25571930694077,0), (120430800,49405088855839,0), (120771000,47548931928214,1), (121816895,46195896556577,1), (122472000,38268147290089,1), (124173000,28987362651964,0), (125218895,8041559710952,1), (125874000,19706578013839,1),
  (126919895,28665525573452,0), (127234800,12281950303339,0), (128935800,3001165665214,0), (130321895,69913457298452,1), (130977000,71266492670089,1)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (1058696914275, 686905662059, [
  (22680,549412556309,0), (45360,411919450559,0), (68040,274426344809,0), (90720,136933239059,1), (116015,1024643994637,1), (136080,920643941834,0), (158760,783150836084,0), (204120,508164624584,1),
  (226800,370671518834,1), (249480,233178413084,1), (272160,95685307334,1), (274775,928398820612,1), (294840,1016889115859,0), (317520,879396010109,1), (340200,741902904359,1), (385560,466916692859,1),
  (408240,329423587109,0), (433535,832153646587,0), (453600,54437375609,0), (498960,838148078384,1), (521640,700654972634,0), (567000,425668761134,0), (589680,288175655384,0), (592295,735908472562,1),
  (635040,13189443884,1), (657720,934393252409,1), (725760,521913935159,1), (748440,384420829409,1), (751055,639663298537,0), (771120,246927723659,0), (793800,109434617909,0), (816480,1030638426434,0),
  (839160,893145320684,1), (861840,755652214934,0), (884520,618159109184,0), (907200,480666003434,0), (909815,543418124512,0), (929880,343172897684,1), (975240,68186686184,1), (1020600,851897388959,1),
  (1043280,714404283209,0), (1065960,576911177459,0), (1068575,447172950487,1), (1088640,439418071709,0), (1134000,164431860209,1), (1156680,26938754459,0), (1202040,810649457234,1), (1227335,350927776462,0),
  (1247400,535663245734,0), (1292760,260677034234,1), (1315440,123183928484,1), (1338120,1044387737009,1), (1360800,906894631259,1), (1386095,254682602437,0), (1406160,631908419759,1), (1428840,494415314009,0),
  (1451520,356922208259,1), (1496880,81935996759,0), (1519560,1003139805284,1), (1542240,865646699534,0), (1544855,158437428412,1), (1587600,590660488034,1), (1610280,453167382284,1), (1632960,315674276534,0),
  (1655640,178181170784,1), (1678320,40688065034,1), (1701000,961891873559,0), (1703615,62192254387,0), (1723680,824398767809,0), (1746360,686905662059,1)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (10082827755, 3268677476, [
  (2615,5140915903,1), (7560,4185298181,1), (10175,4224295198,0), (15120,5101918886,1), (17735,3307674493,1), (22680,6018539591,1), (25295,2391053788,1), (30240,6935160296,1),
  (32855,1474433083,0), (37800,7851781001,1), (40415,557812378,0), (45360,8768401706,1), (47975,9724019428,1), (52920,9685022411,1), (55535,8807398723,1), (60480,518815361,0),
  (63095,7890778018,1), (68040,1435436066,1), (70655,6974157313,0), (75600,2352056771,1), (78215,6057536608,1), (83160,3268677476,0)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (3556553, 318860, [
  (360,642183,0), (720,965506,0), (1080,1288829,0), (1440,1612152,1), (1800,1935475,0), (2160,2258798,0), (2255,35670,0), (2520,2582121,0),
  (2880,2905444,1), (3240,3228767,0), (3600,3552090,0), (3960,318860,0)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (11, 8, [
  (5,3,0), (10,8,1)
])
private lemma orb20_ok : OrbitValid orb20 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19, orb20]
private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o := valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (valid_cons orb20_ok (fun _ h => by cases h)))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma rowChunk_0 : checkRows orbitTable [5572, 43372, 47152, 66052, 69832, 71722, 88732, 94402, 118972, 128422] [
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,0,24),(16,0,21),(15,0,17),(14,0,6),(13,0,3),(12,0,11),(11,0,20),(10,0,16),(9,0,6),(8,0,7),(7,0,3),(6,0,2),(5,0,18),(4,0,21),(3,0,5),(2,0,28),(1,0,1),(0,0,1),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,7),(18,12,9),(17,22,54),(16,62,74),(15,48,6),(14,133,23),(13,45,63),(12,155,35),(11,115,62),(10,186,131),(9,67,97),(8,138,16),(7,15,32),(6,7,20),(5,145,91),(4,34,168),(3,121,141),(2,109,122),(1,7,16),(0,0,2),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,58,24),(16,84,107),(15,23,137),(14,76,114),(13,142,159),(12,190,81),(11,90,43),(10,146,105),(9,26,66),(8,8,51),(7,53,71),(6,42,58),(5,69,26),(4,94,54),(3,71,103),(2,191,31),(1,160,169),(0,0,3),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,36,5),(16,35,130),(15,46,56),(14,66,120),(13,76,98),(12,174,93),(11,143,159),(10,141,158),(9,129,34),(8,158,59),(7,64,87),(6,44,69),(5,44,65),(4,11,31),(3,42,72),(2,52,172),(1,163,177),(0,0,4),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,4,43),(16,57,14),(15,21,42),(14,5,61),(13,166,4),(12,13,129),(11,116,146),(10,104,132),(9,88,154),(8,26,86),(7,104,131),(6,81,100),(5,155,181),(4,75,104),(3,184,34),(2,143,91),(1,132,142),(0,0,5),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,56,61),(16,71,34),(15,81,109),(14,124,32),(13,31,58),(12,28,157),(11,103,136),(10,85,117),(9,151,59),(8,42,103),(7,31,52),(6,11,33),(5,22,59),(4,6,43),(3,162,12),(2,185,144),(1,12,26),(0,0,6),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,49,24),(16,10,41),(15,43,111),(14,143,71),(13,103,126),(12,187,148),(11,171,71),(10,100,187),(9,46,117),(8,13,92),(7,114,147),(6,85,112),(5,132,39),(4,177,82),(3,151,8),(2,190,38),(1,135,151),(0,0,7),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,7),(18,4,5),(17,1,12),(16,45,96),(15,78,16),(14,53,130),(13,59,94),(12,39,19),(11,128,45),(10,35,147),(9,64,143),(8,64,142),(7,81,111),(6,51,80),(5,104,29),(4,174,97),(3,88,133),(2,137,192),(1,170,189),(0,0,8),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,7),(18,14,21),(17,67,48),(16,32,23),(15,139,134),(14,105,49),(13,129,173),(12,78,94),(11,147,137),(10,167,161),(9,32,131),(8,91,39),(7,51,95),(6,18,57),(5,67,61),(4,96,86),(3,174,45),(2,123,110),(1,20,44),(0,0,9),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,55,5),(16,88,112),(15,3,22),(14,101,54),(13,186,46),(12,164,5),(11,79,99),(10,69,95),(9,5,111),(8,5,122),(7,56,102),(6,19,63),(5,148,167),(4,148,170),(3,62,129),(2,151,179),(1,23,51),(0,0,10),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_1 : checkRows orbitTable [132202, 141652, 151102, 154882, 160552, 164332, 166222, 194572, 204022, 222922] [
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,23,43),(16,106,145),(15,124,4),(14,38,144),(13,104,144),(12,8,42),(11,52,86),(10,26,65),(9,118,77),(8,37,154),(7,98,146),(6,56,97),(5,74,99),(4,18,56),(3,21,90),(2,41,95),(1,178,8),(0,0,11),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,13,68),(16,6,86),(15,138,39),(14,34,1),(13,156,15),(12,92,151),(11,174,47),(10,127,190),(9,93,68),(8,108,75),(7,103,155),(6,59,99),(5,153,30),(4,76,137),(3,100,170),(2,65,164),(1,180,10),(0,0,12),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,0,24),(16,61,21),(15,0,72),(14,31,6),(13,23,83),(12,180,61),(11,108,4),(10,22,122),(9,74,49),(8,22,157),(7,106,164),(6,60,105),(5,49,141),(4,128,33),(3,173,63),(2,94,43),(1,181,14),(0,0,13),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,38,61),(16,82,56),(15,123,55),(14,119,96),(13,124,177),(12,22,102),(11,83,185),(10,182,97),(9,37,13),(8,56,30),(7,150,14),(6,92,142),(5,157,77),(4,182,107),(3,128,23),(2,178,153),(1,145,168),(0,0,14),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,7),(18,14,21),(17,57,48),(16,115,109),(15,15,107),(14,29,10),(13,89,137),(12,73,165),(11,35,161),(10,121,48),(9,54,36),(8,98,79),(7,113,172),(6,62,111),(5,128,68),(4,178,116),(3,61,145),(2,118,114),(1,183,18),(0,0,15),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,7),(18,2,15),(17,25,18),(16,131,143),(15,135,92),(14,116,102),(13,181,53),(12,110,15),(11,6,149),(10,84,21),(9,12,155),(8,128,112),(7,157,20),(6,94,148),(5,56,1),(4,57,183),(3,19,106),(2,8,25),(1,147,172),(0,0,16),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,9,37),(16,144,9),(15,49,13),(14,83,74),(13,43,107),(12,123,32),(11,188,138),(10,58,10),(9,70,60),(8,144,132),(7,80,138),(6,24,79),(5,101,64),(4,175,132),(3,183,83),(2,55,79),(1,29,60),(0,0,17),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,44,43),(16,3,125),(15,83,113),(14,75,81),(13,28,102),(12,1,152),(11,176,24),(10,150,193),(9,157,9),(8,45,62),(7,91,163),(6,30,90),(5,168,24),(4,152,4),(3,41,140),(2,139,102),(1,32,68),(0,0,18),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,31,68),(16,54,64),(15,97,1),(14,70,86),(13,92,157),(12,88,63),(11,110,178),(10,49,126),(9,127,152),(8,121,136),(7,97,171),(6,32,96),(5,70,134),(4,20,90),(3,118,35),(2,161,168),(1,34,71),(0,0,19),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,7),(18,14,21),(17,8,48),(16,8,91),(15,118,69),(14,60,93),(13,14,97),(12,70,76),(11,164,101),(10,44,181),(9,81,113),(8,104,146),(7,105,2),(6,35,104),(5,45,172),(4,131,70),(3,85,10),(2,19,119),(1,39,76),(0,0,20),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_2 : checkRows orbitTable [236152, 241822, 251272, 292852, 307972, 317422, 326872, 334432, 340102, 343882] [
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,33,43),(16,87,60),(15,103,89),(14,142,39),(13,169,67),(12,192,27),(11,69,49),(10,108,86),(9,20,69),(8,53,99),(7,156,46),(6,74,147),(5,53,34),(4,58,39),(3,117,54),(2,138,103),(1,3,50),(0,0,21),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,7),(18,20,13),(17,53,29),(16,119,114),(15,141,140),(14,52,103),(13,128,22),(12,46,89),(11,26,25),(10,41,37),(9,40,84),(8,94,150),(7,118,13),(6,38,116),(5,28,25),(4,51,49),(3,53,175),(2,72,66),(1,45,85),(0,0,22),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,7),(18,12,9),(17,42,54),(16,16,48),(15,5,28),(14,46,108),(13,185,91),(12,131,2),(11,151,179),(10,140,165),(9,14,72),(8,10,73),(7,122,19),(6,41,119),(5,105,137),(4,108,134),(3,127,70),(2,100,140),(1,49,90),(0,0,23),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,7),(18,12,9),(17,32,54),(16,101,135),(15,27,148),(14,123,63),(13,140,56),(12,127,71),(11,42,7),(10,94,55),(9,35,125),(8,14,114),(7,185,94),(6,82,177),(5,176,146),(4,5,160),(3,18,169),(2,98,147),(1,13,64),(0,0,24),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,41,68),(16,33,126),(15,73,86),(14,28,129),(13,158,81),(12,79,37),(11,123,141),(10,128,142),(9,27,133),(8,133,84),(7,154,70),(6,50,146),(5,50,66),(4,59,73),(3,30,3),(2,60,176),(1,53,112),(0,0,25),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,28,24),(16,90,67),(15,85,120),(14,25,132),(13,27,134),(12,166,144),(11,58,105),(10,23,74),(9,0,114),(8,49,7),(7,158,79),(6,52,151),(5,129,175),(4,112,155),(3,109,81),(2,88,54),(1,54,117),(0,0,26),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,7),(18,14,21),(17,19,48),(16,139,1),(15,99,8),(14,20,135),(13,90,11),(12,56,55),(11,182,68),(10,124,5),(9,134,99),(8,124,88),(7,165,86),(6,53,157),(5,31,98),(4,163,53),(3,181,163),(2,112,135),(1,57,123),(0,0,27),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,7),(18,12,9),(17,22,54),(16,29,74),(15,48,122),(14,42,23),(13,100,17),(12,124,138),(11,125,33),(10,38,144),(9,56,29),(8,20,156),(7,48,170),(6,125,55),(5,62,156),(4,99,3),(3,97,76),(2,96,150),(1,174,42),(0,0,28),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,44,43),(16,65,125),(15,83,26),(14,104,81),(13,57,171),(12,181,12),(11,89,8),(10,177,103),(9,71,52),(8,67,46),(7,16,137),(6,86,21),(5,38,147),(4,93,17),(3,29,16),(2,30,113),(1,21,79),(0,0,29),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,7),(18,4,5),(17,11,12),(16,85,7),(15,57,10),(14,40,27),(13,150,87),(12,23,50),(11,60,187),(10,137,75),(9,30,15),(8,95,77),(7,54,181),(6,127,61),(5,142,82),(4,150,89),(3,172,160),(2,120,21),(1,176,48),(0,0,30),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_3 : checkRows orbitTable [349552, 359002, 387352, 402472, 434602, 440272, 444052, 447832, 457282, 462952] [
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,31,68),(16,118,64),(15,97,59),(14,99,86),(13,115,44),(12,74,115),(11,16,166),(10,80,30),(9,48,38),(8,140,129),(7,21,145),(6,88,25),(5,112,76),(4,146,103),(3,108,101),(2,57,183),(1,24,83),(0,0,31),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,20,24),(16,15,148),(15,105,96),(14,94,91),(13,168,112),(12,159,25),(11,142,124),(10,170,157),(9,26,21),(8,58,51),(7,27,153),(6,89,31),(5,14,184),(4,10,179),(3,180,177),(2,84,61),(1,25,88),(0,0,32),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,7),(18,20,13),(17,53,29),(16,26,114),(15,141,50),(14,82,103),(13,154,106),(12,34,139),(11,126,9),(10,71,145),(9,105,126),(8,117,135),(7,40,180),(6,95,45),(5,80,149),(4,173,62),(3,39,52),(2,162,81),(1,30,101),(0,0,33),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,62,43),(16,110,103),(15,40,136),(14,134,21),(13,174,121),(12,177,118),(11,19,144),(10,109,33),(9,98,135),(8,76,107),(7,12,152),(6,66,17),(5,133,71),(4,40,157),(3,50,69),(2,131,117),(1,70,143),(0,0,34),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,7),(18,2,15),(17,64,18),(16,138,102),(15,51,74),(14,64,122),(13,73,30),(12,86,82),(11,172,10),(10,154,188),(9,145,53),(8,6,71),(7,66,30),(6,102,72),(5,115,151),(4,74,106),(3,49,87),(2,101,47),(1,37,122),(0,0,35),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,17,5),(16,20,4),(15,87,125),(14,121,33),(13,25,178),(12,134,140),(11,130,183),(10,99,148),(9,5,73),(8,54,122),(7,34,1),(6,73,37),(5,93,143),(4,66,115),(3,171,26),(2,37,12),(1,75,156),(0,0,36),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,52,43),(16,39,36),(15,62,110),(14,59,126),(13,125,96),(12,175,186),(11,107,167),(10,54,120),(9,118,39),(8,81,154),(7,73,39),(6,103,76),(5,17,79),(4,126,181),(3,126,167),(2,128,124),(1,40,125),(0,0,37),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,7),(18,4,5),(17,21,12),(16,63,76),(15,37,95),(14,145,68),(13,38,1),(12,16,31),(11,81,152),(10,17,96),(9,80,158),(8,110,24),(7,110,78),(6,139,109),(5,120,9),(4,180,72),(3,82,125),(2,16,32),(1,2,78),(0,0,38),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,9,37),(16,116,9),(15,49,127),(14,140,74),(13,99,66),(12,98,133),(11,5,113),(10,112,20),(9,62,137),(8,25,105),(7,115,85),(6,140,115),(5,21,119),(4,55,154),(3,158,22),(2,44,105),(1,4,81),(0,0,39),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,28,24),(16,146,67),(15,85,31),(14,50,132),(13,55,21),(12,153,7),(11,160,92),(10,50,175),(9,74,1),(8,72,157),(7,82,50),(6,107,83),(5,179,109),(4,48,166),(3,96,143),(2,174,69),(1,46,128),(0,0,40),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_4 : checkRows orbitTable [466732, 478072, 485632, 506422, 515872, 525322, 538552, 542332, 548002, 557452] [
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,66,61),(16,13,100),(15,60,18),(14,137,77),(13,148,123),(12,188,43),(11,132,76),(10,14,149),(9,37,119),(8,100,30),(7,121,93),(6,143,118),(5,100,46),(4,110,52),(3,47,104),(2,70,173),(1,5,87),(0,0,41),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,39,37),(16,81,52),(15,133,115),(14,107,47),(13,77,47),(12,96,176),(11,53,28),(10,91,66),(9,70,11),(8,28,132),(7,47,29),(6,77,54),(5,58,36),(4,100,77),(3,107,161),(2,142,108),(1,82,166),(0,0,42),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,44,43),(16,123,125),(15,83,84),(14,131,81),(13,84,62),(12,170,62),(11,189,190),(10,9,11),(9,144,89),(8,85,35),(7,133,108),(6,145,130),(5,86,88),(4,27,30),(3,15,75),(2,126,130),(1,9,98),(0,0,43),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,4,43),(16,92,14),(15,21,71),(14,92,61),(13,60,42),(12,167,95),(11,37,109),(10,180,52),(9,157,116),(8,89,62),(7,65,49),(6,81,71),(5,113,181),(4,75,141),(3,148,34),(2,22,133),(1,93,179),(0,0,44),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,60,68),(16,141,105),(15,32,106),(14,90,65),(13,116,110),(12,58,9),(11,163,70),(10,83,179),(9,127,100),(8,3,136),(7,72,62),(6,84,75),(5,15,102),(4,127,38),(3,38,116),(2,49,1),(1,94,182),(0,0,45),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,49,24),(16,42,41),(15,43,142),(14,85,71),(13,172,162),(12,143,113),(11,95,29),(10,172,110),(9,103,85),(8,78,65),(7,76,69),(6,85,78),(5,94,39),(4,177,120),(3,115,8),(2,78,76),(1,97,187),(0,0,46),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,7),(18,2,15),(17,6,18),(16,121,12),(15,30,14),(14,24,17),(13,138,132),(12,75,65),(11,191,168),(10,34,13),(9,44,41),(8,21,15),(7,120,119),(6,121,117),(5,97,81),(4,111,85),(3,147,51),(2,189,58),(1,56,153),(0,0,47),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,7),(18,12,9),(17,42,54),(16,136,48),(15,5,144),(14,111,108),(13,51,48),(12,112,103),(11,165,154),(10,191,183),(9,161,160),(8,55,50),(7,162,161),(6,156,154),(5,23,12),(4,167,156),(3,105,6),(2,86,165),(1,19,120),(0,0,48),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,62,43),(16,19,103),(15,40,47),(14,19,21),(13,8,10),(12,160,168),(11,122,127),(10,133,139),(9,20,22),(8,96,99),(7,127,129),(6,122,124),(5,182,5),(4,161,169),(3,37,132),(2,20,136),(1,58,155),(0,0,49),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,50,68),(16,75,38),(15,52,80),(14,15,26),(13,72,78),(12,52,77),(11,55,93),(10,29,70),(9,153,2),(8,11,18),(7,132,136),(6,126,129),(5,84,114),(4,28,65),(3,114,28),(2,46,4),(1,62,159),(0,0,50),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_5 : checkRows orbitTable [563122, 585802, 591472, 608482, 619822, 642502, 646282, 648172, 651952, 655732] [
  [(0,0,0),(20,0,1),(19,9,7),(18,12,9),(17,3,54),(16,104,94),(15,90,131),(14,73,84),(13,24,35),(12,109,135),(11,11,72),(10,164,24),(9,14,28),(8,60,73),(7,96,101),(6,87,93),(5,60,106),(4,24,79),(3,46,150),(2,177,166),(1,104,6),(0,0,51),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,17,5),(16,80,4),(15,87,36),(14,2,33),(13,54,71),(12,122,3),(11,40,170),(10,125,53),(9,78,109),(8,74,106),(7,148,160),(6,131,138),(5,144,83),(4,2,130),(3,157,86),(2,132,27),(1,65,165),(0,0,52),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,38,61),(16,113,56),(15,123,88),(14,58,96),(13,13,26),(12,178,66),(11,193,148),(10,62,15),(9,92,136),(8,119,159),(7,109,128),(6,92,108),(5,116,77),(4,182,142),(3,95,23),(2,63,187),(1,108,17),(0,0,53),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,28,24),(16,55,67),(15,85,91),(14,80,132),(13,82,105),(12,136,53),(11,73,82),(10,82,88),(9,148,47),(8,90,148),(7,7,28),(6,166,12),(5,42,54),(4,171,176),(3,80,20),(2,74,83),(1,31,140),(0,0,54),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,2,68),(16,122,18),(15,12,44),(14,44,109),(13,183,18),(12,48,182),(11,180,31),(10,152,3),(9,27,86),(8,17,84),(7,126,151),(6,98,123),(5,180,40),(4,162,16),(3,136,79),(2,146,10),(1,113,27),(0,0,55),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,7),(18,2,15),(17,16,18),(16,97,79),(15,9,98),(14,128,56),(13,19,61),(12,69,38),(11,14,129),(10,111,28),(9,90,23),(8,40,125),(7,178,18),(6,135,168),(5,87,8),(4,144,69),(3,58,14),(2,92,67),(1,73,191),(0,0,56),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,7),(18,12,9),(17,51,54),(16,120,117),(15,130,79),(14,67,146),(13,119,155),(12,100,87),(11,184,118),(10,72,6),(9,56,140),(8,68,156),(7,24,61),(6,175,29),(5,4,124),(4,13,140),(3,13,159),(2,175,171),(1,36,152),(0,0,57),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,36,5),(16,128,130),(15,46,147),(14,35,120),(13,170,16),(12,120,106),(11,169,111),(10,46,184),(9,107,45),(8,82,12),(7,140,179),(6,101,134),(5,63,2),(4,139,81),(3,176,139),(2,26,33),(1,121,35),(0,0,58),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,4,43),(16,147,14),(15,21,129),(14,125,61),(13,85,118),(12,154,146),(11,140,94),(10,12,156),(9,71,3),(8,111,46),(7,183,26),(6,137,174),(5,164,118),(4,9,151),(3,135,99),(2,115,141),(1,74,193),(0,0,59),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,7),(18,4,5),(17,40,12),(16,17,50),(15,143,114),(14,62,3),(13,179,29),(12,189,191),(11,114,84),(10,163,130),(9,30,121),(8,141,77),(7,33,68),(6,176,34),(5,89,57),(4,71,37),(3,94,57),(2,7,51),(1,38,154),(0,0,60),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_6 : checkRows orbitTable [665182, 684082, 689752, 704872, 714322, 718102, 737002, 755902, 784252, 806932] [
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,27,37),(16,73,140),(15,7,2),(14,57,7),(13,49,95),(12,84,97),(11,46,39),(10,67,57),(9,4,106),(8,61,161),(7,37,77),(6,1,40),(5,170,162),(4,124,119),(3,168,137),(2,36,127),(1,41,158),(0,0,61),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,7),(18,2,15),(17,6,18),(16,27,12),(15,30,70),(14,48,17),(13,163,20),(12,64,116),(11,102,156),(10,60,115),(9,110,75),(8,44,4),(7,45,90),(6,3,49),(5,152,19),(4,45,101),(3,134,112),(2,90,73),(1,47,162),(0,0,62),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,26,5),(16,59,69),(15,64,121),(14,110,78),(13,122,175),(12,117,179),(11,64,131),(10,2,77),(9,129,94),(8,87,59),(7,10,60),(6,144,15),(5,123,10),(4,42,113),(3,68,48),(2,24,39),(1,80,11),(0,0,63),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,7),(18,2,15),(17,35,18),(16,142,58),(15,112,58),(14,13,139),(13,141,7),(12,60,147),(11,145,74),(10,36,160),(9,123,102),(8,47,27),(7,173,38),(6,113,162),(5,183,110),(4,91,19),(3,78,67),(2,182,75),(1,127,55),(0,0,64),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,23,43),(16,46,145),(15,124,94),(14,9,144),(13,12,75),(12,145,57),(11,77,32),(10,135,93),(9,98,87),(8,123,107),(7,177,43),(6,114,167),(5,85,41),(4,145,105),(3,156,149),(2,13,148),(1,130,61),(0,0,65),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,7),(18,4,5),(17,59,12),(16,68,30),(15,101,77),(14,97,88),(13,114,167),(12,184,101),(11,50,15),(10,98,61),(9,64,55),(8,151,142),(7,23,84),(6,149,28),(5,3,159),(4,14,172),(3,113,110),(2,104,56),(1,89,22),(0,0,66),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,38,61),(16,22,56),(15,123,145),(14,89,96),(13,41,109),(12,162,119),(11,106,133),(10,92,119),(9,16,24),(8,137,149),(7,36,100),(6,152,39),(5,166,11),(4,125,153),(3,77,84),(2,156,3),(1,95,28),(0,0,67),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,15,43),(16,127,83),(15,146,65),(14,79,106),(13,151,40),(12,141,126),(11,158,56),(10,87,173),(9,118,146),(8,127,154),(7,44,117),(6,155,47),(5,150,51),(4,46,136),(3,44,60),(2,9,154),(1,99,33),(0,0,68),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,7),(18,14,21),(17,47,48),(16,133,44),(15,33,24),(14,72,117),(13,135,34),(12,20,51),(11,150,134),(10,174,162),(9,54,95),(8,29,79),(7,59,143),(6,160,64),(5,27,13),(4,22,8),(3,93,120),(2,93,167),(1,105,52),(0,0,69),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,60,68),(16,111,105),(15,32,76),(14,148,65),(13,161,70),(12,33,111),(11,175,41),(10,134,192),(9,115,33),(8,48,118),(7,107,11),(6,22,106),(5,108,169),(4,184,61),(3,11,56),(2,40,29),(1,66,15),(0,0,70),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_7 : checkRows orbitTable [850402, 859852, 882532, 907102, 922222, 926002, 929782, 935452, 939232, 944902] [
  [(0,0,0),(20,0,1),(19,5,7),(18,2,15),(17,35,18),(16,51,58),(15,112,117),(14,41,139),(13,164,88),(12,44,10),(11,54,59),(10,63,68),(9,44,147),(8,69,15),(7,92,9),(6,170,91),(5,47,55),(4,26,32),(3,66,130),(2,80,89),(1,115,69),(0,0,71),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,23,43),(16,106,145),(15,124,4),(14,38,144),(13,39,144),(12,128,114),(11,177,18),(10,159,1),(9,20,128),(8,143,99),(7,98,17),(6,173,97),(5,126,161),(4,83,114),(3,144,27),(2,106,158),(1,118,72),(0,0,72),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,38,61),(16,82,56),(15,123,55),(14,119,96),(13,65,177),(12,150,169),(11,12,120),(10,114,25),(9,83,65),(8,160,134),(7,150,75),(6,36,142),(5,35,135),(4,63,165),(3,65,146),(2,50,18),(1,77,43),(0,0,73),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,7),(18,20,13),(17,34,29),(16,70,132),(15,35,29),(14,22,18),(13,133,80),(12,185,47),(11,27,21),(10,47,40),(9,61,57),(8,34,32),(7,123,58),(6,5,120),(5,173,163),(4,164,159),(3,155,59),(2,42,134),(1,126,92),(0,0,74),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,44,43),(16,3,125),(15,83,113),(14,75,81),(13,153,102),(12,125,24),(11,112,153),(10,89,129),(9,51,63),(8,153,1),(7,91,35),(6,145,90),(5,43,88),(4,27,68),(3,166,75),(2,2,163),(1,161,137),(0,0,75),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,7),(18,4,5),(17,11,12),(16,24,7),(15,57,100),(14,12,27),(13,69,6),(12,163,68),(11,87,135),(10,43,102),(9,10,25),(8,19,36),(7,135,74),(6,8,132),(5,154,20),(4,87,138),(3,123,36),(2,97,77),(1,129,100),(0,0,76),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,7),(18,14,21),(17,47,48),(16,43,44),(15,33,82),(14,100,117),(13,160,113),(12,6,104),(11,57,121),(10,7,73),(9,122,142),(8,52,70),(7,175,116),(6,43,165),(5,78,138),(4,147,23),(3,73,179),(2,180,181),(1,86,59),(0,0,77),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,69,37),(16,78,99),(15,68,132),(14,8,30),(13,120,74),(12,54,171),(11,13,96),(10,143,27),(9,141,7),(8,93,120),(7,139,83),(6,10,133),(5,52,125),(4,143,36),(3,9,119),(2,121,152),(1,131,103),(0,0,78),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,36,5),(16,98,130),(15,46,116),(14,95,120),(13,36,165),(12,91,18),(11,181,85),(10,106,4),(9,96,124),(8,126,152),(7,182,125),(6,44,171),(5,158,65),(4,11,109),(3,154,72),(2,11,59),(1,91,63),(0,0,79),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,56,61),(16,129,34),(15,81,20),(14,4,32),(13,180,127),(12,142,80),(11,139,63),(10,39,153),(9,112,149),(8,9,41),(7,144,89),(6,11,136),(5,131,59),(4,6,117),(3,91,12),(2,149,23),(1,133,107),(0,0,80),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_8 : checkRows orbitTable [950572, 954352, 958132, 960022, 982702, 988372, 1005382, 1029952, 1035622, 1039402] [
  [(0,0,0),(20,0,1),(19,2,7),(18,14,21),(17,8,48),(16,8,91),(15,118,69),(14,60,93),(13,139,97),(12,4,137),(11,98,36),(10,178,113),(9,134,17),(8,57,88),(7,105,57),(6,150,104),(5,103,48),(4,1,133),(3,25,138),(2,85,184),(1,164,144),(0,0,81),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,7),(18,2,15),(17,45,18),(16,31,124),(15,93,54),(14,147,36),(13,52,2),(12,36,183),(11,75,22),(10,138,90),(9,90,130),(8,83,125),(7,149,99),(6,13,141),(5,33,165),(4,64,12),(3,165,98),(2,170,99),(1,134,110),(0,0,82),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,7),(18,12,9),(17,14,54),(16,49,5),(15,66,38),(14,87,127),(13,147,108),(12,72,29),(11,44,1),(10,101,56),(9,56,91),(8,113,156),(7,5,142),(6,48,6),(5,139,96),(4,122,84),(3,122,55),(2,64,5),(1,96,67),(0,0,83),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,65,5),(16,66,25),(15,128,104),(14,55,98),(13,9,149),(12,90,49),(11,30,192),(10,81,42),(9,107,159),(8,130,12),(7,112,67),(6,153,110),(5,6,160),(4,60,25),(3,102,31),(2,111,62),(1,167,149),(0,0,84),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,10,24),(16,37,89),(15,126,11),(14,136,45),(13,37,184),(12,105,107),(11,61,97),(10,32,76),(9,26,82),(8,147,51),(7,166,124),(6,16,158),(5,92,127),(4,41,78),(3,24,152),(2,53,116),(1,138,124),(0,0,85),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,7),(18,4,5),(17,30,12),(16,72,137),(15,19,61),(14,43,112),(13,182,145),(12,158,173),(11,17,78),(10,168,31),(9,43,104),(8,31,101),(7,130,88),(6,159,128),(5,73,121),(4,35,92),(3,142,92),(2,188,82),(1,173,157),(0,0,86),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,23,43),(16,11,145),(15,124,63),(14,69,144),(13,64,32),(12,121,161),(11,91,3),(10,185,107),(9,88,19),(8,2,86),(7,22,186),(6,56,27),(5,178,99),(4,18,129),(3,131,90),(2,193,169),(1,106,84),(0,0,87),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,7),(18,4,5),(17,21,12),(16,2,76),(15,37,34),(14,118,68),(13,131,117),(12,156,41),(11,104,100),(10,123,118),(9,64,8),(8,38,142),(7,4,168),(6,23,4),(5,136,130),(4,123,121),(3,33,4),(2,186,87),(1,146,136),(0,0,88),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,41,68),(16,33,126),(15,73,86),(14,28,129),(13,101,81),(12,17,108),(11,66,80),(10,59,78),(9,76,31),(8,80,33),(7,154,134),(6,163,146),(5,107,122),(4,118,135),(3,153,124),(2,129,48),(1,184,171),(0,0,89),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,9,37),(16,53,9),(15,49,67),(14,115,74),(13,5,176),(12,45,149),(11,34,65),(10,19,45),(9,42,150),(8,109,66),(7,6,176),(6,24,9),(5,37,64),(4,175,15),(3,111,83),(2,17,157),(1,148,139),(0,0,90),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_9 : checkRows orbitTable [1043182, 1045072, 1048852, 1062082, 1063972, 1073422, 1080982] [
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,46,5),(16,77,47),(15,25,53),(14,51,14),(13,111,93),(12,85,193),(11,2,48),(10,176,18),(9,156,108),(8,139,97),(7,42,25),(6,65,46),(5,140,177),(4,50,88),(3,64,40),(2,107,68),(1,111,102),(0,0,91),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,28,24),(16,90,67),(15,85,120),(14,25,132),(13,152,134),(12,99,21),(11,186,38),(10,155,8),(9,58,18),(8,155,115),(7,158,141),(6,166,151),(5,7,54),(4,171,29),(3,43,20),(2,155,125),(1,186,175),(0,0,92),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,66,61),(16,108,100),(15,60,102),(14,113,77),(13,68,50),(12,130,59),(11,157,23),(10,116,171),(9,16,132),(8,23,149),(7,8,184),(6,26,14),(5,111,171),(4,44,102),(3,2,164),(2,45,34),(1,150,141),(0,0,93),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,7),(18,12,9),(17,22,54),(16,29,74),(15,48,122),(14,42,23),(13,33,17),(12,67,14),(11,67,162),(10,169,79),(9,101,79),(8,131,102),(7,48,41),(6,68,55),(5,117,32),(4,158,67),(3,32,17),(2,159,15),(1,114,109),(0,0,94),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,7,5),(16,40,93),(15,108,41),(14,16,138),(13,86,79),(12,83,30),(11,51,155),(10,151,64),(9,5,139),(8,145,122),(7,169,159),(6,169,161),(5,174,90),(4,98,7),(3,7,182),(2,6,71),(1,190,185),(0,0,95),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,7),(18,20,13),(17,63,29),(16,95,28),(15,119,75),(14,11,141),(13,136,130),(12,172,132),(11,173,117),(10,51,189),(9,138,120),(8,63,43),(7,174,167),(6,172,164),(5,75,16),(4,149,95),(3,89,74),(2,35,145),(1,192,188),(0,0,96),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,69,37),(16,134,99),(15,68,45),(14,37,30),(13,146,143),(12,40,26),(11,119,88),(10,166,136),(9,62,50),(8,116,105),(7,63,55),(6,70,67),(5,95,72),(4,80,47),(3,1,178),(2,14,160),(1,119,116),(0,0,97),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (forall_append (checkRows_sound orbitTable_ok rowChunk_6) (forall_append (checkRows_sound orbitTable_ok rowChunk_7) (forall_append (checkRows_sound orbitTable_ok rowChunk_8) (checkRows_sound orbitTable_ok rowChunk_9)))))))))

end A249609OrbitCert

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  A249609OrbitCert.all_rows
