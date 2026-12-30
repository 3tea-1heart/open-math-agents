import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificates for column 22.
   Uses 2^22-bit folded block division along shared <2>-orbits and
   compact data-driven arc verification for all 98 rows of H2. -/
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
  (33364895,1137577360257293,1), (45612095,48013243741418,0), (63982895,1629458946077918,1), (137466095,1523658001203293,1), (168084095,2015539587023918,0), (180331295,925975470508043,1), (186454895,1453124037953543,0), (198702095,363559921437668,1),
  (210949295,1417857056328668,0), (339544895,1768670715649793,1), (400780895,608572635884168,0), (443646095,10890105188918,0), (462016895,1592335807525418,0), (492634895,2084217393346043,1), (504882095,994653276830168,1), (547747295,396970746134918,1),
  (584488895,1416000899401043,1), (676342895,747784405456043,0), (737578895,1731547577097293,0), (792691295,44300929886168,0), (829432895,1063331083152293,1), (841680095,2117628218043293,0), (853927295,1028064101527418,0), (951904895,886996175027918,0),
  (982522895,1378877760848543,1), (1007017295,1343610779223668,0), (1043758895,218779681082918,1), (1086624095,1764958401794543,0), (1104994895,1202542852724168,1), (1129489295,1167275871099293,0), (1160107295,1659157456919918,1), (1196848895,534326358779168,1),
  (1227466895,1026207944599793,1), (1270332095,428525413904543,1), (1319320895,357991450654793,0), (1349938895,849873036475418,1), (1362186095,1904170171366418,1), (1380556895,1341754622296043,0), (1392804095,252190505780168,1), (1405051295,1306487640671168,1),
  (1484658095,1727835263242043,0), (1496905295,638271146726168,1), (1576512095,1059618769297043,1), (1594882895,497203220226668,0), (1625500895,989084806047293,1), (1649995295,953817824422418,1), (1747972895,812749897922918,0), (1760220095,1867047032813918,1),
  (1772467295,777482916298043,1), (1790838095,215067367227668,0), (1839826895,144533403977918,0), (1913310095,38732459103293,1), (1974546095,1022495630744543,0), (2023534895,951961667494793,1), (2048029295,916694685869918,0), (2078647295,1408576271690543,0),
  (2139883295,248478191924918,0), (2146006895,775626759370418,0), (2237860895,107410265425418,0), (2329714895,1583055022887293,0), (2390950895,422956943121668,1), (2415445295,387689961496793,1), (2421568895,914838528942293,1), (2446063295,879571547317418,0),
  (2464434095,317155998247043,0), (2476681295,1371453133138043,0), (2482804895,1898601700583543,1), (2513422895,246622034997293,0), (2556288095,1792800755708918,1), (2605276895,1722266792459168,0), (2617524095,632702675943293,0), (2648142095,1124584261763918,0),
  (2691007295,526901731068668,1), (2752243295,1510664902709918,1), (2770614095,948249353639543,1), (2782861295,2002546488530543,0), (2788984895,385833804569168,1), (2862468095,280032859694543,0), (2911456895,209498896444793,0), (2935951295,174231914819918,0),
  (3015558095,595579537390793,1), (3046176095,1087461123211418,0), (3064546895,525045574141043,1), (3156400895,2000690331602918,0), (3199266095,1403007800907668,1), (3260502095,242909721142043,0), (3291120095,734791306962668,0), (3309490895,172375757892293,1),
  (3333985295,137108776267418,1), (3352356095,1718554478603918,1), (3364603295,628990362088043,0), (3395221295,1120871947908668,1), (3413592095,558456398838293,1), (3425839295,1612753533729293,0), (3431962895,2139902101174793,1), (3505446095,2034101156300168,1),
  (3520755095,1208111323507043,1), (3523816895,1471685607229793,0), (3536379000,1,1)
])
private lemma orb0_ok : OrbitValid orb0 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (2143861251406875, 1793102897435651, [
  (51735695,2099789017372993,1), (60921095,1247812987593118,1), (61236000,633004817670026,0), (97977600,1223262720654776,0), (101039400,200520253533401,0), (106848095,1275655341507493,1), (153090000,2108649575131901,0), (162275400,1184283425174651,1),
  (183708000,456669909545651,0), (214326000,948551495366276,1), (251067600,1538809398351026,0), (269123495,1945727992380118,1), (290556095,1387024757164993,1), (305865095,681685124667493,1), (315365400,1499830102870901,1), (342921600,870592904406026,1),
  (351792095,709527478581868,1), (376286495,1296073067711368,1), (403842695,884006229778618,0), (413028095,32030199998743,0), (428337095,1470551818908118,0), (437522495,618575789128243,1), (437837400,1323495194746526,0), (459270000,595881679117526,1),
  (468455400,1815376780567151,0), (496011600,1186139582102276,0), (514067495,1379600129454493,1), (520506000,1579644850758776,0), (602859695,290036012938618,1), (618483600,1009804673977901,0), (664095695,1756399985762368,0), (682466495,52447926202618,1),
  (697775495,1490969545111993,0), (710337600,341588180032901,0), (713399400,1462706964318401,1), (725331695,1078902707179243,0), (756264600,7479933060401,0), (786882600,499361518881026,1), (789629495,1546654252940743,1), (805253400,794490470373401,1),
  (850865495,869156974357618,0), (857304000,558758540565026,1), (866174495,163817341860118,0), (893730695,1895611755334243,0), (902916095,1043635725554368,0), (909354600,323026610756651,0), (958343400,1110037148069651,0), (1016202695,540617198167993,0),
  (1025388095,1832502419794993,0), (1062444600,638573288452901,0), (1080815400,933702239945276,1), (1095809495,303029111431993,0), (1102248000,206088724316276,0), (1123680600,1622336460094151,0), (1153983695,624144259911118,0), (1184916600,462238380328526,0),
  (1215534600,954119966149151,0), (1233590495,386556173175118,0), (1276455695,1413010954151743,0), (1285956000,1013516987833151,1), (1307388600,285903472204151,0), (1322382695,1440853308066118,0), (1337691695,735513675568618,1), (1356377400,1072914009517151,1),
  (1377810000,345300493888151,0), (1386995400,1564795595337776,1), (1399242600,1761548229666026,0), (1401989495,1203265221330118,0), (1408113095,1349901618612493,1), (1408428000,837182079708776,1), (1448231400,404697515572151,0), (1460478600,601450149900401,0),
  (1478534495,1964289561656368,1), (1500282000,168965585763776,0), (1524461495,1992131915570743,1), (1552332600,2077094907362276,0), (1567326695,874725445140493,0), (1591821095,1461271034269993,0), (1592136000,1644610343225651,0), (1628562695,197228166557368,1),
  (1643871695,1635749785466743,0), (1646933495,637137358404493,1), (1662242495,2075658977313868,1), (1674804600,1900759999237901,0), (1698984095,811616109601243,1), (1705422600,248780333651651,1), (1708169495,2103501331228243,0), (1714293095,106276477103743,0),
  (1723793400,543909285144026,1), (1754411400,1035790870964651,1), (1766658600,1232543505292901,0), (1775529095,1572640449927493,0), (1775844000,308177355335651,1), (1785029400,1527672456785276,1), (1806462000,800058941156276,1), (1827894600,72445425527276,0),
  (1845950495,43167141564493,1), (1891877495,71009495478868,0), (1919748600,1548090182989151,0), (1928934000,623724033031901,1), (1950366600,2039971768809776,0), (1968422495,832033835805118,1), (1990170000,1607487204673151,0), (1999355400,683121054715901,1),
  (2020473095,1006512587001868,1), (2029658495,154536557221993,0), (2042220600,1371755274864776,0), (2060591400,1666884226357151,1), (2072838600,1863636860685401,1), (2075585495,182378911136368,1), (2091209400,14904560770901,1), (2103456600,211657195099151,1),
  (2118450695,1208833692112993,1), (2152130495,943403251462618,1), (2188872095,1823221635156868,1), (2198057495,971245605376993,0), (2204181095,1117882002659368,1), (2213366495,265905972879493,1), (2244299400,330451238467151,1), (2302158695,1320203107770493,0),
  (2317782600,1510967044436651,1), (2348400600,2002848630257276,1), (2381765495,1082615021034493,0), (2397074495,377275388536993,0), (2439939695,1403730169513618,0), (2470872600,1826513722132901,0), (2480058000,902147572175651,0), (2501175695,726232890930493,1),
  (2510361095,2018118112557493,1), (2556288095,2045960466471868,1), (2562411695,48735612347368,0), (2562726600,1158297228187901,0), (2571597095,1340620833974368,1), (2571912000,233931078230651,1), (2608338695,76577966261743,0), (2623647695,1515099585171118,0),
  (2626709495,516487158108868,1), (2633148000,1217694249871901,1), (2642333400,293328099914651,0), (2663766000,1709575835692526,0), (2672951400,785209685735276,1), (2687945495,1982851130932618,1), (2703569400,1277091271555901,1), (2734187400,1768972857376526,1),
  (2739996095,13468630722493,0), (2746434600,1965725491704776,0), (2764490495,600014219851993,0), (2786238000,1533240927568151,0), (2801232095,1479832603546243,0), (2810417495,627856573766368,1), (2853282695,1654311354742993,0), (2868906600,1789390583580401,0),
  (2877777095,96995692465618,1), (2878092000,865024433623151,0), (2932889495,1416723268006993,0), (2960760600,1121174089635401,0), (2984940095,1591202019203743,1), (3000249095,885862386706243,0), (3009434495,33886356926368,1), (3025058400,1082194794155276,0),
  (3031182000,1180571111319401,0), (3052614600,452957595690401,0), (3055676400,1574076379975901,1), (3061485095,208365108123118,0), (3061800000,1672452697140026,0), (3113850600,1436720767331651,0), (3116597495,1528092683664493,1), (3144468600,1928602353152276,0),
  (3168648095,1702571434861243,1), (3177833495,850595405081368,1), (3183957095,997231802363743,0), (3205389695,438528567148618,0), (3205704600,768504273386651,0), (3214890000,1987999374836276,0), (3236322600,1260385859207276,1), (3266625695,1904892539972368,1),
  (3276126000,827901295070651,1), (3306429095,1786098496604368,1), (3306744000,1319782880891276,0), (3315614495,934122466824493,0), (3328176600,592169365262276,0), (3361541495,961964820738868,0), (3367980000,159684801125651,0), (3392474400,553190069782151,1),
  (3404406695,1988419601715493,0), (3422777495,284467542155743,1), (3429216000,1143447972766901,0), (3465642695,1310922323132368,1), (3484013495,1750831514979493,0), (3490137095,1897467912261868,0), (3499322495,1045491882481993,1), (3511884600,1399597628779151,1),
  (3520755095,486788647266868,1), (3521070000,475231478821901,0), (3536064095,1925310266176243,0), (3536379000,1793102897435651,1)
])
private lemma orb1_ok : OrbitValid orb1 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (79402268570625, 47885654967841, [
  (478895,65057165900663,0), (1701000,68509620830341,1), (1953095,17690790969788,0), (2293295,6760089062663,0), (3855600,31111496066341,0), (3969000,16605973409716,0), (5103000,30355283984716,0), (5581895,59901174435038,0),
  (6350400,29599071903091,0), (6715895,23465501411288,0), (6829295,19821934108913,1), (7257600,72359427791341,1), (8190095,55501395051038,0), (9097295,26352856632038,1), (9752400,70847003628091,1), (10659600,34205090945716,0),
  (10684895,54745182969413,1), (11453400,12068700919966,1), (11592095,25596644550413,0), (11907000,33448878864091,1), (12159095,7378808038538,1), (13154400,32692666782466,1), (14200295,21196865166413,0), (14855400,53316632644966,0),
  (16695095,20440653084788,1), (17829095,63407248631663,1), (19391400,28911606374341,0), (20525400,42660916949341,0), (22680000,5262792185341,0), (22793400,70159538099341,0), (24066095,21815584142288,0), (24292895,14528449537538,0),
  (24406295,10884882235163,1), (24834600,47266935991966,1), (25767095,46564343177288,0), (26674295,17415804758288,1), (27669600,2237943858841,0), (27783000,67134689772841,0), (27808295,60382400305163,1), (28236600,9112599146341,0),
  (28942295,23946727281413,0), (29169095,16659592676663,1), (30164400,725519695591,1), (30529895,52339053618788,1), (31071600,43485875583841,1), (31865400,21349485558091,1), (33138095,47939274234788,1), (33906600,77859152021341,0),
  (34045295,18790735815788,0), (34473600,5331538738216,0), (35154000,77102939939716,0), (35632895,47183062153163,1), (35721000,4575326656591,0), (36855000,18324637231591,0), (36968400,3819114574966,1), (37422000,25199292519091,1),
  (39034895,17278311652538,1), (39803400,38192391012466,1), (40509095,49314205292288,1), (42411600,22174444192591,0), (43205400,38054166841,1), (43911095,19409454791663,0), (44112600,42798410055091,0), (45813600,63422375917591,0),
  (46405895,18653242710038,1), (46746095,7722540802913,1), (47061000,62666163835966,1), (47880095,50689136349788,0), (51483600,52766660221966,0), (52416095,63750981396038,0), (52756295,52820279488913,1), (53776895,20028173767538,1),
  (54885600,14612323376341,1), (54999000,106800719716,0), (55024295,59351202012038,0), (55679400,71878201921216,0), (56246400,78752857208716,1), (56700000,20730766582216,0), (57292295,65882124535163,1), (57519095,58594989930413,1),
  (57859295,47664288023288,1), (58287600,55860255101341,1), (58879895,14872182301913,1), (59081400,33723865075591,0), (59535000,55104043019716,1), (59787095,65125912453538,1), (60013895,57838777848788,0), (60127295,54195210546413,0),
  (61488095,10472402917913,0), (62395295,60726133069538,1), (62483400,74971796800591,1), (63390600,38329884118216,1), (63529295,24290460045788,0), (63617400,9318838804966,1), (64638000,37573672036591,0), (65116895,52682786383163,0),
  (65230295,49039219080788,1), (65885400,36817459954966,0), (66364295,12603546057038,1), (67019400,50566770529966,0), (67725095,48283006999163,1), (68632295,19134468580163,1), (68859095,11847333975413,0), (69627600,34548823710091,0),
  (69766295,62101064127038,1), (70219895,47526794917538,0), (70421400,12412433684341,1), (70875000,33792611628466,0), (71353895,11091121893788,0), (72122400,33036399546841,1), (72462600,68922100147591,1), (73735295,13978477114538,0),
  (74755895,60588639963788,1), (75411000,9387585357841,0), (75864600,30767763301966,1), (76658400,8631373276216,0), (77137295,63475995184538,0), (77364095,56188860579788,0), (78838295,8822485648913,0), (80514000,71259482945341,1),
  (80766095,26284110079163,0), (81333095,8066273567288,1), (82101600,26986702893841,1), (82895400,4850312868091,1), (83260895,25527897997538,0), (83349000,26230490812216,1), (83374295,21884330695163,1), (83827895,7310061485663,1),
  (86209295,10197416706413,0), (86297400,46098244593091,0), (87204600,9456331910716,0), (87343295,53164012253288,1), (87885000,1825464541591,0), (88452000,8700119829091,1), (88477295,16728339229538,0), (88704095,9441204624788,0),
  (89699400,7943907747466,1), (89838095,52407800171663,0), (90745295,23259261752663,1), (90833400,21693218322466,1), (91740600,64453574210716,0), (93101400,49191839472466,1), (94235400,62941150047466,0), (94374095,65469645217913,1),
  (94689000,4919059420966,0), (95734895,21746837589413,0), (95936400,4162847339341,0), (98116295,24634192810163,0), (98569895,10059923600663,0), (99225000,59916301720966,1), (99792000,66790957008466,0), (100837895,16590846123788,0),
  (100951295,12947278821413,0), (102085295,55913874368288,1), (102627000,21761964875341,0), (103446095,12191066739788,0), (103874400,21005752793716,0), (104353295,62444796891413,0), (104580095,55157662286663,0), (105462000,56135241312841,0),
  (105714095,18721989262913,0), (105940895,11434854658163,1), (106709400,55379029231216,0), (108410400,76002995093716,1), (108864000,17980904467216,1), (109456295,57288805425788,1), (110111400,17224692385591,1), (111018600,59985048273841,0),
  (113311895,12809785715663,0), (113853600,14956056140716,0), (113967000,450533484091,0), (114559295,52132813960163,1), (115214400,79096589973091,1), (115353095,26627842843538,0), (115554600,35580022003216,0), (116827295,58663736483288,0),
  (116915400,20318287264966,0), (117054095,51376601878538,0), (118049400,34067597839966,1), (118414895,7653794250038,1), (119095295,65194659006413,1), (119322095,57907524401663,0), (119548895,50620389796913,0), (119662295,46976822494538,1),
  (119750400,54691563702466,1), (120204000,76071741646591,0), (123039000,31042749513466,0), (123492600,52422927457591,0), (124198295,60038667540788,0), (124286400,30286537431841,0), (127688400,71534469156841,1), (128142000,13512378530341,1),
  (128167295,11916080528288,1), (129301295,54882676075163,1), (130321895,22090570353788,0), (130977000,47885654967841,0)
])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (54970801318125, 50559628830181, [
  (3061800,4441268243806,0), (4788095,53454308287283,1), (5103000,10342895398306,1), (7144200,16244522552806,1), (30303095,50360713407908,1), (37762200,49798128552181,0), (55818095,47267118528533,1), (66024095,2053039522283,1),
  (66339000,22479306078931,0), (68380200,28380933233431,1), (71442000,37233373965181,1), (73483200,43135001119681,0), (76230095,11809761834158,0), (83689200,17672335574056,1), (89812800,35377217037556,1), (96642095,31323206457908,0),
  (101745095,8716166954783,1), (104101200,21717805800931,0), (114307200,51225941573431,1), (117054095,50836651081658,1), (132363095,37986333890408,0), (134719200,300610482181,1), (142569095,47743056202283,1), (147987000,38661186986431,0),
  (152775095,2528977196033,1), (160234200,19100148595306,1), (162981095,12285699507908,0), (168084095,44649461322908,1), (178605000,17243991667681,0), (180646200,23145618822181,1), (196975800,15387834740056,0), (199017000,21289461894556,0),
  (201058200,27191089049056,1), (203805095,51312588755408,0), (208908095,28705549252283,1), (214326000,10580864235181,1), (219114095,38462271564158,1), (222490800,34187372853181,1), (224217095,15855232061033,1), (239526095,3004914869783,0),
  (244629095,35368676684783,0), (267397200,54081567615931,1), (270144095,32275081805408,1), (273520800,16815647761306,0), (280350095,42031804117283,1), (280665000,37471342802056,1), (288829800,6107050101931,0), (299035800,35615185874431,0),
  (300762095,6574447422908,1), (311283000,16054147483306,0), (316071095,48694931549783,1), (321174095,26087892046658,0), (321489000,45562283255806,1), (329653800,14197990555681,0), (346689095,22994297167283,1), (347004000,9391020050806,0),
  (356895095,32751019479158,0), (367416000,13436490277681,1), (375580800,37042998895681,1), (379663200,48846253204681,0), (382410095,29657424599783,1), (389869200,23383587659056,1), (392616095,39414146911658,0), (395992800,41088469122556,0),
  (407925095,26563829720408,1), (413028095,3956790217283,1), (433440095,23470234841033,0), (433755000,40326968844556,1), (435796200,46228595999056,1), (438543095,863195337908,0), (443646095,33226957152908,1), (453852095,42983679464783,0),
  (454167000,44372439071431,1), (458955095,20376639961658,1), (462331800,13008146371306,0), (466414200,24811400680306,0), (474264095,7526322770408,0), (479367095,39890084585408,0), (484470095,17283045082283,0), (487846800,31807684484431,0),
  (489888000,37709311638931,0), (494676095,27039767394158,0), (500094000,12246646093306,0), (512341200,47656409020306,0), (515088095,46553212017908,1), (522547200,22193743474681,0), (530397095,33702894826658,1), (532753200,51701879247181,0),
  (535500095,11095855323533,1), (538876800,14435959392556,1), (540603095,43459617138533,0), (542959200,26239213701556,0), (551124000,49845722319556,0), (553165200,776548155931,1), (581427095,27515705067908,1), (591633095,37272427379783,1),
  (596736095,14665387876658,1), (597051000,17719929341431,0), (606942095,24422110188533,0), (607257000,47228065113931,1), (609298200,53129692268431,0), (617148095,34178832500408,0), (627354095,43935554812283,0), (642663095,31085237621033,0),
  (642978000,40564937681431,0), (647766095,8478198117908,0), (651142800,9200644981306,0), (668178095,27991642741658,0), (673281095,5384603238533,0), (693693095,24898047862283,1), (697069800,32045653321306,0), (711358200,18386242084681,1),
  (719208095,21804452982908,1), (727687800,10628458002556,0), (729414095,31561175294783,0), (741976200,51939848084056,0), (744723095,18710858103533,1), (754929095,28467580415408,0), (758305800,44182064001931,0), (760032095,5860540912283,0),
  (775656000,39375093497056,1), (780444095,25373985536033,0), (783820800,8010800796931,0), (787903200,19814055105931,0), (804232800,12056271023806,0), (805959095,22280390656658,0), (808315200,23859525332806,1), (818521200,53367661105306,1),
  (826371095,41793835280408,0), (833830200,42659063445931,1), (836577095,51550557592283,1), (841680095,28943518089158,1), (841995000,11294770745806,1), (844036200,17196397900306,0), (851886095,38700240401033,0), (854242200,46704533672806,0),
  (856989095,16093200897908,1), (860365800,9438613818181,1), (862092095,48456962712908,1), (862407000,15340240972681,0), (867195095,25849923209783,0), (872298095,3242883706658,1), (874654200,50750003899681,1), (884860200,25287338354056,1),
  (887607095,45363367833533,1), (908019095,9906011139158,0), (910375200,44086876467181,0), (913122095,42269772954158,1), (916498800,6820956612556,0), (918540000,12722583767056,1), (923328095,52026495266033,0), (930787200,48132346694056,1),
  (949158000,46276189766431,1), (951199200,52177816920931,1), (959049095,3718821380408,1), (961405200,26715151375306,1), (969255095,13475543692283,1), (969570000,50321659993306,0), (972631800,4203299406931,0), (1005291000,43658532560806,0),
  (1010079095,52502432939783,0), (1015182095,29895393436658,1), (1025388095,39652115748533,0), (1030491095,17045076245408,0), (1035594095,49408838060408,1), (1035909000,22241337242056,0), (1040697095,26801798557283,1), (1045800095,4194759054158,1),
  (1056006095,13951481366033,1), (1063465200,46942502509681,0), (1071630000,15578209809556,0), (1079794800,39184718427556,1), (1081836000,45086345582056,1), (1096830095,52978370613533,0), (1107036095,7764291607283,1), (1109392200,14816709531556,0),
  (1125721800,7058925449431,1), (1127448095,27277736231033,1), (1129804200,18862179758431,0), (1146133800,11104395676306,1), (1156339800,40612531448806,0), (1163169095,33940863663533,1), (1168587000,21051493057681,0), (1170628200,26953120212181,1),
  (1178793000,50559628830181,1)
])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (14012165041875, 13306909349128, [
  (850500,3783489818503,1), (2236595,13027715712254,1), (2576795,3225266055254,1), (3402000,3237561310378,0), (5103000,12215052332878,1), (5298395,8878659050504,0), (5953500,2691632802253,0), (6804000,7180378313503,0),
  (7339595,6112621276004,1), (7654500,11669123824753,0), (7849895,5421111832379,1), (8190095,9630827217254,1), (9355500,6634449805378,0), (10206000,11123195316628,1), (10401395,1963564614254,1), (11056500,1599775786003,1),
  (12442595,13209691881629,0), (14994095,9752144663504,0), (16159500,507918769753,0), (20437295,7046765612129,1), (20607395,2145540783629,0), (20947595,6355256168504,1), (22113000,3904807264753,1), (22963500,8393552776003,1),
  (23814000,12882298287253,1), (24009395,2206199506754,1), (27216000,2812950248503,0), (28261895,5785064171129,1), (28917000,11790441271003,0), (28942295,192329899004,1), (29112395,9303270112379,0), (29452595,13512985497254,1),
  (31468500,11244512762878,0), (31493795,10746947722754,1), (31663895,5845722894254,1), (32319000,1721093232253,0), (34045295,7289400504629,0), (34215395,2388175676129,1), (35721000,5663910235378,1), (38808095,10176755725379,0),
  (39318395,9485246281754,0), (41674500,9060798730378,1), (41869895,6027699063629,1), (43375500,4026124711003,0), (44761595,6779867230379,0), (45076500,13003615733503,0), (45927000,3480196202878,1), (46802795,4013829455879,1),
  (47653295,7532035397129,0), (50179500,11911758717253,1), (50374895,13185428392379,0), (51880500,6877084697878,0), (52075895,6209675233004,0), (52416095,10419390617879,0), (53581500,1842410678503,1), (54432000,6331156189753,1),
  (56133000,1296482170378,0), (58684500,750553662253,0), (63787500,13670861687878,1), (63812795,4317123071504,1), (64638000,4147442157253,1), (66339000,13124933179753,1), (67189500,3601513649128,1), (68040000,8090259160378,0),
  (68065295,7895987735879,0), (68235395,2994762907379,1), (68890500,12579004671628,1), (69741000,3055585141003,0), (71442000,12033076163503,1), (72292500,2509656632878,0), (73678595,289383856004,0), (73993500,11487147655378,0),
  (74018795,4499099240879,1), (74188895,13610039454254,0), (77395500,1417799616628,1), (79291895,6694945018004,0), (79632095,10904660402879,1), (81648000,9849362131003,0), (81673295,8138622628379,0), (81843395,3237397799879,1),
  (82498500,325942600378,1), (82523795,11656828569629,1), (84224795,4681075410254,1), (84735095,3989565966629,1), (85245395,3298056523004,0), (85900500,4268759603503,0), (86751000,8757505114753,0), (87601500,13246250626003,0),
  (88452000,3722831095378,0), (89302500,8211576606628,1), (90153000,12700322117878,0), (90348395,10395127128629,1), (91854000,7665648098503,0), (95256000,11608465101628,0), (96957000,6573791082253,1), (97492595,713994917879,1),
  (98343095,4232200859129,0), (99508500,6027862574128,0), (100044095,11268612741629,0), (100359000,10516608085378,1), (100384295,1466163084629,0), (102060000,5481934066003,0), (102935795,12020780908379,0), (103761000,447260046628,0),
  (105462000,9424751069128,1), (105487295,8563233690254,0), (105657395,3662008861754,1), (108208895,204461643629,1), (108864000,13367568072253,1), (110760395,10759079467379,0), (113116500,7786965544753,0), (113311895,7301532249254,1),
  (113967000,12275711056003,0), (117054095,11571906357254,1), (117369000,2206363017253,1), (119265395,3904643754254,0), (119605595,8114359139129,1), (120771000,6149180020378,1), (121621500,10637925531628,1), (121646795,5348321364629,0),
  (121816895,447096536129,1), (123322500,5603251512253,0), (123858095,11693223803504,1), (127260095,11753882526629,1), (129276000,9000140007253,0), (130321895,7604825864879,0), (132873395,4147278646754,1), (135424895,689731428629,1),
  (139482000,6816425974753,1), (140017595,8478311477879,1), (140332500,11305171486003,1), (144585000,5724568958503,0), (145120595,1563217041629,0), (145435500,10213314469753,1), (145630895,871707598004,0), (146286000,689894939128,1),
  (147136500,5178640450378,1), (148837500,143966431003,0), (150733895,7968778203629,0), (151074095,12178493588504,0), (153625595,8720946370379,1), (153965795,12930661755254,1), (154135895,8029436926754,0), (155666795,5954908595879,0),
  (156517295,9473114537129,0), (156687395,4571889708629,1), (157342500,2994926417878,1), (158193000,7483671929128,0), (159043500,11972417440378,1), (159068795,6015567319004,1), (159238895,1114342490504,1), (159579095,5324057875379,1),
  (161595000,11426488932253,0), (161790395,11668960314254,1), (163831595,8902922539754,1), (164146500,10880560424128,0), (164997000,1357140893503,0), (166698000,10334631916003,0), (167548500,811212385378,0), (168399000,5299957896628,1),
  (168934595,1987828103504,1), (171826295,2739996270254,0), (171996395,11850936483629,0), (172846895,1356977383004,1), (174352500,8696846391628,1), (174547895,8393389265504,0), (175228295,2800654993379,1), (175398395,11911595206754,0),
  (176929295,9837066875879,0), (177439595,9145557432254,0), (177754500,12639663394753,0), (179650895,1478294829254,0), (180841595,9206216155379,1), (182202395,12032912653004,0), (182857500,11547806378503,1), (183708000,2024386847878,1),
  (185409000,11001877870378,0), (189661500,5421275342878,1), (190197095,5869986383504,1), (190537295,10079701768379,0), (191047595,9388192324754,1), (191387795,13597907709629,1), (192213000,4875346834753,0), (193599095,5930645106629,0),
  (196465500,13306909349128,0)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (14012165041875, 3298142635184, [
  (340200,7507858020059,0), (535595,6987031810912,1), (4592700,11086722684434,0), (5443200,592763583809,0), (5638595,9898650520912,0), (6489095,10383920305912,0), (7994700,11147381407559,1), (9040595,11839729660912,0),
  (9355500,13974077905184,0), (10206000,3480118804559,0), (10546200,7689834189434,0), (10741595,12810269230912,1), (12417300,9825021243434,0), (12757500,22571586434,0), (14118300,2849268084059,1), (14968800,6367474025309,1),
  (15649200,774739753184,0), (15844595,1709722899037,0), (16695095,2194992684037,1), (17520300,2909926807184,0), (17860500,7119642192059,0), (18200700,11329357576934,0), (18396095,3165532254037,1), (19246595,3650802039037,0),
  (20097095,4136071824037,0), (21798095,5106611394037,0), (22963500,204547755809,1), (23499095,6077150964037,0), (23814000,3722753697059,0), (24349595,6562420749037,0), (25200095,7047690534037,0), (26050595,7532960319037,1),
  (26705700,4474921863809,1), (26901095,8018230104037,1), (28066500,7301618361434,1), (28406700,11511333746309,0), (29452595,9474039459037,1), (30277800,13646520800309,1), (30618000,3844071143309,1), (33679800,13707179523434,1),
  (33705095,11900388384037,0), (35380800,6731426364059,0), (35406095,12870927954037,0), (36571500,447182648309,1), (37957595,314572267162,0), (40509095,1770381622162,1), (41359595,2255651407162,0), (43911095,3711460762162,1),
  (44566200,8296421420684,0), (45076500,7604911977059,1), (47313095,5652539902162,1), (48988800,6974061256559,1), (49839300,10492267197809,0), (50519700,4899532925684,1), (53266595,9049428397162,1), (54117095,9534698182162,1),
  (54432000,4268682205184,1), (55622700,11996603531309,0), (57493800,119625543434,1), (58174200,8539056313184,0), (59220095,12446316892162,1), (60070595,12931586677162,1), (60385500,871793710184,1), (61576200,8599715036309,1),
  (61771595,13902126247162,0), (62622095,375230990287,0), (63472595,860500775287,0), (64323095,1345770560287,0), (66679200,1684620600059,1), (66874595,2801579915287,1), (68040000,4511317097684,0), (68575595,3772119485287,1),
  (69426095,4257389270287,1), (70276595,4742659055287,1), (75354300,3941125100309,0), (77080595,8624817335287,0), (79632095,10080626690287,0), (80482595,10565896475287,0), (81988200,8963667375059,0), (82183595,11536436045287,1),
  (83034095,12021705830287,1), (83859300,11098854429059,0), (83884595,12506975615287,1), (84539700,5506120156934,0), (86410800,7641307210934,0), (87091200,2048572938809,0), (88962300,4183759992809,1), (89302500,8393475377684,0),
  (89642700,12603190762559,1), (90688595,2376968853412,1), (91539095,2862238638412,1), (94090595,4318047993412,0), (94941095,4803317778412,0), (95256000,4996586882684,0), (95596200,9206302267559,0), (96642095,5773857348412,0),
  (98147700,5748755049434,1), (98343095,6744396918412,0), (100044095,7714936488412,0), (100359000,12093657488309,0), (100894595,8200206273412,0), (101719800,908188944059,0), (102570300,4426394885309,0), (104296595,10141285413412,1),
  (105147095,10626555198412,0), (106652700,12906484378184,1), (106848095,11597094768412,1), (109204200,9448937160059,0), (111755700,5991389941934,1), (113116500,8818086439559,1), (113967000,12336292380809,1), (114502595,1952357791537,0),
  (115668000,5360539221434,1), (117054095,3408167146537,0), (117904595,3893436931537,1), (118729800,1211482559684,0), (120456095,5349246286537,1), (121961700,6173366111309,1), (122157095,6319785856537,1), (122982300,4790347224059,1),
  (125559095,8260864996537,1), (127064700,13270436716934,1), (128935800,1393458729059,1), (129811595,10687213921537,0), (130466700,13331095440059,0), (131512595,11657753491537,1), (132678000,5663832837059,0), (133018200,9873548221934,0),
  (133213595,12628293061537,0), (134064095,13113562846537,0), (135229500,2206285618934,1), (135569700,6416001003809,1), (136590300,5032982116559,0), (137440800,8551188057809,0), (137466095,1042476944662,1), (138121200,2958453785684,1),
  (138316595,1527746729662,0), (139141800,1575434898434,0), (139482000,5785150283309,0), (140868095,2983556084662,0), (142884000,5845809006434,0), (147672095,6865714364662,1), (148327200,3140429955059,0), (148522595,7350984149662,0),
  (149177700,6658635896309,0), (150878700,13695047778809,0), (151074095,8806793504662,0), (151729200,3201088678184,0), (151924595,9292063289662,1), (155301300,12372687614684,1), (155641500,2570237957684,0), (155981700,6779953342559,0),
  (157852800,8915140396559,1), (158533200,3322406124434,1), (158728595,13174221569662,1), (160404300,5457593178434,0), (160429595,132596097787,0), (160744500,9667308563309,0), (161280095,617865882787,1), (162130595,1103135667787,1),
  (162981095,1588405452787,0), (166698000,6270420068309,1), (168934595,4985293947787,0), (169249500,2812872850184,0), (170635595,5955833517787,0), (172336595,6926373087787,1), (175203000,13428149397059,0), (176563800,2242680852809,1),
  (178094700,168152521934,1), (178290095,10323261582787,0), (179455500,2994849019559,0), (180646200,10722770345684,1), (180841595,11779070937787,0), (182542595,12749610507787,0), (183197700,7265223127559,1), (184558500,10091919625184,0),
  (185944595,678524605912,1), (186795095,1163794390912,1), (187645595,1649064175912,1), (188496095,2134333960912,1), (193063500,3237483912059,1), (193403700,7447199296934,1), (193599095,5045952670912,1), (196150595,6501762025912,1),
  (196465500,3298142635184,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (126109485376875, 27147729108392, [
  (22963500,54990083022767,1), (25710395,33400042426606,0), (30618000,106307362786517,1), (34895795,11453716399981,1), (57859295,19642644021856,1), (61236000,59357511087767,0), (68890500,110674790851517,1), (76230095,101859477345481,1),
  (76545000,35882585238392,0), (91854000,12407659389017,0), (103786295,36020499265606,1), (107163000,115042218916517,1), (130126500,16775087454017,0), (145120595,316774834231,1), (145435500,119409646981517,1), (149713295,52398354509356,1),
  (163491395,82533608157856,0), (168084095,8505702456106,0), (176053500,72459795282767,0), (195640295,68776209753106,0), (206671500,25509943584017,0), (214011095,24883557699856,0), (229635000,53352297498392,0), (252598500,81194651412767,0),
  (255345395,115289318645356,1), (259938095,41261412943606,1), (260253000,6402445799642,0), (267907500,57719725563392,0), (275562000,109037005327142,1), (278308895,123478246267231,1), (282901595,49450340565481,1), (287494295,101531920240606,1),
  (290871000,85562079477767,1), (301272395,5557688512231,1), (305865095,57639268187356,1), (306180000,62087153628392,1), (313834500,113404433392142,1), (324235895,13746616134106,0), (328828595,65828195809231,1), (329143500,89929507542767,1),
  (333421295,117909775484356,1), (344452500,66454581693392,0), (347199395,21935543755981,1), (393126395,38313398999731,0), (397719095,90394978674856,0), (428652000,397232210267,1), (443646095,106772833918606,1), (448238795,32744928216856,0),
  (451615500,28239586124642,0), (466609595,114961761540481,0), (466924500,4764660275267,1), (484980395,71069109487231,1), (494165795,49122783460606,0), (507943895,79258037109106,1), (528160500,36974442254642,1), (530907395,87446964730981,1),
  (540092795,65500638704356,0), (551124000,64816796169017,0), (574087500,92659150083392,0), (604390595,37985841894856,1), (627354095,46174769516731,0), (631946795,98256349191856,1), (635323500,124868932062767,0), (642978000,50076726449642,0),
  (645724895,2282117463481,0), (665941500,77919080364017,0), (668688395,10471045085356,0), (673281095,62552624760481,1), (677873795,114634204435606,1), (688905000,105761434278392,0), (700837295,122823132057481,1), (704214000,82286508429017,0),
  (714615395,26848900329106,0), (727177500,110128862343392,0), (750141000,11861730880892,1), (757795500,63179010644642,0), (760542395,43226755572856,1), (765135095,95308335247981,0), (773104500,39704084795267,0), (788413500,16229158945892,0),
  (796068000,67546438709642,1), (819031500,95388792624017,0), (838618295,45847212411856,0), (849649500,48438940925267,0), (852396395,75982466060356,0), (861581795,54036140033731,0), (864958500,24964015075892,0), (879952595,10143487980481,0),
  (887922000,52806368990267,1), (895576500,104123648754017,0), (898323395,92360321304106,0), (903231000,29331443140892,0), (910885500,80648722904642,1), (921286895,100549248925981,1), (925879595,26521343224231,1), (926194500,57173797055267,0),
  (941503500,33698871205892,1), (953435795,86791850521231,0), (956812500,10223945356517,0), (964467000,61541225120267,1), (994770095,51088126089856,1), (995085000,14591373421517,0), (999362795,103169705764981,0), (1040697095,67465981333606,0),
  (1048666500,121593361014017,0), (1063975500,98118435164642,1), (1068253295,1627003253731,0), (1082031395,31762256902231,1), (1104994895,39951184524106,0), (1109587595,92032764199231,0), (1109902500,27693657616517,1), (1127958395,48140112145981,1),
  (1183070795,42571641363106,1), (1186447500,36428513746517,0), (1201441595,124788474686731,1), (1219812395,80895822633481,1), (1228997795,58949496606856,0), (1232374500,92113221575267,0), (1240029000,17321015962142,1), (1242775895,89084750255356,1),
  (1247683500,68638295725892,1), (1251961295,67138424228731,0), (1265739395,97273677877231,1), (1270332095,23245772175481,1), (1285956000,73005723790892,0), (1308919500,100848077705267,0), (1311666395,113651533120981,1), (1316574000,26055872092142,1),
  (1331883000,2580946242767,1), (1362186095,56001482662981,1), (1370155500,6948374307767,0), (1380556895,12108830609731,1), (1385464500,109582933835267,1), (1393119000,34790728222142,0), (1400773500,86108007985892,1), (1403520395,20297758231606,1),
  (1408113095,72379337906731,0), (1416082500,62633082136517,1), (1431391500,39158156287142,0), (1439046000,90475436050892,0), (1449447395,36675613475356,1), (1454355000,67000510201517,0), (1472410895,44864541097231,1), (1495374395,53053468719106,1),
  (1499967095,105135048394231,0), (1515591000,99210292180892,1), (1518337895,61242396340981,1), (1530900000,75735366331517,0), (1550486795,47484997936231,1), (1569172500,80102794396517,0), (1584481500,56627868547142,1), (1591821095,11781273504856,0),
  (1592136000,107945148310892,0), (1599790500,33152942697767,0), (1607445000,84470222461517,1), (1610191895,93998106828481,1), (1622754000,60995296612142,1), (1633155395,102187034450356,1), (1637748095,28159128748606,0), (1638063000,37520370762767,1),
  (1642340795,80240708423731,1), (1653372000,14045444913392,1), (1656118895,110375962072231,0), (1665304295,88429636045606,1), (1668681000,116680004440892,0), (1679082395,118564889694106,0), (1683990000,93205078591517,1), (1702045895,644331939106,0),
  (1706953500,121047432505892,0), (1711231295,104807491289356,0), (1714608000,46255226892767,1), (1725009395,8833259560981,1), (1729602095,60914839236106,0), (1737571500,74097580807142,1), (1752565595,69103766857981,1), (1752880500,50622654957767,1),
  (1760535000,101939934721517,0), (1768189500,27147729108392,1)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (126109485376875, 36628632662554, [
  (24179495,1379947458947,1), (31833995,88728508758947,0), (41334300,101812496532679,1), (50519700,4200479279929,1), (73483200,12389406901804,1), (91854000,69384343150054,1), (100724495,118208648197697,1), (106848095,112421806011572,0),
  (119410200,28767262145554,0), (120626195,67874039748572,1), (135935195,116461676971697,1), (137466095,83487595080947,1), (160744500,93951126015679,1), (165337200,45145117389304,0), (179115300,24836576887054,1), (183708000,102140053637554,0),
  (184923995,70166939482697,1), (189516695,97354179187322,1), (192578495,31406015405822,0), (197171195,58593255110447,1), (198702095,25619173219697,1), (211264200,61522972633054,1), (229635000,118517908881304,0), (258407195,724833249197,0),
  (261468995,60886154844572,0), (269123495,22125230767697,1), (270969300,57592287374554,1), (275562000,8786278748179,1), (281370695,10551546395447,1), (293932800,65781214996429,1), (298525500,16975206370054,0), (303118200,94278683120554,1),
  (316896300,73970142618304,0), (321489000,25164133991929,0), (339859800,82159070240179,0), (342606695,78792609911072,1), (344452500,33353061613804,0), (349045200,110656538364304,1), (353322995,100193007429572,0), (357915695,1270761757322,0),
  (359446595,94406165243447,1), (362823300,90347997862054,0), (367101095,55645241166572,1), (408750300,106725853105804,0), (413343000,57919844479429,0), (419151695,69511825272947,1), (422213495,3563661491447,0), (428337095,123886304682197,0),
  (443646095,46364456528447,1), (459270000,74297699723179,0), (463862700,25491691096804,1), (482233500,82486627345054,0), (488042195,98991964711697,1), (489573095,66017882820947,1), (500604300,13372078216429,0), (503351195,21470116557947,1),
  (509789700,41869546340554,0), (511005695,108818677857947,0), (518660195,70057753781072,0), (520191095,37083671890322,0), (523567800,21561005838304,1), (546531300,29749933460179,0), (555716700,58247401584304,0), (566118095,56737098182822,1),
  (572241695,50950255996697,0), (582957995,72350653515197,1), (590612495,33589729438322,0), (620014500,5510707699429,0), (642978000,13699635321304,1), (644193995,14482231653947,1), (647570700,91003112071804,1), (648786695,41669471358572,0),
  (661348800,70694571569554,0), (664095695,90257108581697,1), (671750195,51496184504822,0), (684312300,78883499191429,0), (688905000,30077490565054,0), (693497700,107380967315554,0), (716461200,115569894937429,0), (730239300,95261354435179,1),
  (732986195,119737248020447,0), (743702495,15028160162072,0), (776166300,111639209678929,1), (780759000,62833201052554,0), (824840195,32934615228572,1), (827901995,93095936823947,1), (854242200,38593975291804,0), (868020300,18285434789554,1),
  (870767195,52588041521072,1), (877205700,46782902913679,1), (878421695,13827117444197,0), (879952595,106962520930322,1), (887607095,68201596853447,0), (893730695,62414754667322,1), (895576500,103777839161929,1), (901385195,23653830590447,0),
  (904446995,83815152185822,0), (913947300,34663290033304,0), (936910800,42852217655179,1), (941503500,120155694405679,1), (948843095,10333174992197,1), (964152095,58920812215322,1), (965682995,25946730324572,0), (969059700,79538613401179,0),
  (970275695,53133970029197,0), (971806595,20159888138447,0), (1010394000,18612991894429,1), (1014986700,95916468644929,0), (1056321000,34990847138179,0), (1083877200,120483251510554,1), (1097655300,100174711008304,0), (1101933095,117881091092822,1),
  (1109587595,79120167015947,1), (1111118495,46146085125197,1), (1120618800,108363638630179,0), (1125211500,59557630003804,0), (1126427495,94733722348322,1), (1131020195,121920962052947,0), (1132551095,88946880162197,0), (1143582300,116552566252054,1),
  (1176947195,15464902968572,1), (1178478095,108600306454697,0), (1187663495,36865300487072,1), (1192256195,64052540191697,1), (1198694700,35318404243054,1), (1199910695,25291616114822,0), (1217065500,92313340491304,0), (1235436300,23198791362679,1),
  (1244621700,51696259486804,1), (1258399800,31387718984554,0), (1262677595,60558597739697,0), (1264208495,27584515848947,1), (1267585200,59885187108679,1), (1270332095,21797673662822,0), (1271862995,114933077148947,1), (1276455695,16010831476697,1),
  (1281363300,39576646606429,1), (1285641095,70385310885947,0), (1285956000,116880123356929,0), (1327290300,55954501850179,0), (1331568095,90038737178447,1), (1337691695,84251894992322,1), (1339222595,51277813101572,1), (1353000695,6730046838572,1),
  (1360655195,94078608138572,1), (1377810000,23526348467554,1), (1396180800,80521284715804,1), (1406582195,113732034431072,0), (1419144300,88710212337679,0), (1423422095,3236104386572,0), (1423737000,39904203711304,1), (1431076595,90584665686572,0),
  (1432607495,57610583795822,0), (1465071300,105088067581429,0), (1484658095,71477167902197,0), (1488034800,113276995203304,1), (1498436195,26929401639197,1), (1509152495,48329799157697,0), (1510998300,121465922825179,1), (1513745195,75517038862322,1),
  (1515591000,72659914198804,0), (1521399695,36756114785447,0), (1533961800,3545365070179,1), (1566110700,40231760816179,0), (1597944695,27475330147322,0), (1607445000,105415624686304,1), (1625815800,36301075557679,1), (1639278995,19941516735197,1),
  (1643871695,47128756439822,0), (1645402595,14154674549072,1), (1648779300,44490003179554,0), (1653372000,121793479930054,0), (1657964700,72987471303679,1), (1660711595,62742311772197,0), (1671742800,52678930801429,1), (1680928200,81176398925554,1),
  (1694706300,60867858423304,1), (1714293095,43634813987822,1), (1715823995,10660732097072,1), (1717669800,69056786045179,1), (1726855200,97554254169304,0), (1728071195,125196533101697,1), (1737256595,53461527134072,1), (1740633300,77245713667054,0),
  (1743380195,47674684947947,0), (1745226000,28439705040679,0), (1746441995,107836006543322,1), (1752565595,102049164357197,1), (1768189500,36628632662554,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 2788105433689, [
  (2236595,991419748502,1), (5808695,2245655500502,0), (15309000,2956083436189,0), (15819300,374821464439,1), (30107700,2471746862314,1), (33679800,570795800689,1), (34385495,2578811872127,1), (37762200,2555735863564,0),
  (37957595,599471076002,1), (41334300,654784801939,0), (41529695,1853706828002,1), (46437300,710777469439,0), (51030000,114455560564,1), (54091800,794766470689,1), (55818095,403496739752,0), (59194800,850759138189,0),
  (63787500,254437229314,0), (71952300,990740806939,1), (81137700,3031673537314,0), (89302500,534400566814,0), (91343700,3143658872314,1), (91539095,11548067252,0), (92364300,1214711476939,1), (95111195,1265783819252,0),
  (105827495,1794914527127,0), (107163000,730374903064,0), (112971695,1069809483002,0), (115327800,1466678480689,1), (116858700,190045661689,0), (120430800,1522671148189,0), (123687995,1598940190877,0), (127260095,2853175942877,0),
  (129616200,330027330439,0), (130832195,873835146752,1), (133188300,1662652816939,1), (134719200,386019997939,1), (141548495,1402965854627,0), (142373700,470008999189,0), (142884000,1122323575564,0), (145120595,2657201606627,0),
  (148692695,677860810502,1), (153600300,1886623486939,1), (158193000,1290301578064,1), (159408995,1206991518377,1), (162981095,2461227270377,0), (166357800,2026605155689,1), (166553195,481886474252,0), (176053500,1486275914314,0),
  (176563800,2138590490689,1), (179115300,2166586824439,1), (181156500,1542268581814,1), (184413695,285912138002,1), (186259500,1598261249314,1), (188811000,1626257583064,1), (190852200,1001939340439,0), (193914000,1682250250564,0),
  (195129995,815042845877,0), (198506700,1085928341689,1), (202078800,2418553828189,1), (202274195,89937801752,0), (212990495,619068509627,1), (214836300,2558535496939,0), (216562595,1873304261627,1), (219939300,2614528164439,1),
  (220134695,3127540013627,0), (230850995,423094173377,0), (232696800,2754509833189,0), (234423095,1677329925377,0), (240351300,2838498834439,0), (248711495,227119837127,1), (252088200,1673851350439,1), (252283595,1481355589127,1),
  (253108800,2978480503189,1), (255855695,2735591341127,1), (266571995,31145500877,1), (267907500,2494143929314,0), (270144095,1285381252877,0), (273716195,2539617004877,0), (276072300,3230447506939,1), (277603200,1953814687939,1),
  (283726800,80859960064,0), (288004595,1089406916627,1), (290360700,2093796356689,0), (302292995,2872773376502,0), (305865095,893432580377,1), (306180000,2914088935564,1), (308221200,2289770692939,0), (309437195,2147668332377,1),
  (318937500,3054070604314,0), (320153495,2676799040252,0), (321999300,500804966314,0), (323725595,697458244127,1), (331695000,3194052273064,0), (338013995,2480824704002,1), (341586095,501483907877,0), (345158195,1755719659877,0),
  (352617300,836760971314,1), (354148200,2793704700439,1), (355874495,2284850367752,1), (359251200,2849697367939,1), (359446595,305509571627,0), (363018695,1559745323627,1), (373734995,2088876031502,0), (375070500,436413398689,1),
  (375580800,1088727975064,1), (377307095,109535235377,0), (380879195,1363770987377,1), (383235300,1172716976314,0), (384766200,3129660705439,1), (388338300,1228709643814,1), (395167595,3147137447252,1), (397523700,36065826064,0),
  (398034000,688380402439,0), (401095800,1368691312564,0), (402626700,92058493564,0), (406198800,1424683980064,0), (409455995,1696927359002,1), (410791500,828362071189,1), (413028095,2951163111002,0), (413853300,1508672981314,0),
  (415384200,232040162314,0), (430888595,2755188774752,1), (436816800,1760639985064,0), (445176995,1304978686502,0), (448749095,2559214438502,0), (452321195,579873642377,0), (458759700,707977836064,1), (459270000,1360292412439,1),
  (462331800,2040603322564,1), (463037495,1109004350252,1), (463862700,763970503564,1), (466609595,2363240102252,1), (469986300,2124592323814,0), (470181695,383899306127,0), (475089300,2180584991314,0), (487846800,2320566660064,1),
  (488042195,187924969877,0), (492439500,1724244751189,1), (497542500,1780237418689,0), (498758495,717055677752,1), (500604300,2460548328814,0), (502330595,1971291429752,0), (505197000,1864226419939,1), (510300000,1920219087439,0),
  (513361800,2600529997564,0), (514892700,1323897178564,1), (515403000,1976211754939,1), (516618995,521081341502,1), (517954500,2004208088689,1), (519995700,1379889846064,1), (523763195,3029552845502,1), (534479495,325107005252,1),
  (535815000,2200182424939,1), (541623695,2833578509252,0), (546021000,2312167759939,0), (558268200,1799834852314,0), (558778500,2452149428689,0), (559484195,2637604173002,0), (561330000,2480145762439,0), (561840300,3132460338814,1),
  (568474200,1911820187314,0), (571536000,2592131097439,1), (573772595,1187394084752,0), (577344695,2441629836752,1), (582252300,122854460689,1), (588060995,2970760544627,1), (589396500,2788105433689,1)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 2696823367036, [
  (7144200,2187290092786,1), (8360195,1101767191298,1), (9891095,1488116597048,0), (10716300,1932523455661,1), (10911695,1745682867548,0), (12442595,2132032273298,0), (16014695,3033514220048,0), (17860500,1422990181411,1),
  (21627995,1216552159673,0), (28576800,658690270036,0), (28772195,3019516053173,0), (29282495,3148299188423,1), (31323695,429855181298,1), (35721000,149156995786,0), (36936995,1846469669048,0), (42865200,2873200269661,1),
  (46437300,2618433632536,1), (53581500,2108900358286,0), (55818095,144292577048,0), (58369595,788208253298,0), (60725700,1599367084036,0), (64297800,1344600446911,0), (68575595,130294410173,0), (71442000,835067172661,0),
  (77250695,2319607709423,1), (78586200,325533898411,1), (80312495,3092306520923,0), (82158300,70767261286,1), (82353695,373862513798,1), (84905195,1017778190048,1), (85415495,1146561325298,1), (89302500,2794810535161,0),
  (90518495,2434392677798,1), (92559695,2949525218798,1), (103275995,2420394510923,0), (107163000,1520977349536,0), (109399595,732215585798,1), (114307200,1011444075286,0), (117054095,2663962614548,0), (117879300,756677438161,0),
  (125023500,247144163911,0), (129811595,2649964447673,0), (130832195,2907530718173,1), (132167700,2971187437786,0), (135739800,2716420800661,0), (135935195,961785522548,0), (142884000,2206887526411,0), (146141195,303871679423,1),
  (153600300,1442587615036,1), (160744500,933054340786,0), (162981095,1320138594548,1), (165532595,1964054270798,1), (171460800,168754429411,1), (183393095,4310908298,0), (185749200,2383264429036,1), (188496095,1292142260798,0),
  (189321300,2128497791911,1), (196465500,1618964517661,0), (204825695,2179626040673,0), (210438995,362663980298,0), (212480195,877796521298,1), (221665595,3195892955798,0), (229320095,1894063436423,0), (231871595,2537979112673,0),
  (239330700,1795341420286,0), (242077595,1880065269548,0), (242902800,1540574783161,0), (250047000,1031041508911,0), (250752695,835802020673,1), (257191200,521508234661,1), (258407195,2767549049423,0), (260763300,266741597536,1),
  (264020495,950586989048,0), (267907500,2990784871411,1), (275051700,2481251597161,1), (278623800,2226484960036,1), (280350095,1838070768923,1), (282901595,2481986445173,1), (290556095,1180156925798,0), (292912200,1207418411536,0),
  (295659095,2467988278298,0), (296484300,952651774411,1), (304334195,1423725029423,1), (305865095,1810074435173,0), (306885695,2067640705673,0), (308416595,2453990111423,0), (311988695,121895510048,1), (319643195,2053642538798,1),
  (321489000,2402861862661,0), (322194695,2697558215048,1), (328633200,1893328588411,1), (339349500,1129028677036,0), (343116995,1510513664048,0), (346493700,619495402786,0), (350065800,364728765661,1), (359446595,2397997443923,1),
  (361998095,3041913120173,0), (364354200,2579238765286,0), (365570195,709818518798,1), (373224695,2641565547548,1), (375070500,1814938853911,1), (383430695,1983651704423,1), (385786800,1050638942536,1), (385982195,2627567380673,0),
  (391085195,681822185048,0), (394146995,1454520996548,0), (396698495,2098436672798,0), (400075200,31572394036,0), (401801495,152691477173,0), (403647300,3010382305036,0), (410791500,2500849030786,0), (413028095,2985920452673,1),
  (421507800,1736549119411,0), (426806195,3229488556298,0), (428652000,1227015845161,1), (429357695,639827684423,1), (431909195,1283743360673,0), (435796200,717482570911,0), (439368300,462715933786,0), (446512500,3186759207661,1),
  (450279995,2686359681548,0), (452831495,96698809673,1), (453656700,2677225933411,1), (455382995,740614485923,0), (456403595,998180756423,1), (457228800,2422459296286,0), (460485995,2028445838423,1), (464373000,1912926022036,0),
  (466609595,340266913298,1), (469161095,984182589548,1), (471517200,1403392747786,1), (475089300,1148626110661,1), (482233500,639092836411,1), (482939195,1227750693173,1), (484470095,1614100098923,0), (489377700,129559562161,1),
  (490593695,3159497721923,1), (492949800,3108369473161,1), (493145195,569836850048,1), (498248195,1857668202548,1), (500094000,2598836198911,1), (503861495,40706142173,1), (505902695,555838683173,1), (511515995,1972453170923,0),
  (519170495,670623651548,0), (535500095,1558107431423,1), (538051595,2202023107673,1), (539072195,2459589378173,1), (542959200,2775213101536,1), (544175195,513844182548,0), (546726695,1157759858798,1), (551829695,2445591211298,1),
  (553675500,2010913190161,1), (554891495,3218290022798,1), (557442995,628629150923,1), (559484195,1143761691923,0), (559994495,1272544827173,1), (560819700,1501379915911,1), (564391800,1246613278786,1), (565097495,2560376179673,0),
  (567138695,3075508720673,1), (567648995,3204291855923,1), (571536000,737080004536,1), (572751995,1258546660298,1), (573772595,1516112930798,0), (578680200,227546730286,1), (589396500,2696823367036,0)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (1077858849375, 985084451434, [
  (2236595,242039248412,0), (2551500,873099116434,1), (3767495,247638515162,1), (4107695,129120702287,0), (4958195,371755594787,1), (5468495,732908300162,0), (6123600,931891417309,1), (7339595,619989754037,1),
  (7484400,81736082434,0), (8675100,819906082309,1), (10376100,26676626059,1), (11736900,254380140559,0), (12612695,399751928537,1), (13608000,28543048309,0), (14628600,199320684184,0), (15479100,880564805434,0),
  (16865195,535067541662,0), (17375495,896220247037,0), (17860500,201187106434,1), (18225995,60996290162,0), (18540900,315038863684,0), (19246595,783301700912,1), (20097095,1025936593412,1), (22793400,487682921809,0),
  (24179495,681581688287,1), (25685100,432623465434,1), (27751595,1053932927162,0), (28431995,816897301412,0), (28602095,218708970287,0), (32004095,111389690912,0), (32489100,493282188559,0), (32854595,354024583412,1),
  (32999400,39741581809,1), (35891100,1062540974809,1), (36936995,9669678287,0), (37277195,969010714787,0), (40994100,838570304809,0), (41189495,144985291412,0), (41359595,624655809662,0), (41504400,385029698059,0),
  (42695100,45340848559,1), (43205400,669659091184,0), (48843995,172981625162,0), (50179500,219851328934,0), (51200100,390628964809,0), (53751600,278643629809,1), (54797495,793567023287,1), (56838695,82460146037,1),
  (57689195,325095038537,0), (58514400,1075605930559,1), (59705100,735917081059,1), (61065900,963620595559,1), (62086500,56539382059,0), (62256600,623931746059,0), (63957600,908561139184,1), (65173595,951279703412,1),
  (66339000,229183440184,1), (66509100,796575804184,1), (67189500,910427561434,1), (68210100,3346347934,0), (68405495,364289905787,1), (69255995,606924798287,0), (71442000,5212770184,1), (72657995,499605518912,0),
  (73143000,289842163309,1), (73848695,623722598537,0), (74699195,866357491037,0), (75209495,149651347037,1), (75524400,688323313684,1), (75549695,31133534162,1), (76400195,273768426662,1), (77080595,36732800912,1),
  (79266600,236649129184,1), (79461995,284966960162,1), (80312495,527601852662,1), (82328400,748982036809,0), (83034095,657318199037,0), (83349000,919759672684,1), (84199500,523144944559,1), (85220100,693922580434,0),
  (85585595,307364027162,0), (85900500,807774337684,0), (86580900,921626094934,1), (87116495,312963293912,1), (87601500,14544881434,0), (88307195,437080373537,1), (89472600,866566638559,0), (90688595,685314532787,1),
  (93069995,933548692037,1), (93410195,815030879162,1), (94575600,642595968559,0), (96786900,473684754934,1), (98658000,247847662684,0), (99873995,718910133287,1), (101039400,646328813059,0), (101209500,135862327684,1),
  (102230100,306639963559,0), (103080600,987884084809,0), (103446095,13402522787,1), (104976995,19001789537,1), (106167695,143118869162,1), (107163000,593135778934,1), (107868695,628388654162,1), (108549095,391353028412,1),
  (109399595,633987920912,1), (109714500,481150443934,0), (112095900,879631594309,0), (113286600,539942744809,0), (113481995,289633015787,0), (114502595,1011938426537,0), (114647400,767646259309,1), (116203595,419349362162,0),
  (117054095,661984254662,1), (117734495,424948628912,1), (118049400,259046196184,0), (118899900,940290317434,1), (119775695,791700601037,0), (119920500,33209103934,1), (120090600,600601467934,0), (121306595,797299867787,0),
  (121791600,885230861059,0), (122472000,999082618309,0), (123492600,92001404809,0), (125388995,452944962662,1), (125729195,334427149787,1), (126579695,577062042287,0), (127260095,340026416537,1), (127430195,819696934787,0),
  (130491995,830895468287,0), (131997600,437289521059,1), (136930500,723785336434,0), (137636195,497739096662,1), (138146495,858891802037,0), (138801600,497948244184,1), (143054100,670592302309,0), (143249495,158983458287,1),
  (143564400,217051695559,1), (143589695,40465645412,1), (144099995,401618350787,0), (144440195,283100537912,1), (148667400,1070939874934,0), (150368400,277710418684,0), (151559100,1015880418559,0), (152775095,74061245912,0),
  (154791000,1017746840809,1), (155326595,801965923412,0), (156006995,564930297662,0), (156492000,224517384559,1), (157707995,1050200082662,0), (158363100,1076539141684,0), (159043500,112532049559,1), (160744500,397161442684,1),
  (161424900,511013199934,1), (163151195,231773926037,1), (163296000,285176107684,0), (164852195,717043711037,0), (165677400,683657258059,0), (166383095,722642977787,1), (166868100,343968408559,0), (168569100,628597801684,0),
  (168764495,970877137037,0), (169249500,742449558934,1), (169614995,135653180162,0), (171120600,516612466684,0), (171486095,22734634037,0), (173867495,270968793287,0), (174037595,750639311537,0), (175568495,756238578287,0),
  (175883400,235715918059,0), (176418995,998873470787,0), (177074100,973885917934,1), (180306000,975752340184,1), (180841595,536000752787,0), (182372495,541600019537,0), (182687400,296374641184,1), (182712695,423082206662,1),
  (183708000,467152277059,1), (183878100,1034544641059,1), (184243595,428681473412,0), (184388400,581004034309,1), (185944595,913951258412,0), (186429600,922559306059,1), (186624995,676915632662,1), (187475495,919550525162,0),
  (189176495,326961460787,1), (190512000,527811000184,0), (191898095,456677807162,1), (192213000,812440393309,1), (192383100,301973907934,1), (192748595,699312699662,0), (193063500,415825665184,0), (193428995,462277073912,0),
  (194084100,586603301059,0), (195470195,829029046037,0), (195980495,112322902037,1), (196465500,985084451434,1)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1077858849375, 584043466583, [
  (1386095,43730464069,1), (1530900,158499193583,1), (1871100,902268460208,0), (2236595,263035078444,1), (3087095,482339692819,1), (3402000,476724187208,0), (3427295,1001205078319,1), (3937595,701644307194,0),
  (4277795,142650843319,1), (5103000,961993972208,1), (5783400,293814806708,1), (5978795,581260072069,1), (6633900,536449699208,1), (6829295,800564686444,1), (7679795,1019869300819,0), (8334900,1021719484208,0),
  (11056500,504720520958,1), (11907000,747355413458,1), (12587400,79176247958,1), (13633295,399283902694,0), (14628600,230356450208,0), (15138900,807080925458,1), (16354895,238771589194,1), (17205395,458076203569,1),
  (17860500,290081962208,1), (19391400,942396538583,1), (19731600,608306955833,1), (20582100,850941848333,1), (21092400,349807474208,1), (21457895,476740426069,0), (22963500,668032467833,0), (26560895,714709262944,1),
  (28236600,878938182083,0), (32004095,393684635944,1), (32489100,1014253795208,1), (32999400,513119421083,1), (33705095,832293864694,1), (33849900,755754313583,1), (34870500,831344414708,1), (35721000,1073979307208,1),
  (37957595,850958087194,1), (39658595,211708466569,1), (39803400,298480862333,1), (40509095,431013080944,1), (41699795,91324231444,1), (43375500,24116791583,1), (44055900,433796475458,0), (44226000,266751684083,0),
  (46802795,329293068319,0), (47628000,159432404708,0), (48478500,402067297208,1), (48503795,767902297069,1), (50374895,388085369194,1), (51905795,567261905194,1), (52075895,826694597944,0), (52560900,704427701708,0),
  (52756295,786566519569,0), (52901100,370338118958,0), (52926395,1045999212319,1), (53776895,187444977319,0), (56813400,839743314833,1), (56983500,672698523458,0), (57008795,805230742069,0), (57178895,1064663434819,0),
  (57859295,1024535356444,1), (58879895,425413814194,0), (62281895,224773422319,0), (64467900,867739648583,1), (67725095,981607644694,0), (70421400,410466197333,0), (72462600,561646399583,0), (72828095,141717632194,0),
  (73313100,804281292083,1), (73678595,361022246569,0), (79121795,39997619569,0), (80797500,999322417208,1), (81333095,179046077194,1), (82523795,917216077069,1), (83374295,58661842069,1), (84029400,1059047929208,1),
  (84224795,277966456444,1), (84879900,223823972333,0), (87626795,77326064569,0), (87796895,336758757319,0), (88281900,116504692958,0), (88477295,296630678944,0), (89472600,25050002708,0), (90323100,267684895208,0),
  (90833400,844409370458,1), (91173600,510319787708,0), (92024100,752954680208,1), (92704500,84775514708,0), (92729795,315294901444,0), (92899895,574727594194,1), (95085900,979724983583,0), (95936400,144501026708,1),
  (97832795,553263738319,1), (98002895,812696431069,1), (98658000,705360912833,0), (101209500,355406740958,0), (102595595,272367189694,1), (102740400,1007721317333,1), (103446095,491671804069,0), (103931100,916266627083,0),
  (105147095,930281032819,1), (105657395,630720261694,0), (106312500,733357246583,1), (108693900,550447866083,1), (109034100,216358283333,0), (109399595,948945255319,1), (111100595,309695634694,0), (115497900,335809307333,0),
  (117054095,766969085944,0), (118244795,427280236444,0), (119070000,61445236583,0), (119095295,646584850819,1), (119945795,865889465194,0), (120456095,566328694069,1), (120600900,713759812958,0), (120796295,7335230194,0),
  (121306595,785633308444,0), (121791600,622305122708,1), (123347795,665249073319,0), (123492600,29716058333,0), (124173000,439395742208,0), (124198295,884553687694,1), (125023500,682030634708,0), (126919895,724041374194,1),
  (129105900,984391039208,1), (129301295,44663675194,0), (130126500,1059981140333,1), (130321895,523400982319,0), (131002295,483272903944,1), (131827500,467392075958,1), (131852795,702577518319,0), (132678000,710026968458,0),
  (133358400,41847802958,0), (133553795,63327897694,0), (133723895,322760590444,1), (135399600,193028005208,0), (136930500,845342581583,1), (139677395,780034041694,0), (141012900,69844136708,1), (141353100,813613403333,0),
  (141378395,140784421069,1), (142203600,1056248295833,1), (142228895,360089035444,1), (142569095,878954420944,0), (142884000,388069130333,1), (143054100,221024338958,0), (144780395,1018002878569,1), (146115900,447794642333,0),
  (147672095,39064408444,0), (149373095,477673637194,1), (153260100,976925350208,1), (153770400,475790976083,0), (155326595,934947088444,0), (156177095,76392853444,1), (157027595,295697467819,0), (158873400,853741481708,1),
  (159213600,519651898958,1), (159723900,18517524833,0), (159919295,394617847069,0), (160064100,762286791458,1), (164171795,413282069569,0), (165022295,632586683944,1), (167573795,212641677694,0), (168399000,122103959708,1),
  (169274795,651250906444,0), (170950500,850008637208,1), (171630900,181829471708,0), (171826295,231305900194,0), (173331900,667099256708,1), (173527295,669915128944,1), (174377795,889219743319,1), (176929295,469274737069,1),
  (177099395,728707429819,1), (178775100,710960179583,1), (178800395,89457809194,0), (180476100,118371115208,1), (180501395,528067037944,1), (180841595,1046932423444,1), (181692095,188378188444,1), (182007000,770685691583,1),
  (183393095,626987417194,0), (183903395,327426646069,1), (184388400,587776311083,0), (185238900,830411203583,1), (187110000,70777347833,1), (188496095,864956254069,0), (189491400,965726816708,1), (189661500,798682025333,0),
  (191192400,373137752333,0), (191898095,664315862194,1), (192042900,615772644833,0), (196465500,584043466583,0)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (25221897075375, 17242643143048, [
  (1215995,19624712316689,0), (2746895,20716569332939,1), (3359255,6020173894214,1), (6727235,13466638745039,1), (7654500,18989614369048,1), (8266860,17111620301098,0), (10401395,953957338814,1), (11319935,16742209793789,1),
  (13165740,2087667757498,1), (14390460,23553576696973,0), (15921360,18858591527098,0), (16524995,5321385403814,1), (21432600,1956644915548,1), (26322755,22398029137964,0), (26637660,11215592413348,0), (27241295,12964384517564,0),
  (28168560,6520607243473,0), (28772195,14056241533814,1), (30915455,451703111339,1), (31833995,16239955566314,1), (34895795,18423669598814,1), (39488495,21699240647564,1), (39803400,21282514103173,1), (40407035,12265596027164,1),
  (42550295,23882954680064,1), (43477560,10014549695473,0), (44693555,10278416257589,0), (44999735,15541167075914,0), (46539360,624579355723,0), (48061535,17724881108414,0), (48070260,21151491261223,1), (52348055,15737701338839,0),
  (52969140,6127538717623,0), (53581500,4249544649673,1), (54500040,1432553547748,0), (55716035,23184166189664,0), (56940755,19013272387589,1), (59705100,10691501045548,1), (60317460,8813506977598,0), (61236000,5996515875673,0),
  (61848360,4118521807723,1), (62451995,12855198815939,1), (64595255,24472557468839,0), (66441060,15255463373473,1), (67657055,1434374425964,1), (69809040,4926495999748,1), (71025035,8880839276789,0), (73483200,18880428667423,1),
  (75311555,6893659507214,1), (77148635,13248267341789,0), (78688260,2917479089848,0), (80219160,23444390995348,1), (84811860,9359435485723,1), (85118040,8420438451748,1), (88792200,22374371119423,0), (89089655,16720372653464,0),
  (89710740,19557380017498,0), (90620555,17812229669714,1), (91539095,8378585049314,1), (91854000,12984400779673,0), (93384900,8289415609798,0), (96446700,24121342345423,0), (96744155,22179657734714,1), (98589960,17548363107598,0),
  (99193595,13837870130564,0), (100120860,12853377937723,0), (100427040,11914380903748,0), (101957940,7219395733873,1), (103173935,6587939542664,1), (103182660,3463407597973,0), (103488840,2524410563998,0), (104398655,2417045740589,0),
  (107766635,9863510591414,1), (112971695,23664583276814,1), (113286600,22920299627548,0), (116645855,11151901870589,1), (117266940,10713338185873,1), (121859640,21850279751623,1), (124300355,16611186951839,0), (127362155,18794900984339,1),
  (128595600,1192345004173,0), (136862460,1061322162223,1), (138384635,6478753841039,1), (138996995,17004255477689,0), (141140255,3399717055214,0), (141761340,11259266693998,0), (144508235,10846181906039,0), (145435500,25213199361673,0),
  (146651495,22463540558939,1), (150028200,11128243852048,0), (150640560,9250249784098,1), (153387455,12134573185214,0), (154305995,2700928564814,1), (161041955,17593858266464,1), (164103755,19777572298964,1), (165337200,14622186304048,0),
  (167471735,2002140074414,0), (167480460,8049207066223,1), (168696455,23053143347714,0), (169011360,3354221896348,0), (170533535,4185854106914,1), (171758255,14960304839,1), (172073160,19186148631973,0), (173910240,13552166428123,0),
  (176350955,3290531353589,1), (177269495,19078783808564,0), (185238900,4031173246423,0), (187067255,10933530467339,0), (187382160,22680091083973,0), (190443960,13290120744223,0), (199017000,12220100868298,0), (200845355,20760243613589,0),
  (201151535,801097356539,0), (202078800,2830130528548,0), (204213335,2984811389039,0), (204222060,21479048366098,1), (213092555,4273202668214,0), (213713640,17592037388248,1), (214326000,15714043320298,1), (220449600,22155999716173,1),
  (221665595,298843129064,0), (222592860,15583020478348,0), (224727395,2482557161564,0), (226258295,3574414177814,1), (227185560,1498064968723,1), (229022640,21085979840248,1), (229320095,5758128210314,0), (230238635,21546380665289,0),
  (231165900,14513000602423,0), (232381895,7941842242814,0), (237893135,1783768671164,0), (239432760,14381977760473,1), (240954935,3967482703664,1), (240963660,9686992590598,0), (242179655,25018485976964,1), (243098195,15584841356564,0),
  (245556360,20823934156348,1), (245862540,19884937122373,0), (247393440,15189951952498,0), (248005800,13311957884548,0), (248609435,9426767784914,1), (248924340,10494966782623,0), (249834155,5255873982839,1), (251067600,3921987544798,0),
  (252283595,22135983454064,1), (254129400,19753914280423,0), (254741760,17875920212473,1), (257488655,10715159064089,1), (260865360,24317876608348,1), (263918435,20345337947414,0), (264233340,13988909234623,1), (265143155,16174444145339,1),
  (266376600,7415929996798,0), (266980235,22529051979914,0), (268204955,18358158177839,1), (272797655,21633729226589,1), (273716195,12200084606189,0), (274031100,9162901222798,0), (277705260,23116833890473,0), (278011440,22177836856498,1),
  (281073240,12787866516748,1), (282604140,8092881346873,0), (284432495,19843083719939,0), (288106655,7330402313714,0), (289340100,12656843674798,0), (291483360,6083864436973,0), (293014260,1388879267098,0), (294536435,16960581197039,0),
  (296076060,17220806002723,0), (296382240,16281808968748,1), (299741495,5539756807064,0), (301884755,17157115459964,0), (305252735,24603580310789,0), (306477455,20432686508714,0), (307395995,10999041888314,0), (309539255,22616400541214,0),
  (311691240,19775751420748,0), (312907235,4840968316664,1), (313222140,15080766250873,1), (314753040,10385781080998,0), (315977760,6629792945098,0), (317193755,2853788547089,0), (318427200,24339713748673,0), (320255555,5037502579589,0),
  (321489000,14949743408923,1), (324848255,8313073628339,1), (328216235,15759538479164,0), (328828595,1063143040439,1), (329755860,14818720566973,0), (338013995,7614285137939,0), (338626355,18139786774589,1), (342921600,24885642256798,1),
  (343533960,23007648188848,0), (348126660,8922692679223,1), (348730295,15257284251689,0), (353637900,17242643143048,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (126109485376875, 90467915689087, [
  (1530900,45483406619587,0), (11932295,18114561829241,1), (44396100,47012006442337,1), (52050600,74308431848587,1), (67359600,2791797284212,1), (94600895,18769676038991,1), (97977600,111977498909212,0), (99193595,88866896482241,0),
  (107163000,94289415245962,0), (114817500,121585840652212,1), (116348400,76601331582712,1), (117564395,117036807501491,0), (124002900,103897756988962,1), (126749795,5012277634241,0), (131657400,5084697018337,0), (139311900,32381122424587,1),
  (145120595,33182188653491,0), (146966400,59677547830837,0), (149713295,103279409096741,0), (162275400,114270398643337,1), (163491395,61352099672741,0), (168084095,5339834739116,0), (195640295,47594701267991,0), (197486100,88502573059837,1),
  (205140600,115798998466087,0), (212795100,16985938495462,1), (218603795,19752347353616,0), (228104100,71578789307962,0), (231165900,107719256545837,1), (236974595,47922258372866,0), (237289500,53890705644712,1), (244944000,81187131050962,0),
  (254129400,63499047387712,0), (259938095,20079904458491,0), (264530795,90177124901741,0), (267907500,36966921892837,1), (284747400,46575263635837,1), (292401900,73871689042087,0), (301272395,20407461563366,0), (310457795,34492417072991,0),
  (327612600,48103863458587,1), (344452500,57712205201587,0), (358230600,31180079706712,0), (368946900,94616972350837,1), (379348295,77074840706741,0), (391910400,50396763192712,1), (398034000,122677697668462,1), (399564900,77693188598962,1),
  (402311795,49232486792366,1), (414873900,6176554034587,0), (416089895,7305177368366,0), (420682595,77402397811616,1), (439053395,105572308830866,0), (448238795,119657264340491,1), (466609595,21717689982866,1), (471202295,91814910426116,1),
  (482233500,44609921006587,1), (484980395,49887601002116,1), (512536595,92142467530991,0), (517129295,36130202597366,1), (529691400,37294478997712,1), (537345900,64590904403962,1), (545000400,91887329810212,0), (552654900,119183755216462,1),
  (581427095,8615405787866,1), (586019795,78712626231116,0), (587865600,93415929632962,0), (612360000,4211211405337,1), (618483600,76492145881087,0), (622761395,8942962892741,1), (627354095,79040183335991,0), (631946795,23027918402366,1),
  (642978000,113396913030337,0), (645724895,107210094355241,1), (649101600,59568362129212,0), (677873795,93452695950491,1), (698090400,7268411050837,0), (700837295,65610342036116,0), (705744900,34564836457087,0), (723800795,37767988121741,0),
  (740955600,8797010873587,1), (748610100,36093436279837,1), (750141000,117218412587212,0), (757795500,18405352616587,0), (760542395,94107810160241,0), (765450000,45701778022837,0), (769727795,108192765669866,1), (782289900,55310119765837,0),
  (788098595,10253191312241,0), (792691295,80350411755491,1), (806469395,38423102331491,0), (811062095,108520322774741,1), (815654795,52508057841116,1), (829432895,10580748417116,0), (838618295,24665703926741,0), (861581795,122932835389241,1),
  (871082100,94507786649212,1), (875359895,81005525965241,0), (902916095,123260392494116,1), (907508795,67248127560491,0), (909354600,104880428303587,1), (920070900,42207835570837,1), (944250395,123587949598991,1), (948843095,67575684665366,0),
  (949158000,70268560888462,0), (965997900,79876902631462,0), (976399295,109830551194241,1), (990177395,67903241770241,1), (1008863100,81405502454212,0), (1022326295,54145843365491,0), (1031826600,37185293296087,0), (1059067895,110485665403991,1),
  (1063660595,54473400470366,1), (1071630000,2573425880962,1), (1079284500,29869851287212,1), (1082031395,82643311489616,1), (1086624095,26631046555991,1), (1086939000,57166276693462,0), (1088469900,12181767623962,0), (1096124400,39478193030212,0),
  (1103778900,66774618436462,1), (1109587595,124898178018491,0), (1111433400,94071043842712,1), (1114180295,68885913084866,1), (1131335100,13710367446712,1), (1132551095,97055824104116,0), (1160107295,13201205256116,0), (1169607600,24083009101087,1),
  (1177262100,51379434507337,0), (1183070795,111468336718616,0), (1192571100,105972285319837,1), (1201441595,13528762360991,1), (1203287400,43299692587087,0), (1219812395,41698673380241,0), (1241559900,53672334241462,0), (1247368595,83953539909116,0),
  (1293295595,28268832080366,1), (1297888295,98366052523616,1), (1301265000,64809275807212,1), (1308919500,92105701213462,1), (1311666395,56438743099616,0), (1320851795,70523698609241,0), (1333413900,2900982985837,1), (1341068400,30197408392087,0),
  (1356377400,84790259204587,1), (1364031900,112086684610837,0), (1366778795,14838990780491,1), (1379340900,40570050046462,1), (1403520395,71178812818991,0), (1422206100,42098649869212,1), (1431391500,24410566205962,0), (1446700500,79003417018462,1),
  (1449447395,15494104990241,0), (1454040095,85591325433491,1), (1458632795,29579060499866,1), (1462009500,7486782454087,1), (1469664000,34783207860337,1), (1492627500,116672484079087,1), (1501812900,98984400415837,1), (1504559795,100003838047991,0),
  (1518337895,58076528623991,1), (1522930595,2064263690366,1), (1545894095,100331395152866,0), (1564264895,2391820795241,1), (1569172500,11308282010962,0), (1576827000,38604707417212,0), (1582950600,110885641892962,0), (1584481500,65901132823462,1),
  (1591821095,44646687324116,0), (1607445000,21680923665337,1), (1608975900,102805899972712,0), (1610191895,72816598343366,0), (1614784595,16804333409741,0), (1637748095,115071464872241,1), (1642340795,59059199938616,1), (1660711595,87229110957866,0),
  (1674804600,60114290637337,0), (1688267795,3374492109866,1), (1702045895,87556668062741,1), (1714608000,25502423222212,0), (1729917000,80095274034712,1), (1731447900,35110764965212,1), (1734194795,73799269657991,0), (1737571500,107391699440962,1),
  (1739102400,62407190371462,0), (1746756900,89703615777712,0), (1752565595,101969180677241,0), (1757158295,45956915743616,0), (1768189500,90467915689087,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (42036495125625, 2685425719628, [
  (4592700,34458464892503,1), (7339595,37013991078754,0), (7654500,13603995882128,0), (12247200,3340539929378,0), (14994095,8079780148129,0), (19901700,14259110091878,0), (27556200,25177680254378,1), (30303095,34284348538129,1),
  (37957595,5350137607504,1), (38272500,15241781406503,0), (45612095,18452421802504,0), (48988800,5305882558628,1), (53266595,31554705997504,1), (53581500,37078921731503,0), (56643300,16224452721128,0), (58174200,26815465778753,0),
  (60921095,2620495066879,0), (71952300,38061593046128,0), (76230095,28825063456879,1), (83884595,41927347651879,0), (84199500,38716707255878,0), (91539095,12993136721254,0), (99193595,26095420916254,1), (104101200,8253896502503,0),
  (110224800,8581453607378,1), (114502595,10263494180629,1), (114817500,40354492780253,0), (122157095,23365778375629,1), (127064700,41009606990003,0), (129811595,36468062570629,0), (130126500,20155137979628,0), (133188300,41337164094878,0),
  (134719200,9891682026878,1), (137466095,7533851640004,0), (142373700,20810252189378,0), (145120595,20636135835004,1), (148497300,21137809294253,1), (150028200,31728822351878,0), (152775095,33738420030004,1), (157682700,610897388753,0),
  (160429595,4804209099379,0), (160744500,21792923504003,0), (165337200,11529467551253,1), (168084095,17906493294379,1), (175738595,31008777489379,0), (179115300,22775594818628,1), (183393095,2074566558754,0), (183708000,12512138865878,1),
  (186769800,33694164981128,0), (191047595,15176850753754,0), (195955200,13167253075628,1), (198702095,28279134948754,0), (203609700,24085823238128,1), (206356595,41381419143754,1), (211264200,35004393400628,1), (214011095,12447208213129,0),
  (214326000,14149924390253,0), (218918700,3886468437503,1), (221665595,25549492408129,0), (232696800,15132595704878,0), (234227700,25723608762503,1), (236974595,9717565672504,1), (237289500,4869139752128,0), (240351300,26051165867378,0),
  (241882200,36642178925003,1), (244629095,22819849867504,1), (252283595,35922134062504,1), (252598500,26706280077128,1), (255660300,5851811066753,1), (259938095,6987923131879,1), (264845700,27361394286878,0), (275247095,33192491521879,0),
  (275562000,17425495439003,0), (280154700,7162039486253,0), (282901595,4258280591254,0), (286278300,7489596591128,1), (287809200,18080609648753,0), (290556095,17360564786254,1), (290871000,39262635764003,1), (295463700,28999179811253,0),
  (298210595,30462848981254,1), (301587300,29326736916128,0), (305865095,1528638050629,0), (313519595,14630922245629,1), (316896300,9127382115503,1), (321174095,27733206440629,1), (326081700,30636965335628,0), (328828595,40835490635629,1),
  (329143500,9782496325253,1), (333736200,41555535498128,0), (336483095,11901279705004,1), (341390700,10437610535003,0), (351792095,38105848095004,0), (355168800,21683737802378,0), (359446595,9171637164379,1), (359761500,11420281849628,0),
  (370477800,1484383001753,0), (374755595,35376205554379,1), (375070500,33257422174628,1), (382725000,2139497211503,1), (390064595,19544278818754,1), (394972200,2794611421253,1), (397719095,32646563013754,1), (401095800,3122168526128,0),
  (402626700,13713181583753,1), (405373595,3712352083129,1), (413028095,16814636278129,0), (416404800,24959308851128,0), (417935700,35550321908753,1), (428337095,982709542504,0), (428652000,25614423060878,1), (431713800,4759954050503,0),
  (435991595,14084993737504,1), (436306500,36532993223378,0), (443646095,27187277932504,1), (447022800,26597094375503,1), (448553700,37188107433128,1), (451300595,40289562127504,0), (451615500,16333638422753,0), (454677300,37515664538003,1),
  (458955095,11355351196879,0), (463862700,16988752632503,1), (474264095,37559919586879,1), (474579000,7052853784628,1), (479171700,38825892957503,1), (482233500,17971423947128,1), (485295300,39153450062378,0), (486826200,7707967994378,0),
  (489573095,21727992851254,1), (489888000,28889994109628,1), (497542500,39808564272128,1), (500604300,18954095261753,1), (504882095,5896066115629,1), (508258800,29872665424253,1), (512536595,18998350310629,1), (512851500,19609209471503,1),
  (520191095,32100634505629,0), (525098700,20264323681253,1), (528160500,41446349796503,1), (532753200,31182893843753,0), (535500095,16268707770004,0), (535815000,10328424833378,1), (538876800,31510450948628,0), (540407700,64968880628,0),
  (543154595,29370991965004,1), (558463595,13539065229379,1), (558778500,1047640195253,1), (566118095,26641349424379,0), (571025700,1702754405003,1), (573772595,39743633619379,0), (581427095,10809422688754,1), (586334700,23539894730003,1),
  (589396500,2685425719628,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (1077858849375, 572705415199, [
  (195395,190654501307,0), (2551500,684690750199,1), (4277795,966152946182,0), (4788095,389428470932,0), (5298395,890562845057,0), (7654500,908661420199,1), (10206000,1020646755199,1), (12442595,361432137182,1),
  (12757500,54773240824,0), (14994095,711386309057,0), (17035295,560206106807,1), (17545595,1061340480932,1), (17860500,278743910824,0), (20097095,333435803432,0), (20412000,390729245824,1), (22648595,683389975307,1),
  (22963500,502714580824,0), (25515000,614699915824,1), (25710395,456619671932,1), (28066500,726685250824,0), (28261895,806573843807,1), (30618000,838670585824,0), (32854595,1005347813432,0), (33169500,950655920824,0),
  (34895795,854167611182,0), (35721000,1062641255824,1), (37957595,627397307807,0), (38467895,50672832557,1), (40824000,208753076449,0), (41019395,400627004432,1), (42550295,826171277432,0), (45927000,432723746449,1),
  (50204795,798174943682,1), (50715095,221450468432,0), (51030000,656694416449,1), (52756295,70270266182,0), (53581500,768679751449,1), (55307795,420224438057,0), (56133000,880665086449,0), (56328395,344634336932,1),
  (57859295,770178609932,1), (58369595,193454134682,0), (58684500,992650421449,1), (58879895,694588508807,0), (61236000,26776907074,1), (61431395,1044542680682,1), (63472595,893362478432,1), (63787500,138762242074,1),
  (63982895,316638003182,0), (66024095,165457800932,1), (66339000,250747577074,1), (66534395,666592175057,1), (68890500,362732912074,0), (70616795,364231770557,1), (71442000,474718247074,1), (73168295,714185942432,0),
  (73678595,137461467182,1), (73993500,586703582074,1), (74188895,638595841307,1), (75719795,1064140114307,0), (76230095,487415639057,1), (76545000,698688917074,0), (79096500,810674252074,1), (79291895,260645335682,1),
  (81648000,922659587074,1), (81843395,610599507557,1), (83884595,459419305307,1), (84394895,960553679432,0), (85925795,308239103057,1), (86436095,809373477182,0), (86946395,232649001932,0), (88477295,658193274932,1),
  (91028795,1008147446807,0), (91539095,431422971557,0), (91854000,292742077699,0), (92049395,932557345682,0), (93580295,280242769307,1), (94090595,781377143432,0), (94405500,404727412699,0), (96957000,516712747699,1),
  (97152395,554606840057,1), (99508500,628698082699,1), (99703895,904561011932,0), (101234795,252246435557,1), (102060000,740683417699,0), (103786295,602200607432,1), (104806895,526610506307,0), (107163000,964654087699,1),
  (107358395,876564678182,1), (109399595,725384475932,1), (109714500,1076639422699,1), (111440795,574204273682,1), (112266000,110765908324,1), (112461395,498614172557,0), (114817500,222751243324,0), (115012895,848568344432,1),
  (117369000,334736578324,1), (120115895,470617838807,1), (122667395,820572010682,1), (124708595,669391808432,0), (125023500,670692583324,1), (125218895,92667333182,1), (127260095,1019345980307,1), (127575000,782677918324,0),
  (127770395,442621505057,0), (130126500,894663253324,0), (130321895,792575676932,0), (132363095,641395474682,1), (132678000,1006648588324,1), (132873395,64670999432,1), (135229500,40775073949,0), (135424895,414625171307,0),
  (136955795,840169444307,1), (137781000,152760408949,0), (137976395,764579343182,0), (139507295,112264766807,1), (140017595,613399140932,1), (140332500,264745743949,0), (142884000,376731078949,1), (143079395,386628837557,0),
  (145120595,235448635307,1), (145435500,488716413949,1), (145630895,736583009432,1), (147161795,84268433057,1), (147987000,600701748949,0), (149713295,434222604932,0), (150733895,358632503807,0), (153090000,824672418949,0),
  (153285395,708586675682,0), (155641500,936657753949,1), (157878095,907360645307,1), (158193000,1048643088949,1), (160744500,82769574574,0), (163491395,1030544513807,0), (165847500,306740244574,0), (167573795,728184109307,1),
  (168084095,151459634057,1), (168399000,418725579574,0), (170950500,530710914574,1), (171145895,1002548180057,1), (175228295,700187775557,1), (175738595,123463300307,0), (176053500,754681584574,1), (178605000,866666919574,1),
  (180841595,823371644057,1), (181156500,978652254574,1), (183393095,95466966557,1), (183708000,12778740199,1), (188811000,236749410199,0), (191362500,348734745199,0), (193914000,460720080199,0), (195640295,266244602432,0),
  (196465500,572705415199,1)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (79402268570625, 68997856425214, [
  (1386095,37946310211577,1), (2041200,57860914859464,1), (3087095,58570276074077,1), (6463800,33730874800339,0), (6489095,20415939228452,0), (8164800,24450090162214,0), (8190095,41039905090952,0), (8505000,22593933234589,1),
  (8845200,20737776306964,1), (9865800,15169305524089,1), (10546200,11456991668839,0), (11592095,2885568245327,1), (11907000,4032363958339,1), (13293095,23509534107827,1), (13608000,74153847890839,0), (14968800,66729220180339,1),
  (15649200,63016906325089,0), (17010000,55592278614589,1), (17350200,53736121686964,1), (18396095,5979163124702,0), (20097095,26603128987202,0), (20412000,37030709338339,1), (21798095,47227094849702,0), (23499095,67851060712202,0),
  (23814000,18469140062089,0), (25174800,11044512351589,0), (25855200,7332198496339,0), (26901095,29696723866577,1), (28602095,50320689729077,1), (30618000,60748270080214,1), (30958200,58892113152589,0), (31978800,53323642369714,0),
  (32004095,12166352883452,1), (32659200,49611328514464,1), (33679800,44042857731589,1), (33705095,32790318745952,1), (34020000,42186700803964,0), (35380800,34762073093464,0), (35406095,53414284608452,1), (35721000,32905916165839,0),
  (36061200,31049759238214,1), (37107095,74038250470952,0), (37762200,21768974600089,0), (38808095,15259947762827,1), (40509095,35883913625327,1), (41164200,3207405323839,0), (42184800,77041203111589,0), (42210095,56507879487827,0),
  (42525000,75185046183964,1), (42865200,73328889256339,0), (43911095,77131845350327,1), (44226000,65904261545839,1), (45612095,18353542642202,0), (46267200,54767319980089,1), (47287800,49198849197214,1), (47313095,38977508504702,1),
  (50715095,823171659077,0), (52416095,21447137521577,1), (52731000,19500338355214,1), (54091800,12075710644714,0), (54117095,42071103384077,0), (55818095,62695069246577,0), (56473200,78484880721964,1), (57519095,3916766538452,0),
  (58174200,69204096083839,0), (59194800,63635625300964,0), (59220095,24540732400952,0), (59535000,61779468373339,0), (60895800,54354840662839,1), (61576200,50642526807589,1), (62596800,45074056024714,1), (62622095,65788664125952,1),
  (63277200,41361742169464,0), (66339000,24656329820839,0), (67725095,48258293142827,1), (68040000,15375545182714,1), (68380200,13519388255089,1), (69426095,68882259005327,0), (70081200,4238603616964,1), (71101800,78072401404714,0),
  (71127095,10103956297202,1), (73483200,65079302911339,1), (74529095,51351888022202,0), (74844000,57654675200839,1), (76230095,71975853884702,0), (77905800,40949262852214,1), (79632095,33821517039077,1), (80287200,27956164358839,1),
  (81333095,54445482901577,0), (81648000,20531536648339,1), (81988200,18675379720714,0), (83008800,13106908937839,1), (83034095,75069448764077,0), (83689200,9394595082589,1), (84735095,16291146055952,0), (86436095,36915111918452,1),
  (88137095,57539077780952,0), (88792200,60954509738839,1), (89812800,55386038955964,1), (89838095,78163043643452,0), (90153000,53529882028339,0), (91513800,46105254317839,1), (91539095,19384740935327,1), (91854000,44249097390214,0),
  (93214800,36824469679714,1), (93240095,40008706797827,0), (93555000,34968312752089,0), (94941095,60632672660327,1), (95256000,25687528113964,1), (96642095,1854369952202,1), (98343095,22478335814702,0), (98658000,7125958837714,1),
  (98998200,5269801910089,1), (100044095,43102301677202,1), (100699200,75391285842589,0), (101745095,63726267539702,0), (102060000,67966658132089,1), (103761000,58685873493964,1), (104101200,56829716566339,0), (105121800,51261245783464,0),
  (105147095,25571930694077,0), (105802200,47548931928214,1), (106848095,46195896556577,1), (107163000,40124304217714,1), (107503200,38268147290089,1), (108549095,66819862419077,0), (109204200,28987362651964,0), (110224800,23418891869089,1),
  (111951095,28665525573452,0), (112606200,10425793375714,1), (113652095,49289491435952,0), (113967000,3001165665214,0), (114307200,1145008737589,0), (115353095,69913457298452,1), (116008200,71266492670089,1), (117054095,11135154590327,0),
  (118755095,31759120452827,0), (119070000,54561080321464,0), (119410200,52704923393839,0), (120456095,52383086315327,0), (121111200,43424138755714,1), (122157095,73007052177827,1), (123858095,14228749469702,0), (125533800,19294098696589,0),
  (125874000,17437941768964,1), (126214200,15581784841339,1), (127260095,55476681194702,0), (128935800,732529420339,0), (128961095,76100647057202,0), (129616200,76422484135714,1), (130636800,70854013352839,1), (130662095,17322344349077,0),
  (130977000,68997856425214,1)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (1058696914275, 838148078384, [
  (45360,563161866884,0), (68040,425668761134,1), (90720,288175655384,1), (93335,735908472562,0), (113400,150682549634,0), (158760,934393252409,0), (181440,796900146659,0), (204120,659407040909,0),
  (226800,521913935159,0), (249480,384420829409,0), (252095,639663298537,1), (272160,246927723659,1), (294840,109434617909,1), (340200,893145320684,0), (362880,755652214934,1), (385560,618159109184,1),
  (408240,480666003434,1), (410855,543418124512,1), (430920,343172897684,0), (453600,205679791934,0), (476280,68186686184,0), (498960,989390494709,0), (544320,714404283209,1), (567000,576911177459,1),
  (569615,447172950487,0), (589680,439418071709,1), (612360,301924965959,1), (635040,164431860209,0), (680400,948142562984,0), (703080,810649457234,0), (725760,673156351484,0), (728375,350927776462,1),
  (748440,535663245734,1), (771120,398170139984,1), (793800,260677034234,0), (816480,123183928484,0), (839160,1044387737009,0), (861840,906894631259,0), (887135,254682602437,1), (907200,631908419759,0),
  (952560,356922208259,0), (975240,219429102509,1), (1020600,1003139805284,0), (1043280,865646699534,1), (1045895,158437428412,0), (1088640,590660488034,0), (1111320,453167382284,0), (1156680,178181170784,0),
  (1179360,40688065034,0), (1204655,62192254387,1), (1224720,824398767809,1), (1247400,686905662059,0), (1270080,549412556309,0), (1292760,411919450559,0), (1338120,136933239059,1), (1363415,1024643994637,1),
  (1383480,920643941834,0), (1406160,783150836084,0), (1428840,645657730334,0), (1496880,233178413084,1), (1519560,95685307334,1), (1522175,928398820612,1), (1542240,1016889115859,0), (1564920,879396010109,1),
  (1587600,741902904359,1), (1610280,604409798609,0), (1632960,466916692859,1), (1655640,329423587109,0), (1678320,191930481359,0), (1680935,832153646587,0), (1701000,54437375609,0), (1723680,975641184134,0),
  (1746360,838148078384,1)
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
private lemma rowChunk_0 : checkRows orbitTable [1086652, 1101772, 1105552, 1111222, 1133902, 1143352, 1147132, 1149022, 1152802, 1156582] [
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,0,4),(16,0,134),(15,0,145),(14,0,150),(13,0,187),(12,0,190),(11,0,182),(10,0,173),(9,0,165),(8,0,163),(7,0,188),(6,0,175),(5,0,173),(4,0,173),(3,0,182),(2,0,174),(1,0,193),(0,0,97),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,9,18),(16,82,123),(15,48,81),(14,55,66),(13,20,23),(12,147,164),(11,82,114),(10,34,62),(9,159,2),(8,123,134),(7,156,162),(6,140,143),(5,64,93),(4,52,85),(3,10,17),(2,163,14),(1,37,39),(0,0,1),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,48,56),(16,104,5),(15,22,61),(14,147,5),(13,118,126),(12,183,7),(11,62,101),(10,188,39),(9,111,125),(8,155,1),(7,6,12),(6,3,8),(5,167,30),(4,113,152),(3,158,162),(2,51,121),(1,3,6),(0,0,2),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,69,45),(16,139,58),(15,63,120),(14,51,70),(13,79,87),(12,39,79),(11,22,75),(10,130,195),(9,132,148),(8,30,52),(7,163,165),(6,142,147),(5,145,19),(4,109,164),(3,94,102),(2,190,79),(1,38,41),(0,0,3),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,7),(18,4,5),(17,12,62),(16,112,121),(15,62,12),(14,136,17),(13,105,117),(12,55,124),(11,48,183),(10,85,29),(9,47,77),(8,53,92),(7,23,43),(6,9,22),(5,50,174),(4,89,32),(3,9,34),(2,133,144),(1,7,13),(0,0,4),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,72,18),(16,15,57),(15,75,47),(14,131,19),(13,158,176),(12,140,42),(11,170,148),(10,177,146),(9,18,62),(8,128,9),(7,28,49),(6,10,26),(5,127,104),(4,134,114),(3,93,113),(2,160,19),(1,9,17),(0,0,5),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,40,56),(16,32,89),(15,43,31),(14,69,113),(13,75,94),(12,177,83),(11,150,128),(10,137,128),(9,136,27),(8,161,44),(7,71,86),(6,49,62),(5,53,41),(4,16,182),(3,44,72),(2,48,125),(1,160,172),(0,0,6),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,22,4),(16,46,110),(15,118,107),(14,33,86),(13,123,138),(12,193,105),(11,129,116),(10,123,109),(9,40,83),(8,6,65),(7,180,11),(6,146,168),(5,106,96),(4,131,126),(3,22,52),(2,94,181),(1,46,52),(0,0,7),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,59,45),(16,68,147),(15,88,90),(14,126,22),(13,36,55),(12,34,145),(11,100,103),(10,78,81),(9,153,51),(8,39,95),(7,34,60),(6,12,35),(5,29,32),(4,7,12),(3,166,7),(2,187,86),(1,10,20),(0,0,8),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,7),(18,20,13),(17,27,11),(16,86,28),(15,58,72),(14,64,118),(13,131,149),(12,77,187),(11,73,84),(10,42,49),(9,108,9),(8,71,130),(7,78,97),(6,51,69),(5,134,149),(4,64,82),(3,119,157),(2,69,1),(1,163,176),(0,0,9),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_1 : checkRows orbitTable [1196272, 1215172, 1228402, 1234072, 1243522, 1247302, 1260532, 1271872, 1300222, 1319122] [
  [(0,0,0),(20,0,1),(19,11,7),(18,4,5),(17,34,62),(16,9,96),(15,15,134),(14,16,103),(13,38,72),(12,51,43),(11,173,117),(10,15,149),(9,72,5),(8,64,158),(7,15,59),(6,153,17),(5,148,98),(4,36,168),(3,33,91),(2,28,148),(1,50,68),(0,0,10),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,7,45),(16,115,126),(15,35,44),(14,7,110),(13,148,2),(12,26,58),(11,38,45),(10,11,20),(9,28,134),(8,49,164),(7,27,75),(6,157,25),(5,125,137),(4,136,143),(3,184,63),(2,76,93),(1,54,75),(0,0,11),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,7),(18,12,9),(17,36,39),(16,37,95),(15,24,67),(14,96,56),(13,115,162),(12,153,2),(11,136,185),(10,57,113),(9,115,78),(8,157,119),(7,77,119),(6,23,68),(5,131,177),(4,67,117),(3,32,104),(2,2,70),(1,24,45),(0,0,12),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,55,25),(16,70,152),(15,65,127),(14,152,121),(13,77,127),(12,6,76),(11,89,163),(10,7,68),(9,138,99),(8,35,2),(7,42,85),(6,162,43),(5,108,170),(4,59,127),(3,156,41),(2,140,41),(1,56,82),(0,0,13),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,44,50),(16,125,85),(15,80,1),(14,149,123),(13,135,183),(12,98,174),(11,29,120),(10,97,6),(9,110,85),(8,116,88),(7,44,96),(6,165,44),(5,1,99),(4,118,26),(3,42,120),(2,164,117),(1,57,87),(0,0,14),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,9,18),(16,145,123),(15,48,142),(14,89,66),(13,47,99),(12,129,18),(11,192,105),(10,53,167),(9,68,52),(8,147,122),(7,84,138),(6,27,78),(5,111,37),(4,175,97),(3,183,82),(2,54,26),(1,28,49),(0,0,15),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,7),(18,20,13),(17,38,11),(16,66,93),(15,32,3),(14,18,8),(13,7,74),(12,67,168),(11,91,53),(10,115,71),(9,1,154),(8,87,75),(7,125,187),(6,63,113),(5,116,76),(4,105,60),(3,31,117),(2,170,10),(1,184,19),(0,0,16),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,6,56),(16,133,51),(15,119,115),(14,138,137),(13,121,178),(12,166,99),(11,16,7),(10,193,185),(9,45,43),(8,12,11),(7,62,118),(6,171,56),(5,69,65),(4,94,92),(3,92,178),(2,43,139),(1,61,98),(0,0,17),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,7),(18,4,5),(17,43,62),(16,141,12),(15,149,64),(14,125,148),(13,106,175),(12,41,19),(11,195,78),(10,87,170),(9,126,150),(8,79,102),(7,76,145),(6,177,67),(5,128,28),(4,68,146),(3,128,51),(2,124,158),(1,67,110),(0,0,18),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,19,45),(16,91,36),(15,17,140),(14,117,2),(13,37,110),(12,15,37),(11,56,9),(10,80,35),(9,76,114),(8,67,107),(7,83,160),(6,1,77),(5,109,67),(4,176,128),(3,101,28),(2,179,105),(1,72,116),(0,0,19),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_2 : checkRows orbitTable [1336132, 1347472, 1351252, 1355032, 1385272, 1394722, 1402282, 1413622, 1426852, 1432522] [
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,10,4),(16,35,45),(15,138,141),(14,143,39),(13,101,179),(12,179,28),(11,124,132),(10,95,103),(9,131,31),(8,36,94),(7,164,67),(6,76,149),(5,40,46),(4,160,167),(3,90,25),(2,188,195),(1,5,44),(0,0,20),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,54,50),(16,98,1),(15,53,94),(14,105,13),(13,18,107),(12,91,156),(11,43,79),(10,171,25),(9,4,69),(8,129,27),(7,98,185),(6,7,91),(5,169,31),(4,148,6),(3,144,89),(2,58,127),(1,76,123),(0,0,21),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,21,18),(16,124,33),(15,26,74),(14,42,107),(13,114,17),(12,119,195),(11,18,69),(10,131,190),(9,120,37),(8,162,68),(7,139,41),(6,46,124),(5,94,147),(4,25,77),(3,100,43),(2,150,31),(1,42,85),(0,0,22),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,58,56),(16,144,72),(15,2,54),(14,134,47),(13,28,116),(12,160,47),(11,180,55),(10,92,156),(9,80,155),(8,21,99),(7,173,82),(6,80,161),(5,13,78),(4,86,142),(3,54,2),(2,37,146),(1,8,48),(0,0,23),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,7),(18,20,13),(17,5,11),(16,11,53),(15,106,83),(14,92,26),(13,64,160),(12,52,186),(11,156,123),(10,160,133),(9,67,7),(8,105,41),(7,111,29),(6,13,108),(5,132,105),(4,178,151),(3,76,40),(2,167,23),(1,84,137),(0,0,24),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,7),(18,12,9),(17,64,39),(16,63,142),(15,122,123),(14,87,30),(13,120,40),(12,132,94),(11,80,81),(10,60,61),(9,49,151),(8,16,126),(7,120,40),(6,15,112),(5,33,34),(4,50,51),(3,154,118),(2,191,90),(1,86,142),(0,0,25),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,69,45),(16,105,58),(15,63,86),(14,112,70),(13,129,51),(12,9,178),(11,33,59),(10,180,13),(9,118,73),(8,80,25),(7,9,117),(6,87,11),(5,59,80),(4,165,3),(3,64,39),(2,175,113),(1,15,62),(0,0,26),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,42,18),(16,19,14),(15,143,30),(14,80,41),(13,50,155),(12,116,108),(11,143,12),(10,55,124),(9,159,116),(8,4,134),(7,128,58),(6,19,116),(5,4,70),(4,156,31),(3,116,99),(2,46,39),(1,91,150),(0,0,27),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,7),(18,20,13),(17,66,11),(16,90,140),(15,132,50),(14,10,141),(13,10,132),(12,48,65),(11,46,153),(10,118,27),(9,89,63),(8,113,85),(7,172,106),(6,58,159),(5,10,112),(4,87,181),(3,153,137),(2,165,25),(1,53,115),(0,0,28),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,7),(18,2,15),(17,16,70),(16,127,39),(15,7,110),(14,71,50),(13,159,95),(12,100,117),(11,2,126),(10,51,174),(9,103,87),(8,160,137),(7,140,74),(6,21,127),(5,172,107),(4,78,11),(3,88,74),(2,100,189),(1,96,155),(0,0,29),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_3 : checkRows orbitTable [1440082, 1449532, 1460872, 1470322, 1483552, 1498672, 1508122, 1511902, 1517572, 1521352] [
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,22,4),(16,16,110),(15,118,73),(14,97,86),(13,167,103),(12,170,8),(11,146,94),(10,169,126),(9,26,12),(8,55,37),(7,32,153),(6,96,32),(5,16,160),(4,13,145),(3,181,175),(2,73,8),(1,23,77),(0,0,30),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,7),(18,14,21),(17,8,32),(16,69,48),(15,130,113),(14,94,91),(13,43,161),(12,68,113),(11,71,60),(10,69,48),(9,166,157),(8,131,124),(7,38,158),(6,97,41),(5,103,83),(4,62,49),(3,75,71),(2,111,72),(1,25,80),(0,0,31),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,52,4),(16,135,3),(15,39,59),(14,58,62),(13,146,90),(12,167,49),(11,188,14),(10,143,163),(9,40,46),(8,59,65),(7,154,94),(6,24,141),(5,54,72),(4,57,74),(3,127,129),(2,185,11),(1,99,167),(0,0,32),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,7),(18,14,21),(17,41,32),(16,31,87),(15,55,98),(14,53,67),(13,16,147),(12,64,152),(11,112,165),(10,45,94),(9,10,25),(8,135,151),(7,159,105),(6,28,144),(5,136,178),(4,111,154),(3,19,27),(2,9,75),(1,101,170),(0,0,33),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,65,25),(16,109,62),(15,37,121),(14,142,9),(13,170,122),(12,185,106),(11,25,110),(10,102,1),(9,101,129),(8,76,101),(7,13,152),(6,64,14),(5,141,45),(4,39,124),(3,53,66),(2,126,62),(1,60,130),(0,0,34),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,7),(18,12,9),(17,2,39),(16,43,56),(15,97,46),(14,40,81),(13,1,142),(12,122,80),(11,102,49),(10,135,84),(9,95,137),(8,28,74),(7,171,126),(6,37,158),(5,7,144),(4,88,35),(3,62,87),(2,84,102),(1,107,182),(0,0,35),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,7),(18,4,5),(17,61,62),(16,94,143),(15,109,89),(14,35,84),(13,63,14),(12,17,182),(11,36,15),(10,41,18),(9,72,117),(8,110,158),(7,177,136),(6,40,166),(5,95,74),(4,132,116),(3,143,168),(2,116,176),(1,109,186),(0,0,36),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,7),(18,14,21),(17,30,32),(16,117,24),(15,82,70),(14,130,20),(13,157,113),(12,60,22),(11,10,190),(10,2,181),(9,36,79),(8,139,22),(7,31,174),(6,70,31),(5,14,184),(4,14,184),(3,98,122),(2,7,80),(1,65,145),(0,0,37),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,51,18),(16,150,78),(15,125,129),(14,29,88),(13,119,78),(12,109,92),(11,162,166),(10,134,139),(9,53,100),(8,18,78),(7,184,144),(6,42,172),(5,175,180),(4,5,15),(3,30,61),(2,143,49),(1,112,189),(0,0,38),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,17,56),(16,18,114),(15,95,108),(14,124,23),(13,32,174),(12,144,127),(11,134,154),(10,93,112),(9,8,64),(8,51,111),(7,37,183),(6,72,39),(5,100,115),(4,63,84),(3,173,20),(2,29,161),(1,70,149),(0,0,39),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_4 : checkRows orbitTable [1525132, 1549702, 1553482, 1578052, 1583722, 1593172, 1600732, 1630972, 1634752, 1638532] [
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,55,25),(16,38,152),(15,65,92),(14,60,121),(13,128,91),(12,180,173),(11,104,139),(10,50,86),(9,123,33),(8,83,148),(7,79,39),(6,106,71),(5,20,51),(4,125,150),(3,125,164),(2,123,65),(1,35,113),(0,0,40),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,7),(18,4,5),(17,53,62),(16,25,75),(15,133,57),(14,111,36),(13,9,169),(12,13,59),(11,115,34),(10,186,99),(9,92,19),(8,118,32),(7,52,21),(6,75,50),(5,162,77),(4,42,140),(3,29,79),(2,114,182),(1,74,157),(0,0,41),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,7),(18,14,21),(17,20,32),(16,47,111),(15,104,36),(14,49,133),(13,111,85),(12,54,97),(11,90,23),(10,142,70),(9,55,142),(8,150,70),(7,87,66),(6,111,83),(5,82,8),(4,104,30),(3,172,37),(2,5,87),(1,40,120),(0,0,42),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,7),(18,2,15),(17,16,70),(16,30,39),(15,7,10),(14,100,50),(13,184,163),(12,88,175),(11,107,111),(10,82,88),(9,24,130),(8,13,125),(7,68,48),(6,81,60),(5,44,47),(4,19,22),(3,73,135),(2,192,3),(1,79,169),(0,0,43),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,40,56),(16,65,89),(15,43,66),(14,6,113),(13,145,130),(12,134,45),(11,68,83),(10,26,43),(9,45,152),(8,62,11),(7,30,10),(6,49,30),(5,11,41),(4,16,38),(3,6,72),(2,130,166),(1,121,18),(0,0,44),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,7),(18,20,13),(17,27,11),(16,119,28),(15,58,105),(14,1,118),(13,15,188),(12,29,148),(11,193,52),(10,121,168),(9,17,139),(8,136,96),(7,35,20),(6,51,38),(5,97,149),(4,64,121),(3,86,157),(2,157,36),(1,122,22),(0,0,45),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,31,18),(16,10,97),(15,6,69),(14,25,151),(13,26,6),(12,104,36),(11,140,24),(10,40,117),(9,91,60),(8,29,166),(7,110,103),(6,114,107),(5,123,12),(4,183,73),(3,180,70),(2,141,57),(1,47,135),(0,0,46),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,49,45),(16,27,81),(15,111,96),(14,140,135),(13,62,60),(12,189,176),(11,108,86),(10,108,89),(9,76,71),(8,114,107),(7,61,56),(6,55,54),(5,58,43),(4,98,76),(3,18,109),(2,61,135),(1,126,32),(0,0,47),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,7),(18,20,13),(17,15,11),(16,52,116),(15,85,78),(14,79,75),(13,156,154),(12,23,20),(11,76,72),(10,65,56),(9,41,39),(8,144,142),(7,95,93),(6,89,88),(5,164,159),(4,153,141),(3,160,65),(2,155,42),(1,93,195),(0,0,48),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,54,50),(16,71,1),(15,53,56),(14,12,13),(13,69,70),(12,71,73),(11,58,64),(10,33,36),(9,158,160),(8,5,7),(7,133,135),(6,121,122),(5,85,90),(4,27,34),(3,114,23),(2,45,152),(1,51,151),(0,0,49),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_5 : checkRows orbitTable [1644202, 1659322, 1682002, 1700902, 1716022, 1723582, 1733032, 1751932, 1753822, 1782172] [
  [(0,0,0),(20,0,1),(19,9,7),(18,12,9),(17,2,39),(16,101,56),(15,97,117),(14,73,81),(13,31,34),(12,111,121),(11,17,37),(10,162,187),(9,14,20),(8,56,63),(7,100,102),(6,92,95),(5,63,81),(4,23,45),(3,50,151),(2,186,118),(1,95,2),(0,0,50),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,13,50),(16,34,44),(15,146,40),(14,128,146),(13,48,56),(12,66,102),(11,96,167),(10,10,75),(9,4,29),(8,10,27),(7,73,81),(6,59,65),(5,118,183),(4,72,135),(3,60,167),(2,147,154),(1,132,43),(0,0,51),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,7),(18,2,15),(17,28,70),(16,13,103),(15,144,103),(14,57,95),(13,73,89),(12,81,157),(11,127,74),(10,152,105),(9,74,112),(8,26,72),(7,116,134),(6,100,110),(5,21,161),(4,55,2),(3,171,103),(2,85,13),(1,100,14),(0,0,52),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,1,50),(16,118,131),(15,9,16),(14,48,101),(13,181,22),(12,61,171),(11,184,194),(10,148,158),(9,32,81),(8,17,77),(7,127,150),(6,102,115),(5,181,6),(4,159,170),(3,140,78),(2,145,159),(1,103,21),(0,0,53),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,7),(18,4,5),(17,12,62),(16,54,121),(15,62,112),(14,102,17),(13,13,45),(12,194,143),(11,70,130),(10,189,47),(9,22,88),(8,141,47),(7,99,124),(6,66,94),(5,60,114),(4,24,80),(3,152,97),(2,107,194),(1,146,58),(0,0,54),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,7),(18,2,15),(17,16,70),(16,92,39),(15,7,77),(14,132,50),(13,25,58),(12,78,30),(11,21,98),(10,107,194),(9,94,15),(8,33,117),(7,176,19),(6,133,164),(5,87,166),(4,137,37),(3,59,8),(2,82,17),(1,64,185),(0,0,55),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,3,25),(16,148,129),(15,18,116),(14,127,54),(13,82,112),(12,161,131),(11,144,66),(10,12,125),(9,70,162),(8,115,31),(7,181,26),(6,135,170),(5,168,92),(4,10,120),(3,138,95),(2,115,83),(1,66,188),(0,0,56),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,52,4),(16,99,3),(15,39,25),(14,120,62),(13,5,53),(12,138,150),(11,3,177),(10,9,176),(9,26,121),(8,100,37),(7,4,47),(6,139,4),(5,150,130),(4,119,101),(3,107,67),(2,168,32),(1,71,1),(0,0,57),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,37,25),(16,113,20),(15,114,99),(14,90,28),(13,61,100),(12,159,172),(11,187,169),(10,178,161),(9,82,30),(8,120,60),(7,115,157),(6,74,109),(5,17,2),(4,56,41),(3,84,49),(2,15,88),(1,152,73),(0,0,58),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,7),(18,14,21),(17,71,32),(16,122,136),(15,148,49),(14,77,44),(13,46,96),(12,31,95),(11,171,54),(10,73,147),(9,10,140),(8,14,151),(7,130,182),(6,79,120),(5,79,155),(4,29,107),(3,124,108),(2,91,112),(1,156,83),(0,0,59),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_6 : checkRows orbitTable [1810522, 1829422, 1836982, 1838872, 1846432, 1852102, 1855882, 1857772, 1867222, 1880452] [
  [(0,0,0),(20,0,1),(19,9,7),(18,12,9),(17,36,39),(16,130,95),(15,24,5),(14,65,56),(13,33,93),(12,103,14),(11,160,133),(10,164,136),(9,95,90),(8,81,74),(7,147,18),(6,82,132),(5,143,117),(4,4,163),(3,170,165),(2,173,132),(1,162,97),(0,0,60),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,9,18),(16,82,123),(15,48,81),(14,55,66),(13,144,23),(12,82,32),(11,26,57),(10,159,3),(9,53,59),(8,69,78),(7,156,36),(6,84,143),(5,122,157),(4,115,139),(3,136,145),(2,27,71),(1,166,102),(0,0,61),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,14,25),(16,128,42),(15,151,38),(14,85,98),(13,150,39),(12,151,115),(11,164,30),(10,83,140),(9,123,144),(8,127,148),(7,51,114),(6,150,48),(5,153,24),(4,46,103),(3,48,57),(2,12,96),(1,89,29),(0,0,62),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,69,45),(16,139,58),(15,63,120),(14,51,70),(13,11,87),(12,169,135),(11,152,20),(10,58,129),(9,28,48),(8,145,164),(7,163,46),(6,87,147),(5,22,80),(4,165,43),(3,26,39),(2,55,153),(1,168,106),(0,0,63),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,1,50),(16,26,131),(15,9,84),(14,82,101),(13,24,98),(12,46,24),(11,88,179),(10,175,67),(9,98,122),(8,38,66),(7,57,123),(6,151,53),(5,52,135),(4,102,180),(3,123,142),(2,34,169),(1,90,31),(0,0,64),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,7),(18,12,9),(17,24,39),(16,59,29),(15,45,137),(14,139,11),(13,168,59),(12,96,93),(11,51,157),(10,122,32),(9,115,146),(8,86,119),(7,16,92),(6,119,18),(5,27,124),(4,95,9),(3,58,77),(2,171,138),(1,127,69),(0,0,65),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,60,4),(16,80,67),(15,20,124),(14,76,106),(13,81,153),(12,126,128),(11,28,142),(10,76,5),(9,75,106),(8,121,152),(7,63,132),(6,154,57),(5,133,61),(4,149,79),(3,15,35),(2,60,44),(1,94,36),(0,0,66),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,46,25),(16,88,83),(15,91,28),(14,43,78),(13,133,19),(12,149,155),(11,13,135),(10,54,184),(9,138,11),(8,133,2),(7,167,65),(6,90,156),(5,182,119),(4,93,21),(3,179,13),(2,110,99),(1,173,114),(0,0,67),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,35,50),(16,146,21),(15,101,68),(14,38,83),(13,186,80),(12,44,72),(11,137,93),(10,150,114),(9,110,156),(8,42,88),(7,175,72),(6,93,163),(5,84,48),(4,138,108),(3,69,96),(2,137,172),(1,175,118),(0,0,68),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,59,45),(16,68,147),(15,88,90),(14,126,22),(13,152,55),(12,165,12),(11,40,41),(10,19,23),(9,50,96),(8,153,40),(7,34,113),(6,125,35),(5,88,91),(4,69,71),(3,105,132),(2,53,156),(1,134,78),(0,0,69),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_7 : checkRows orbitTable [1895572, 1899352, 1908802, 1922032, 1940932, 1946602, 1950382, 1952272, 1974952, 1990072] [
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,68,56),(16,2,137),(15,139,19),(14,24,93),(13,171,76),(12,110,184),(11,119,172),(10,46,100),(9,45,102),(8,108,11),(7,3,91),(6,99,2),(5,146,5),(4,122,166),(3,112,155),(2,18,193),(1,181,124),(0,0,70),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,37,25),(16,22,20),(15,114,4),(14,119,28),(13,86,173),(12,146,25),(11,92,158),(10,14,72),(9,163,66),(8,138,45),(7,45,131),(6,128,45),(5,71,126),(4,177,54),(3,68,110),(2,108,103),(1,138,88),(0,0,71),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,23,50),(16,74,108),(15,128,34),(14,114,34),(13,140,52),(12,38,130),(11,31,113),(10,106,8),(9,133,54),(8,48,132),(7,50,143),(6,129,47),(5,151,55),(4,47,130),(3,150,5),(2,134,178),(1,140,92),(0,0,72),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,49,45),(16,151,81),(15,111,60),(14,46,135),(13,109,21),(12,162,87),(11,122,67),(10,157,101),(9,65,164),(8,156,84),(7,90,2),(6,169,86),(5,156,101),(4,157,106),(3,177,45),(2,50,162),(1,104,55),(0,0,73),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,26,25),(16,102,106),(15,135,136),(14,37,145),(13,41,141),(12,139,101),(11,178,181),(10,153,154),(9,21,124),(8,146,90),(7,104,17),(6,174,98),(5,138,140),(4,81,83),(3,149,21),(2,104,109),(1,108,59),(0,0,74),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,7),(18,20,13),(17,47,11),(16,138,7),(15,13,27),(14,99,52),(13,180,104),(12,192,163),(11,141,159),(10,96,120),(9,41,147),(8,20,142),(7,69,170),(6,134,61),(5,110,129),(4,75,96),(3,83,148),(2,38,68),(1,148,105),(0,0,75),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,13,50),(16,4,44),(15,146,11),(14,32,146),(13,97,12),(12,33,4),(11,109,145),(10,52,90),(9,158,107),(8,58,7),(7,108,25),(6,176,103),(5,38,66),(4,129,162),(3,38,106),(2,131,183),(1,111,63),(0,0,76),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,7),(18,2,15),(17,67,70),(16,17,61),(15,51,87),(14,4,115),(13,143,66),(12,53,27),(11,95,138),(10,37,74),(9,57,13),(8,73,24),(7,33,142),(6,105,34),(5,86,121),(4,70,110),(3,14,85),(2,177,33),(1,192,147),(0,0,77),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,9,18),(16,145,123),(15,48,142),(14,89,66),(13,166,99),(12,75,89),(11,125,42),(10,191,104),(9,120,97),(8,89,68),(7,84,8),(6,140,78),(5,171,93),(4,52,155),(3,121,17),(2,120,89),(1,154,117),(0,0,78),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,7),(18,14,21),(17,20,32),(16,77,111),(15,104,76),(14,144,133),(13,185,124),(12,10,63),(11,19,174),(10,31,192),(9,113,104),(8,46,34),(7,55,169),(6,111,52),(5,49,8),(4,104,66),(3,134,37),(2,77,129),(1,4,159),(0,0,79),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_8 : checkRows orbitTable [1997632, 2022202, 2031652, 2037322, 2065672, 2078902, 2097802, 2107252, 2112922, 2120482] [
  [(0,0,0),(20,0,1),(19,9,7),(18,12,9),(17,24,39),(16,120,29),(15,45,33),(14,15,11),(13,4,134),(12,86,141),(11,155,147),(10,141,132),(9,38,35),(8,109,103),(7,129,70),(6,6,117),(5,75,68),(4,33,20),(3,47,141),(2,63,149),(1,119,81),(0,0,80),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,22,4),(16,107,110),(15,118,8),(14,68,86),(13,84,30),(12,114,21),(11,168,44),(10,79,144),(9,0,23),(8,143,163),(7,107,54),(6,146,101),(5,35,96),(4,131,17),(3,133,52),(2,56,59),(1,161,129),(0,0,81),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,7),(18,14,21),(17,8,32),(16,8,48),(15,130,42),(14,63,91),(13,139,92),(12,5,123),(11,99,1),(10,172,77),(9,141,3),(8,54,82),(7,109,64),(6,148,104),(5,113,23),(4,1,99),(3,24,131),(2,74,136),(1,165,133),(0,0,82),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,31,18),(16,41,97),(15,6,102),(14,122,151),(13,102,54),(12,70,191),(11,61,175),(10,119,38),(9,159,34),(8,97,134),(7,80,24),(6,114,73),(5,89,12),(4,183,112),(3,147,70),(2,22,97),(1,11,180),(0,0,83),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,65,25),(16,50,62),(15,37,52),(14,109,9),(13,88,49),(12,125,112),(11,47,63),(10,16,28),(9,82,143),(8,165,60),(7,88,53),(6,118,85),(5,152,163),(4,158,172),(3,4,126),(2,98,119),(1,16,191),(0,0,84),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,21,18),(16,124,33),(15,26,74),(14,42,107),(13,57,17),(12,62,74),(11,149,4),(10,63,127),(9,18,84),(8,104,9),(7,139,101),(6,155,124),(5,158,25),(4,90,133),(3,36,169),(2,20,101),(1,174,153),(0,0,85),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,7),(18,2,15),(17,67,70),(16,76,61),(15,51,147),(14,31,115),(13,165,137),(12,40,84),(11,6,118),(10,59,179),(9,128,56),(8,93,15),(7,146,112),(6,160,130),(5,139,62),(4,8,123),(3,3,146),(2,67,47),(1,177,158),(0,0,86),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,55,25),(16,132,152),(15,65,23),(14,27,121),(13,42,8),(12,120,188),(11,131,77),(10,155,110),(9,101,42),(8,3,101),(7,151,122),(6,162,137),(5,39,170),(4,59,18),(3,81,41),(2,95,122),(1,179,164),(0,0,87),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,7),(18,20,13),(17,5,11),(16,11,53),(15,106,83),(14,92,26),(13,182,160),(12,181,56),(11,85,65),(10,98,64),(9,119,61),(8,50,154),(7,111,89),(6,126,108),(5,3,165),(4,58,28),(3,12,163),(2,30,81),(1,26,12),(0,0,88),(0,0,0)],
  [(0,0,0),(20,0,1),(19,1,7),(18,18,1),(17,9,18),(16,55,123),(15,48,41),(14,116,66),(13,3,172),(12,57,133),(11,35,32),(10,24,17),(9,44,145),(8,112,57),(7,5,168),(6,27,5),(5,42,37),(4,175,169),(3,111,82),(2,16,106),(1,139,125),(0,0,89),(0,0,0)]
] = true := by decide +kernel

set_option maxRecDepth 4096 in
private lemma rowChunk_9 : checkRows orbitTable [2126152, 2129932, 2139382, 2145052, 2148832, 2150722, 2173402, 2179072] [
  [(0,0,0),(20,0,1),(19,0,7),(18,0,3),(17,33,4),(16,84,23),(15,93,100),(14,21,129),(13,151,136),(12,107,1),(11,189,5),(10,151,165),(9,58,6),(8,159,106),(7,161,141),(6,167,145),(5,9,26),(4,171,179),(3,46,16),(2,151,66),(1,183,171),(0,0,90),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,69,45),(16,105,58),(15,63,86),(14,112,70),(13,67,51),(12,142,50),(11,161,186),(10,116,138),(9,16,127),(8,19,140),(7,9,179),(6,29,11),(5,120,142),(4,44,65),(3,1,161),(2,40,180),(1,141,128),(0,0,91),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,7),(18,2,15),(17,57,70),(16,6,149),(15,79,126),(14,108,72),(13,125,108),(12,35,154),(11,87,151),(10,21,66),(9,149,109),(8,98,61),(7,14,1),(6,33,16),(5,15,73),(4,100,144),(3,80,55),(2,64,52),(1,143,131),(0,0,92),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,7),(18,6,17),(17,6,56),(16,40,51),(15,119,14),(14,14,137),(13,83,71),(12,90,16),(11,50,121),(10,145,30),(9,8,135),(8,149,111),(7,166,155),(6,171,152),(5,176,65),(4,94,161),(3,11,178),(2,6,21),(1,187,178),(0,0,93),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,7),(18,16,11),(17,46,25),(16,60,83),(15,91,152),(14,104,78),(13,177,164),(12,118,69),(11,27,106),(10,111,4),(9,123,93),(8,8,148),(7,22,7),(6,36,20),(5,102,179),(4,147,48),(3,159,139),(2,92,128),(1,144,136),(0,0,94),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,7),(18,10,19),(17,29,45),(16,73,100),(15,150,71),(14,74,45),(13,44,35),(12,137,85),(11,11,97),(10,91,183),(9,28,161),(8,23,164),(7,137,121),(6,131,123),(5,154,56),(4,91,174),(3,130,115),(2,142,184),(1,30,27),(0,0,95),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,7),(18,4,5),(17,43,62),(16,49,12),(15,149,131),(14,3,148),(13,68,65),(12,158,136),(11,39,8),(10,44,22),(9,92,86),(8,43,32),(7,186,178),(6,177,173),(5,57,28),(4,68,40),(3,56,51),(2,78,35),(1,194,190),(0,0,96),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,7),(18,8,7),(17,63,50),(16,79,64),(15,29,21),(14,61,59),(13,29,27),(12,11,3),(11,191,176),(10,182,166),(9,110,105),(8,91,88),(7,149,148),(6,138,136),(5,36,18),(4,61,53),(3,176,174),(2,24,4),(1,34,33),(0,0,98),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (forall_append (checkRows_sound orbitTable_ok rowChunk_6) (forall_append (checkRows_sound orbitTable_ok rowChunk_7) (forall_append (checkRows_sound orbitTable_ok rowChunk_8) (checkRows_sound orbitTable_ok rowChunk_9)))))))))

end A249609OrbitCert

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  A249609OrbitCert.all_rows
