import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- 下降階乗22の商を2進長除法で求め、45個の余りの周期を使って129行の桁和が偶数であることを示す。 -/
-- Credit: @para1lel (shared-orbit certificate for the sibling step, PR #390873)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fca6ba2ca185e2bc2c5d1bf159ade2ff9100b0fb/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/392884
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace A249609OrbitProof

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
      congr 1; omega
  obtain ⟨⟨x, y⟩, hxy⟩ := Exists.intro (run d b e) rfl
  have hj := chain hd start hxy
  rw [he, rep] at hj
  have hx := congrArg Prod.fst hj
  have hy := congrArg Prod.snd hj
  have hym : wt ((b * 2 ^ e) / d) % 2 = y := congrArg Prod.snd hxy
  dsimp only at hx hy
  rw [hxy, ← hx]; congr 1; omega

private theorem scaleRun {d a w r p : ℕ} (g : ℕ) (hg : 0 < g)
    (h : run d a w = (r, p)) : run (g * d) (g * a) w = (g * r, p) := by
  simpa only [run, state, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ hg]
    using congrArg (fun s : ℕ × ℕ => (g * s.1, s.2)) h

private theorem zeroRun (d w : ℕ) : run d 0 w = (0, 0) := by simp [run, state, wt]

private def folded : ℕ → ℕ → ℕ
  | 0, n => wt n % 2
  | j + 1, n => let k := 1 <<< j; folded j ((n >>> k) ^^^ (n &&& ((1 <<< k) - 1)))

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
  | j + 1, a, x => let v := a * m; blocks22 d q m j (v % d) (x ^^^ (a * q + v / d))

private theorem blocks22_spec (d w : ℕ) (hd : 0 < d) (j a x : ℕ) (ha : a < d) :
    blocks22 d (2 ^ w / d) (2 ^ w % d) j a x =
      ((a * 2 ^ (j * w)) % d, (wt x + wt ((a * 2 ^ (j * w)) / d)) % 2) := by
  induction j generalizing a x with
  | zero => simp [blocks22, folded_spec, ha, Nat.mod_eq_of_lt, Nat.div_eq_of_lt, wt]
  | succ j ih =>
    let v := a * (2 ^ w % d)
    have hv : a * 2 ^ w = v + a * (2 ^ w / d) * d := by
      dsimp [v]; conv_lhs => rw [← Nat.mod_add_div (2 ^ w) d]
      ring
    have hr : (a * 2 ^ w) % d = v % d := by rw [hv, Nat.add_mul_mod_self_right]
    have hq : (a * 2 ^ w) / d = a * (2 ^ w / d) + v / d := by
      rw [hv, Nat.add_mul_div_right _ _ hd, Nat.add_comm]
    have h1 : run d a w = (v % d, wt (a * (2 ^ w / d) + v / d) % 2) := by simp only [run, state, hr, hq]
    have hj := chain (c := (v % d * 2 ^ (j * w)) % d) (q := wt ((v % d * 2 ^ (j * w)) / d) % 2) hd h1 rfl
    rw [show w + j * w = (j + 1) * w by rw [Nat.succ_mul, Nat.add_comm]] at hj
    have he1 := congrArg Prod.fst hj; have he2 := congrArg Prod.snd hj
    change (a * 2 ^ ((j + 1) * w)) % d = _ at he1
    change wt ((a * 2 ^ ((j + 1) * w)) / d) % 2 = _ at he2
    simp only [blocks22, ih _ _ (Nat.mod_lt _ hd)]
    rw [he1]; congr 1
    have hxor := xorParity x (a * (2 ^ w / d) + v / d)
    change (wt (x ^^^ (a * (2 ^ w / d) + v / d)) + wt ((v % d * 2 ^ (j * w)) / d)) % 2 = _
    omega

private def exp22 : ℕ := 4194304
private def checkSegQM (d q m a e : ℕ) : ℕ × ℕ :=
  if e < exp22 then let n := a <<< e; (n % d, folded 22 (n / d))
  else let s := blocks22 d q m (e / exp22) a 0; let n := s.1 <<< (e % exp22); (n % d, (s.2 + folded 22 (n / d)) % 2)

private def twoPow22 : ℕ := (1 : ℕ) <<< exp22
private lemma twoPow22_eq : twoPow22 = 2 ^ exp22 := by unfold twoPow22; rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem segmentQM {d a e r p : ℕ} (hd : 0 < d) (ha : a < d)
    (h : checkSegQM d (twoPow22 / d) (twoPow22 % d) a e = (r, p)) : run d a e = (r, p) := by
  rw [← h, twoPow22_eq]; unfold checkSegQM
  by_cases hlt : e < exp22
  · rw [if_pos hlt]; simp only [run, state, Nat.shiftLeft_eq, folded_spec]
  · rw [if_neg hlt]
    simp only [Nat.shiftLeft_eq, blocks22_spec d exp22 hd _ _ _ ha, folded_spec, show wt 0 = 0 by rfl, Nat.zero_add]
    conv_lhs => rw [← Nat.div_add_mod' e exp22]
    simpa only [Nat.add_mod_mod] using (chain (d := d) (a := a) (w := e / exp22 * exp22) (u := e % exp22) hd rfl rfl)

private abbrev Point := ℕ × ℕ × ℕ
private abbrev edge (d : ℕ) (s t : Point) : Prop :=
  s.1 ≤ t.1 ∧ s.2.1 < d ∧ t.2.2 < 2 ∧ checkSegQM d (twoPow22 / d) (twoPow22 % d) s.2.1 (t.1 - s.1) = (t.2.1, (s.2.2 + t.2.2) % 2)
private inductive Path (d : ℕ) : Point → List Point → Prop where
  | nil (s) : Path d s []
  | cons {s t ts} : edge d s t → Path d t ts → Path d s (t :: ts)
private def checkPathQM (d q m : ℕ) : Point → List Point → Bool
  | _, [] => true
  | s, t :: ts => decide (s.1 ≤ t.1) && decide (s.2.1 < d) && decide (t.2.2 < 2) &&
    (checkSegQM d q m s.2.1 (t.1 - s.1) == (t.2.1, (s.2.2 + t.2.2) % 2)) && checkPathQM d q m t ts
private theorem checkPathQM_sound {d : ℕ} : ∀ {s : Point} {ts : List Point},
    checkPathQM d (twoPow22 / d) (twoPow22 % d) s ts = true → Path d s ts
  | s, [], _ => Path.nil s
  | s, t :: ts, h => by
    simp only [checkPathQM, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact Path.cons ⟨h1, h2, h3, h4⟩ (checkPathQM_sound h5)
private theorem locate {d a : ℕ} (hd : 0 < d) {s : Point} {ts : List Point} (h : Path d s ts)
    (hs : run d a s.1 = s.2) (z : Point) (hz : z ∈ s :: ts) : run d a z.1 = z.2 := by
  induction h with
  | nil s => obtain rfl := List.mem_singleton.mp hz; exact hs
  | @cons s t ts hh _ ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hs
    rcases hh with ⟨hle, hlt, hpar, he⟩
    apply ih _ hz
    obtain ⟨u, b, p⟩ := s; obtain ⟨v, c, q⟩ := t; dsimp only at hs hle hlt hpar he ⊢
    have hj := chain hd hs (segmentQM hd hlt he); rw [Nat.add_sub_of_le hle] at hj; rw [hj]; congr 1; omega
private def pick (a : ℕ) (xs : List Point) (i : ℕ) : Point := ((0, a, 0) :: xs).getD i (0, a, 0)
private theorem pick_mem (a : ℕ) (xs : List Point) (i : ℕ) : pick a xs i ∈ (0, a, 0) :: xs := by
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
  let B := 2 ^ w; let pad := if b then B - 1 else 0
  have hB : 0 < B := Nat.two_pow_pos _
  have hpad : pad < 2 ^ w := by cases b <;> simp [pad, B]
  have he : r * B + pad = (r + b.toNat) * B - b.toNat := by cases b <;> simp [pad, Nat.add_mul]; omega
  let N := (r + b.toNat) * B
  have hr : N % d = z := congrArg Prod.fst bits
  have hp : wt (N / d) % 2 = v := congrArg Prod.snd bits
  have hh : N - b.toNat = (z - b.toNat) + (N / d) * d := by have h := Nat.div_add_mod' N d; rw [hr] at h; omega
  have hlt : z - b.toNat < d := by have := Nat.mod_lt N hd; omega
  have h1 := appendState hd hpad prev
  change state d (word w xs * B + pad) = ((r * B + pad) % d, (p + wt ((r * B + pad) / d)) % 2) at h1
  rw [he, hh, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hlt, Nat.zero_add] at h1
  have h2 := appendState hd hc h1
  have hs : ((z - b.toNat) * 2 ^ 90 + c) % d = s := congrArg Prod.fst last
  have ht : wt (((z - b.toNat) * 2 ^ 90 + c) / d) % 2 = t := congrArg Prod.snd last
  change state d ((word w xs * B + pad) * 2 ^ 90 + c) = _
  rw [h2, hs]; congr 1; omega
private abbrev Orbit := ℕ × ℕ × List Point
private def OrbitValid (o : Orbit) : Prop :=
  0 < o.1 ∧ o.2.1 < o.1 ∧ Path o.1 (0, o.2.1, 0) o.2.2 ∧ (pick o.2.1 o.2.2 o.2.2.length).2.1 = o.2.1
private def checkOrbit (o : Orbit) : Bool :=
  decide (0 < o.1) && decide (o.2.1 < o.1) && ((pick o.2.1 o.2.2 o.2.2.length).2.1 == o.2.1) &&
    checkPathQM o.1 (twoPow22 / o.1) (twoPow22 % o.1) (0, o.2.1, 0) o.2.2
private theorem checkOrbit_sound {o : Orbit} (h : checkOrbit o = true) : OrbitValid o := by
  unfold checkOrbit at h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, checkPathQM_sound h4, h3⟩
private abbrev StepRef := ℕ × ℕ × ℕ
private def checkArc (orbs : List Orbit) (d w a : ℕ) (ref : StepRef) : Option (ℕ × ℕ) :=
  if a = 0 then some (0, 0)
  else
    let (oid, i, j) := ref
    if oid < orbs.length then
      let o := orbs.getD oid (0, 0, []); let d' := o.1; let a0 := o.2.1; let pts := o.2.2
      let g := d / d'; let pi := pick a0 pts i; let pj := pick a0 pts j; let pend := pick a0 pts pts.length
      if 0 < pend.1 then
        let k := (pi.1 + w) / pend.1
        if decide (0 < g) && (g * d' == d) && (g * pi.2.1 == a) && (pi.1 + w == k * pend.1 + pj.1) then
          some (g * pj.2.1, (k * pend.2.2 + pj.2.2 + pi.2.2) % 2)
        else none
      else none
    else none
private theorem checkArc_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {d w a z v : ℕ} {ref : StepRef} (h : checkArc orbs d w a ref = some (z, v)) : run d a w = (z, v) := by
  unfold checkArc at h
  by_cases ha0 : a = 0
  · subst ha0; rw [if_pos rfl] at h; injection h with hEq; rw [← hEq]; exact zeroRun d w
  · rw [if_neg ha0] at h; rcases ref with ⟨oid, i, j⟩; dsimp only at h
    by_cases hoid : oid < orbs.length
    · rw [if_pos hoid] at h
      have hmem : orbs.getD oid (0, 0, []) ∈ orbs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoid]; exact List.getElem_mem hoid
      obtain ⟨hd', ha', hpath, hcyc⟩ := horbs _ hmem
      set o := orbs.getD oid (0, 0, []); set pend := pick o.2.1 o.2.2 o.2.2.length
      by_cases hpend : 0 < pend.1
      · rw [if_pos hpend] at h
        set pi := pick o.2.1 o.2.2 i; set pj := pick o.2.1 o.2.2 j; set g := d / o.1; set k := (pi.1 + w) / pend.1
        by_cases hcond : (decide (0 < g) && (g * o.1 == d) && (g * pi.2.1 == a) && (pi.1 + w == k * pend.1 + pj.1)) = true
        · rw [if_pos hcond] at h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨hg, hgd⟩, hga⟩, hwidth⟩; injection h with hEq
          have hz : g * pj.2.1 = z := congrArg Prod.fst hEq
          have hv : (k * pend.2.2 + pj.2.2 + pi.2.2) % 2 = v := congrArg Prod.snd hEq
          have harc := arc hpath i j k w v hd' ha' hcyc hwidth hv
          have hsc := scaleRun g hg harc; rw [hgd, hga, hz] at hsc; exact hsc
        · rw [if_neg hcond] at h; cases h
      · rw [if_neg hpend] at h; cases h
    · rw [if_neg hoid] at h; cases h
private def checkStep (orbs : List Orbit) (d w r : ℕ) (b : Bool) (c : ℕ) (ref : StepRef) : Option (ℕ × ℕ) :=
  match checkArc orbs d w (r + b.toNat) ref with
  | none => none
  | some (z, v) =>
    if decide (b.toNat ≤ z) && decide (c < 2 ^ 90) then
      let n := (z - b.toNat) * 2 ^ 90 + c; some (n % d, (v + folded 7 (n / d)) % 2)
    else none
private theorem checkStep_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {d w r c s vt : ℕ} {b : Bool} {ref : StepRef} (h : checkStep orbs d w r b c ref = some (s, vt)) :
    ∃ z v t, run d (r + b.toNat) w = (z, v) ∧ b.toNat ≤ z ∧ c < 2 ^ 90 ∧
      state d ((z - b.toNat) * 2 ^ 90 + c) = (s, t) ∧ (v + t) % 2 = vt := by
  unfold checkStep at h
  cases harc : checkArc orbs d w (r + b.toNat) ref with
  | none => rw [harc] at h; cases h
  | some zv =>
    rcases zv with ⟨z, v⟩; rw [harc] at h; dsimp only at h
    by_cases hcond : (decide (b.toNat ≤ z) && decide (c < 2 ^ 90)) = true
    · rw [if_pos hcond] at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection h with hEq
      have hs1 : ((z - b.toNat) * 2 ^ 90 + c) % d = s := congrArg Prod.fst hEq
      have hs2 : (v + folded 7 (((z - b.toNat) * 2 ^ 90 + c) / d)) % 2 = vt := congrArg Prod.snd hEq
      refine ⟨z, v, wt (((z - b.toNat) * 2 ^ 90 + c) / d) % 2, checkArc_sound horbs harc, hcond.1, hcond.2,
        Prod.ext hs1 rfl, ?_⟩
      rw [← folded_spec 7]; exact hs2
    · rw [if_neg hcond] at h; cases h
private def checkSteps (orbs : List Orbit) (d w : ℕ) : List (Bool × ℕ) → List StepRef → Option (ℕ × ℕ)
  | [], [] => some (0, 0)
  | (b, c) :: xs, ref :: ws =>
    match checkSteps orbs d w xs ws with
    | none => none
    | some (r, p) => match checkStep orbs d w r b c ref with | none => none | some (s, vt) => some (s, (p + vt) % 2)
  | _, _ => none
private theorem checkSteps_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) {d w : ℕ} (hd : 0 < d) :
    ∀ {xs : List (Bool × ℕ)} {ws : List StepRef} {s p : ℕ}, checkSteps orbs d w xs ws = some (s, p) → state d (word w xs) = (s, p)
  | [], [], s, p, h => by simp only [checkSteps, Option.some.injEq] at h; rw [← h]; simp [word, state, wt]
  | (b, c) :: xs, ref :: ws, s, p, h => by
    unfold checkSteps at h
    cases hrec : checkSteps orbs d w xs ws with
    | none => rw [hrec] at h; cases h
    | some rp =>
      rcases rp with ⟨r, p0⟩; rw [hrec] at h; dsimp only at h
      cases hst : checkStep orbs d w r b c ref with
      | none => rw [hst] at h; cases h
      | some svt =>
        rcases svt with ⟨s1, vt⟩; rw [hst] at h; dsimp only at h; injection h with hEq
        have hs : s1 = s := congrArg Prod.fst hEq; have hp : (p0 + vt) % 2 = p := congrArg Prod.snd hEq; subst hs
        have hprev := checkSteps_sound horbs hd hrec
        obtain ⟨z, v, t, hbits, hbz, hc, hlast, hvt⟩ := checkStep_sound horbs hst
        have hrw := readWord hd hc hprev hbits hbz hlast; rw [hrw, ← hp, ← hvt]; congr 1; omega
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
private lemma valid_cons {o : Orbit} {os : List Orbit} (ho : OrbitValid o) (hos : ∀ x ∈ os, OrbitValid x) :
    ∀ x ∈ o :: os, OrbitValid x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact ho; exact hos x hx'
private def checkOrbits : List Orbit → Bool
  | [] => true
  | o :: os => checkOrbit o && checkOrbits os
private theorem checkOrbits_sound : ∀ {os : List Orbit}, checkOrbits os = true → ∀ o ∈ os, OrbitValid o
  | [], _, _, h => by cases h
  | o :: os, h, x, hx => by
    simp only [checkOrbits, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact checkOrbit_sound h.1
    · exact checkOrbits_sound h.2 x hx'
private lemma forall_append {α : Type} {xs ys : List α} {P : α → Prop} (hx : ∀ j ∈ xs, P j) (hy : ∀ j ∈ ys, P j) :
    ∀ j ∈ xs ++ ys, P j := by
  intro j h; rcases List.mem_append.mp h with h | h; exact hx j h; exact hy j h

private def columnSpec : List (Bool × ℕ) :=
  [(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma fallingCol (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    columnSpec.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 = (x * B).descFactorial 22 := by
  let low (n c : ℕ) := (n * x + 0) * B + c; let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123993) 25024) 1237940039285380274897434459) 79721795) 1237940039285380272106956538) 75289668849) 1237940039285378675180735494) 27188611869880) 1237940039285007173899321693) 4154823851430524) 1237940039247779739812264479) 276019109275035345) 1237940037650399577652540768) 7744654310169576799) 1237940010345796877563676464) 83637381699544802975) 1237939857620400754202048128) 284093315901811468799) 1237939740653477411682740224) 186244810780170239999) 1237939988194438103189684224) 0) := rfl
    _ = _ := by
      dsimp only [low, high]; cases x with | zero => omega | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide); have f2 := lift 1 _ f1 (by decide); have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide); have f5 := lift 4 _ f4 (by decide); have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide); have f8 := lift 7 _ f7 (by decide); have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide); have f11 := lift 10 _ f10 (by decide); have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide); have f14 := lift 13 _ f13 (by decide); have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide); have f17 := lift 16 _ f16 (by decide); have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide); have f20 := lift 19 _ f19 (by decide); have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        rw [f22]; simp only [Nat.succ_sub_one]; ring

private theorem expandCol (w : ℕ) : word w columnSpec = (2 ^ (w + 90)).descFactorial 22 := by
  rw [pow_add]; exact fallingCol (2 ^ w) (2 ^ 90) (by positivity) (by decide)

private def checkRow (orbs : List Orbit) (w : ℕ) (ws : List StepRef) : Bool :=
  match checkSteps orbs 2143861251406875 w columnSpec ws with | some (_, 0) => true | _ => false

private theorem checkRow_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {w : ℕ} {ws : List StepRef} (h : checkRow orbs w ws = true) :
    (Nat.digits 2 ((2 ^ (w + 90)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  unfold checkRow at h
  cases hcs : checkSteps orbs 2143861251406875 w columnSpec ws with
  | none => rw [hcs] at h; cases h
  | some sp => rcases sp with ⟨s, p⟩; rw [hcs] at h; cases p with
    | zero => have hst := checkSteps_sound horbs (by decide : 0 < 2143861251406875) hcs;
              have hpar : wt (word w columnSpec / 2143861251406875) % 2 = 0 := congrArg Prod.snd hst;
              rw [expandCol] at hpar; exact hpar
    | succ _ => cases h

private def checkRows (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow orbs (3240 * r + 2705 - 90) ws && checkRows orbs rs wss
  | _, _ => false

private theorem checkRows_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow_sound horbs h.1
      rwa [show 3240 * r + 2705 - 90 + 90 = 3240 * r + 2705 by omega] at h1
    · exact checkRows_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

set_option maxRecDepth 4096 in
private def orb0 : Orbit := (11, 8, [
  (5,3,0), (10,8,1)
])

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (3556553, 318860, [
  (360,642183,0), (720,965506,0), (1080,1288829,0), (1440,1612152,1), (1800,1935475,0), (2160,2258798,0),
  (2255,35670,0), (2520,2582121,0), (2880,2905444,1), (3240,3228767,0), (3600,3552090,0), (3960,318860,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 649761176, [
  (3695,3307674493,0), (7560,1566381881,1), (11255,2391053788,0), (15120,2483002586,1), (18815,1474433083,1), (22680,3399623291,0),
  (26375,557812378,1), (30240,4316243996,0), (33935,9724019428,0), (37800,5232864701,1), (41495,8807398723,0), (45360,6149485406,1),
  (49055,7890778018,0), (52920,7066106111,1), (56615,6974157313,1), (60480,7982726816,0), (64175,6057536608,0), (68040,8899347521,0),
  (71735,5140915903,0), (75600,9815968226,1), (79295,4224295198,1), (83160,649761176,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 1404320534, [
  (18815,364677087037,0), (22680,922608129059,0), (45360,785115023309,1), (68040,647621917559,0), (90720,510128811809,0), (113400,372635706059,0),
  (136080,235142600309,0), (158760,97649494559,1), (177575,268431913012,0), (204120,881360197334,1), (249480,606373985834,1), (272160,468880880084,1),
  (294840,331387774334,1), (317520,193894668584,0), (336335,172186738987,1), (340200,56401562834,1), (385560,840112265609,0), (408240,702619159859,1),
  (430920,565126054109,0), (453600,427632948359,1), (476280,290139842609,1), (495095,75941564962,1), (498960,152646736859,1), (544320,936357439634,1),
  (567000,798864333884,1), (589680,661371228134,0), (612360,523878122384,1), (635040,386385016634,0), (653855,1038393305212,0), (657720,248891910884,0),
  (680400,111398805134,0), (725760,895109507909,0), (748440,757616402159,1), (793800,482630190659,1), (812615,942148131187,1), (816480,345137084909,1),
  (839160,207643979159,0), (884520,991354681934,0), (907200,853861576184,0), (929880,716368470434,1), (952560,578875364684,0), (971375,845902957162,1),
  (975240,441382258934,1), (997920,303889153184,1), (1020600,166396047434,1), (1043280,28902941684,0), (1065960,950106750209,1), (1088640,812613644459,0),
  (1111320,675120538709,1), (1130135,749657783137,1), (1134000,537627432959,0), (1156680,400134327209,0), (1179360,262641221459,1), (1202040,125148115709,1),
  (1224720,1046351924234,1), (1247400,908858818484,1), (1270080,771365712734,1), (1288895,653412609112,0), (1292760,633872606984,0), (1338120,358886395484,0),
  (1360800,221393289734,1), (1383480,83900183984,0), (1406160,1005103992509,1), (1447655,557167435087,1), (1451520,730117781009,0), (1474200,592624675259,0),
  (1496880,455131569509,0), (1519560,317638463759,0), (1542240,180145358009,1), (1587600,963856060784,0), (1606415,460922261062,1), (1610280,826362955034,1),
  (1632960,688869849284,0), (1701000,276390532034,0), (1723680,138897426284,0), (1746360,1404320534,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 9504384158, [
  (517775,612255519244,1), (1368275,831560133619,0), (2218775,1050864747994,0), (3919775,411615127369,1), (4252500,144819997283,0), (5620775,850224356119,1),
  (10723775,10334343619,1), (11907000,172816331033,1), (17010000,550766836658,0), (17860500,793401729158,1), (18711000,1036036621658,1), (23814000,336128277908,0),
  (24664500,578763170408,0), (31468500,364124611658,0), (36238775,122319678619,0), (39640775,999538136119,0), (41341775,360288515494,0), (41674500,42166773533,0),
  (43893275,1018202358619,0), (47295275,817561966744,0), (48145775,1036866581119,0), (48478500,905387064158,1), (49329000,70163107283,1), (49846775,397616960494,0),
  (53248775,196976568619,0), (60385500,1068699011033,1), (67189500,854060452283,1), (69741000,504106280408,0), (73660775,70993066744,0), (73993500,639421893533,0),
  (77062775,948211524244,1), (77913275,89657289244,0), (81648000,667418227283,0), (82165775,108321511744,1), (83866775,546930740494,1), (86418275,126985734244,1),
  (87601500,210144776033,1), (90670775,145649956744,1), (91521275,364954571119,0), (98658000,130821830408,1), (99508500,373456722908,1), (106312500,158818164158,1),
  (112783775,458275683619,0), (117369000,79495218533,0), (117886775,696244520494,0), (119070000,564765003533,1), (119920500,807399896033,0), (121288775,495604128619,0),
  (122139275,714908742994,0), (124173000,942715509158,1), (124690775,294963736744,1), (125023500,107491552283,0), (125541275,514268351119,0), (125874000,350126444783,1),
  (126391775,733572965494,0), (128943275,313627959244,0), (131494775,971541802369,0), (136930500,270803499158,0), (137781000,513438391658,0), (138631500,756073284158,1),
  (142884000,891388897283,1), (143734500,56164940408,1), (153607775,206308679869,1), (155308775,644917908619,1), (157009775,5668287994,1), (162963275,462941739244,0),
  (163296000,247473221033,1), (164664275,901550967994,1), (168916775,920215190494,1), (170100000,32834662283,1), (171468275,500270184244,1), (174352500,168150275408,0),
  (176904000,896054952908,1), (187960500,816732007283,0), (194764500,602093448533,1), (195615000,844728341033,0), (196132775,392950904869,1), (196465500,9504384158,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 18278713459, [
  (5953500,475552164709,1), (6131075,712364817587,1), (15309000,424225552834,1), (22963500,88269547834,1), (23814000,769513669084,1), (23991575,418403313212,1),
  (29945075,1038988711337,1), (32319000,36942935959,0), (36571500,209586994084,1), (36749075,824350152587,0), (40824000,382231052209,1), (44403575,852346486337,1),
  (49329000,727519168459,0), (53581500,900163226584,1), (55460075,773023540712,0), (59535000,279577828459,1), (62264075,558384981962,0), (63114575,801019874462,1),
  (63787500,452221886584,0), (68217575,101111530712,1), (69918575,586381315712,1), (76545000,970154060959,0), (80975075,507058370087,1), (85050000,237583327834,0),
  (94583075,77781252587,1), (101387075,941001543212,1), (104611500,816174225334,1), (112443575,861678597587,0), (113294075,26454640712,0), (119247575,647040038837,1),
  (121621500,428891608459,0), (126051575,432401480087,1), (138631500,41608991584,0), (139659575,3124362587,0), (141183000,1007482505959,1), (142884000,214253049709,0),
  (143912075,138439975712,1), (144762575,381074868212,0), (152417075,409071201962,1), (158193000,620199889084,0), (159221075,194432643212,0), (165174575,815018041337,1),
  (166698000,965488005334,0), (170277575,115109697587,1), (170950500,60273214084,0), (176904000,517546665334,0), (179455500,405561330334,1), (189661500,1035478839709,1),
  (190689575,549052870712,0), (192213000,923493504709,0), (194942075,684368483837,0), (196465500,18278713459,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 21182036959, [
  (5953500,478455488209,1), (7321775,282672939587,1), (10206000,651099546334,0), (12757500,539114211334,1), (13275275,903258337712,0), (24331775,823935392087,1),
  (25182275,1066570284587,1), (31468500,436460987584,0), (31986275,851931725837,0), (32319000,39846259459,1), (36571500,212490317584,0), (42525000,669763768834,1),
  (43042775,772608780212,1), (44743775,180019715837,1), (45076500,557778433834,1), (45594275,422654608337,1), (48478500,49178370709,1), (49329000,730422491959,0),
  (49846775,557970221462,0), (50697275,800605113962,1), (51547775,1043240006462,1), (59535000,282481151959,0), (62604275,963917060837,0), (63454775,128693103962,1),
  (64305275,371327996462,1), (68040000,627769268209,1), (68557775,506643609587,1), (69408275,749278502087,0), (80797500,67842593209,0), (83349000,1033716107584,1),
  (85050000,240486651334,0), (87601500,128501316334,1), (88969775,940586782712,1), (89302500,413130709459,1), (93555000,585774767584,1), (95773775,725948223962,1),
  (100026275,861263837087,0), (102577775,511309665212,0), (102910500,534448155709,1), (107163000,707092213834,1), (111415500,879736271959,1), (113116500,86506815709,0),
  (113634275,431986719587,0), (117369000,259150873834,1), (119920500,147165538834,1), (120438275,217348160837,1), (121288775,459983053337,0), (122139275,702617945837,1),
  (123322500,716424325084,1), (125874000,604438990084,0), (126391775,837933558962,1), (130126500,777083048209,0), (134046275,865929892712,0), (134379000,949727106334,1),
  (138631500,44512315084,1), (139149275,166021548962,0), (139999775,408656441462,0), (140850275,651291333962,1), (145953275,1029241839587,1), (146803775,194017882712,1),
  (148837500,674429824459,1), (149688000,277815096334,0), (153607775,1057238173337,1), (155641500,735088547584,1), (163813775,735280335212,1), (170617775,520641776462,0),
  (170950500,63176537584,0), (171468275,763276668962,0), (175203000,235820595709,0), (176904000,520449988834,1), (182524775,683953723337,1), (183708000,581108711959,0),
  (185409000,865738105084,0), (187960500,753752770084,0), (189328775,469315164587,0), (191880275,119360992712,0), (196132775,254676605837,0), (196465500,21182036959,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1077858849375, 23399571574, [
  (177575,864219628157,0), (850500,60728016574,1), (1701000,98056461574,0), (2551500,135384906574,1), (3402000,172713351574,1), (4252500,210041796574,1),
  (4770275,1062993597782,1), (5103000,247370241574,0), (5953500,284698686574,0), (6301175,410679021407,1), (6804000,322027131574,1), (7321775,335088920282,0),
  (7654500,359355576574,1), (7832075,836223294407,0), (8505000,396684021574,0), (8852675,760633193282,1), (10383575,108318616907,0), (11056500,508669356574,1),
  (11907000,545997801574,0), (12424775,1034997264032,0), (12757500,583326246574,0), (13608000,620654691574,1), (13955675,382682687657,0), (14458500,657983136574,0),
  (14976275,307092586532,0), (15486575,808226960657,1), (18038075,80322283157,0), (19561500,881953806574,0), (22113000,993939141574,0), (22630775,279096252782,0),
  (22963500,1031267586574,1), (23141075,780230626907,0), (23814000,1068596031574,1), (27733775,979004596532,1), (28244075,402280121282,1), (28917000,214707852199,1),
  (30795575,752234293157,0), (32836775,601054090907,0), (33169500,401350077199,1), (33347075,24329615657,0), (34020000,438678522199,1), (34367675,1026598363907,1),
  (34870500,476006967199,1), (35388275,951008262782,0), (35898575,374283787532,1), (36571500,550663857199,0), (40824000,737306082199,0), (41001575,1074192131282,1),
  (42022175,998602030157,0), (43042775,923011929032,0), (43375500,849291417199,0), (48656075,1046195797532,0), (49329000,32731682824,0), (50697275,895015595282,1),
  (51207575,318291120032,0), (51880500,144717017824,1), (53248775,167110917782,1), (53581500,219373907824,1), (53759075,668245291907,0), (54432000,256702352824,0),
  (55282500,294030797824,0), (56133000,331359242824,0), (56983500,368687687824,1), (57331175,942609362657,1), (58684500,443344577824,0), (58862075,290294786282,0),
  (59882675,214704685157,1), (60903275,139114584032,1), (61236000,555329912824,1), (62086500,592658357824,0), (62434175,564658857032,1), (62937000,629986802824,1),
  (63787500,667315247824,0), (64638000,704643692824,1), (64985675,914613028907,0), (65488500,741972137824,1), (66006275,839022927782,1), (67189500,816629027824,1),
  (69068075,612252624407,1), (70088675,536662523282,0), (71109275,461072422157,0), (71619575,962206796282,1), (72292500,1040599697824,0), (73993500,37397738449,0),
  (76545000,149383073449,0), (76722575,584256290657,1), (78763775,433076088407,1), (79274075,934210462532,0), (79947000,298696853449,0), (80294675,858620361407,0),
  (82498500,410682188449,0), (83866775,55125582782,0), (84199500,485339078449,1), (84377075,556259956907,0), (85900500,559995968449,0), (86418275,405079754657,0),
  (86751000,597324413449,0), (86928575,906214128782,0), (90153000,746638193449,1), (91521275,27129249032,0), (92704500,858623528449,1), (93052175,452673522032,1),
  (93555000,895951973449,1), (94405500,933280418449,1), (94583075,878217795032,1), (96624275,727037592782,0), (96957000,1045265753449,1), (97134575,150313117532,0),
  (100359000,116720684074,1), (101727275,349087087157,0), (102060000,191377574074,1), (102237575,850221461282,1), (104611500,303362909074,0), (104789075,122316783782,1),
  (105462000,340691354074,0), (106312500,378019799074,1), (107340575,472270955657,1), (108013500,452676689074,0), (108864000,490005134074,0), (109381775,321090753407,1),
  (110565000,564662024074,1), (111415500,601990469074,1), (112443575,94320450032,1), (113967000,713975804074,0), (114484775,1020999097157,1), (114995075,444274621907,1),
  (115668000,788632694074,1), (117546575,794228793782,0), (118219500,900618029074,1), (118567175,718638692657,0), (119920500,975274919074,1), (120098075,66324116282,1),
  (120771000,1012603364074,1), (122139275,993002763407,0), (125874000,158715184699,1), (126221675,690642358907,0), (126724500,196043629699,1), (127242275,615052257782,0),
  (128425500,270700519699,0), (130304075,388281954407,1), (132678000,457342744699,0), (132855575,738236126282,1), (133528500,494671189699,1), (133876175,662646025157,0),
  (134379000,531999634699,1), (136080000,606656524699,1), (136427675,1012600197032,1), (137448275,937010095907,0), (137958575,360285620657,1), (138631500,718641859699,0),
  (138979175,284695519532,0), (139482000,755970304699,1), (143061575,1060193964407,1), (144082175,984603863282,0), (144585000,979940974699,1), (145102775,909013762157,0),
  (145435500,1017269419699,0), (145613075,332289286907,0), (146286000,1054597864699,0), (146633675,256699185782,0), (147987000,51395905324,1), (148164575,682243458782,0),
  (148837500,88724350324,1), (150205775,531063256532,0), (150538500,163381240324,1), (150716075,1032197630657,1), (151736675,956607529532,0), (153267575,304292953157,0),
  (153940500,312695020324,0), (154288175,228702852032,0), (155308775,153112750907,0), (155641500,387351910324,1), (155819075,654247125032,1), (156492000,424680355324,0),
  (156839675,578657023907,1), (157342500,462008800324,1), (157860275,503066922782,1), (158193000,499337245324,0), (158370575,1004201296907,1), (160922075,276296619407,0),
  (161595000,648651025324,0), (164146500,760636360324,0), (166025075,976204963157,1), (167548500,909950140324,0), (168576575,248300285657,1), (169597175,172710184532,1),
  (170617775,97120083407,1), (171128075,598254457532,1), (172148675,522664356407,0), (173502000,93390405949,0), (174352500,130718850949,1), (174700175,872618528282,0),
  (176904000,242704185949,0), (178272275,69123749657,1), (178605000,317361075949,1), (178782575,570258123782,0), (179455500,354689520949,1), (180306000,392017965949,1),
  (181156500,429346410949,0), (181334075,920212295657,0), (182007000,466674855949,1), (183708000,541331745949,0), (185409000,615988635949,0), (185926775,41127415907,1),
  (186259500,653317080949,0), (186437075,542261790032,0), (187110000,690645525949,1), (187960500,727973970949,1), (188478275,391081587782,0), (188811000,765302415949,0),
  (188988575,892215961907,1), (190009175,816625860782,1), (191029775,741035759657,1), (191362500,877287750949,1), (191540075,164311284407,1), (192213000,914616195949,1),
  (193581275,13131082157,0), (196132775,363085254032,1), (196465500,23399571574,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 31383000533, [
  (4430075,596598310369,0), (6804000,894603291158,1), (7832075,395957918494,1), (15486575,213981749119,1), (17187575,652590977869,0), (17860500,815280345533,0),
  (18038075,871895592244,0), (18711000,1057915238033,0), (24664500,600641786783,0), (31468500,386003228033,1), (45076500,1034584959908,0), (46104575,563935920994,0),
  (48656075,143990914744,0), (49329000,92041723658,0), (50179500,334676616158,0), (52908575,162655137244,1), (53759075,381959751619,0), (55460075,820568980369,1),
  (57834000,362672949908,1), (58011575,400623974119,0), (64638000,148034391158,0), (70591500,768619789283,1), (75694500,68711445533,1), (84377075,731913923494,0),
  (89480075,969882760369,0), (96106500,502654618658,0), (96284075,568601976619,1), (97134575,787906590994,1), (97985075,1007211205369,0), (100359000,637970231783,1),
  (108013500,665966565533,1), (125201075,479946919744,1), (125874000,372005061158,1), (126902075,918556148494,1), (131827500,992590459283,0), (132005075,78666135994,0),
  (137958575,535939587244,1), (138631500,777951900533,1), (146286000,805948234283,0), (157342500,726625288658,1), (164146500,511986729908,0), (164997000,754621622408,0),
  (165174575,8675301619,1), (167726075,666589144744,1), (169427075,27339524119,0), (170100000,54713278658,0), (171801000,539983063658,1), (173679575,46003746619,1),
  (176231075,703917589744,0), (177932075,64667969119,1), (182857500,460660118033,0), (196465500,31383000533,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (1077858849375, 37461386584, [
  (3239375,716823492962,0), (3579575,598305680087,0), (4252500,210105444709,0), (4940375,124234428587,0), (7994700,836290109584,1), (16337075,1004252519462,0),
  (17010000,728037619084,1), (17187575,169028562587,1), (18200700,388348769584,1), (22453200,560992827709,0), (23651375,72907816712,1), (25004700,449007492709,1),
  (26705700,733636885834,0), (27903875,208223429837,0), (28066500,961340400334,1), (31468500,452740337209,0), (33509700,794295608959,1), (34020000,340755002209,1),
  (37599575,602971735712,1), (37762200,966939667084,0), (38450075,845606628212,0), (40824000,401413725334,1), (41511875,856805161712,0), (42702575,980922241337,0),
  (43553075,145698284462,0), (43715700,346354268959,0), (49166375,884801495462,1), (49506575,766283682587,1), (53581500,919345899709,0), (55119875,427528044212,1),
  (55460075,309010231337,1), (56310575,551645123837,1), (56473200,864286443334,0), (57161075,794280016337,1), (60563075,686960736962,1), (61413575,929595629462,0),
  (61923875,212889485462,0), (63787500,471404559709,0), (66339000,359419224709,1), (67026875,590839991087,1), (67367075,472322178212,1), (67877375,833474883587,1),
  (68040000,644048617834,0), (68217575,714957070712,0), (69230700,304359768334,1), (70591500,532063282834,1), (73830875,376201432337,1), (74681375,618836324837,1),
  (75021575,500318511962,0), (78586200,253033156459,1), (79096500,877351399084,1), (80975075,43045060712,1), (82838700,425677214584,1), (85050000,256766000959,0),
  (85900500,938010122209,0), (86928575,663630458837,1), (87091200,598321272709,0), (87601500,144780665959,1), (87779075,906265351337,0), (92541875,324874820462,0),
  (97297200,150379932709,1), (97644875,702825326087,0), (100359000,662712840334,1), (101549700,323023990834,1), (102910500,550727505334,0), (106312500,42127442209,1),
  (106490075,854938739462,0), (107163000,723371563459,0), (107503200,780297442084,0), (110402375,30913316087,1), (111415500,896015621584,1), (112103375,516183101087,0),
  (112953875,758817993587,0), (114817500,387415558459,0), (117206375,894133606712,0), (119920500,163444888459,1), (121621500,448074281584,1), (124350575,560977235087,0),
  (129616200,169044155209,0), (129963875,222221596712,0), (130814375,464856489212,1), (131317200,453673548334,0), (132855575,831608461337,1), (138631500,60791664709,0),
  (139659575,616969902587,1), (141183000,1026665179084,1), (142721375,628168436087,0), (142884000,233435722834,0), (145613075,159696451337,1), (148674875,170894984837,1),
  (149525375,413529877337,0), (149865575,295012064462,0), (150716075,537646956962,0), (150878700,1032264445834,0), (151226375,898799662337,1), (153940500,466738504084,1),
  (158370575,565643290712,0), (159894000,924011955334,0), (161084700,584323105834,1), (162623075,700958903837,1), (163473575,943593796337,0), (163636200,472337770834,1),
  (164324075,108369839462,0), (165337200,756967163959,1), (167385875,119568372962,1), (169086875,604838157962,1), (170950500,79455887209,0), (172141200,817625887084,1),
  (173502000,1045329401584,0), (175203000,252099945334,1), (176231075,271681786337,1), (176393700,990269945209,1), (176904000,536729338459,1), (177081575,514316678837,0),
  (177754500,140114610334,0), (178945200,878284610209,1), (180143375,525515212337,1), (181334075,649632291962,0), (182184575,892267184462,0), (183708000,597388061584,0),
  (186599700,542328605209,0), (187450200,145713877084,0), (188138075,434993733212,0), (189661500,1054661512834,0), (192213000,942676177834,1), (194942075,220355174462,1),
  (195792575,462990066962,0), (196465500,37461386584,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (1077858849375, 61971587408, [
  (7475,219477325744,1), (177575,478910018494,0), (2558975,877391168869,0), (3061800,288741890783,0), (4430075,497574240994,0), (4762800,774011675783,0),
  (5110475,457446162619,1), (6131075,936183469744,0), (8512475,256805770744,1), (9362975,476110385119,0), (10383575,954847692244,1), (11907000,225283534283,0),
  (12757500,467918426783,0), (12935075,534902685994,1), (13785575,754207300369,0), (15486575,114957679744,1), (15819300,694688730158,1), (17010000,603234039908,0),
  (17860500,845868932408,1), (23814000,388595481158,0), (30618000,173956922408,0), (30625475,569431497619,1), (31468500,416591814908,1), (35380800,885997010783,1),
  (35721000,551907428033,0), (35728475,807400334494,0), (36578975,1026704948869,0), (37081800,293407946408,0), (37429475,168150713869,1), (40151075,7638400369,0),
  (40831475,1045369171369,1), (41852075,446247629119,0), (43553075,884856857869,1), (45083975,1064033393869,1), (48478500,957854267408,0), (48485975,863393001994,1),
  (48656075,44966845369,1), (49329000,122630310533,1), (49506575,264271459744,0), (50357075,483576074119,0), (51207575,702880688494,0), (52058075,922185302869,1),
  (55460075,721544910994,0), (55792800,242081334533,0), (58011575,301599904744,0), (60045300,377396947658,0), (69741000,556573483658,0), (70591500,799208376158,0),
  (71449475,317464493869,1), (73150475,756073722619,0), (73653300,1025978679533,1), (74000975,975378336994,1), (74844000,934523989283,0), (75694500,99300032408,1),
  (77573075,1034170637869,1), (78253475,994042559494,0), (81307800,1053975013283,0), (81648000,719885430533,1), (83356475,154152546994,1), (84377075,632889854119,1),
  (85227575,852194468494,1), (86078075,1071499082869,1), (87261300,596701562033,1), (87601500,262611979283,1), (87608975,172816769494,0), (87779075,432249462244,0),
  (88452000,505246871783,0), (89302500,747881764283,1), (89480075,870858690994,1), (92704500,640562484908,0), (93555000,883197377408,0), (94065300,382063003283,0),
  (95433575,250273292869,1), (99168300,760013508908,1), (99508500,425923926158,1), (100018800,1002648401408,0), (100359000,668558818658,0), (105972300,545374950158,0),
  (106822800,788009842658,0), (107163000,453920259908,1), (112273475,65497490119,0), (113116500,1074505658033,1), (115675475,942715947619,0), (119070000,617232206783,1),
  (119920500,859867099283,1), (120948575,362258627869,0), (121799075,581563242244,0), (124683300,494048338283,1), (125030975,121490157619,1), (126902075,819532079119,0),
  (129453575,399587072869,1), (129786300,871998843908,1), (132855575,198946680994,0), (138631500,808540487408,0), (142543800,200086833908,0), (144244800,685356618908,0),
  (145095300,927991511408,0), (149347800,1063307124533,1), (155648975,471444329494,0), (156492000,514578983033,1), (159050975,270803937619,0), (159221075,530236630369,0),
  (160751975,709413166369,0), (162105300,391395114533,0), (162452975,70163545744,1), (162955800,634030007033,1), (164997000,785210209283,0), (165174575,987510081619,1),
  (165854975,947382003244,1), (166875575,348260460994,1), (168576575,786869689744,0), (171128075,366924683494,0), (171801000,570571650533,1), (173679575,1024838526619,0),
  (174862800,797341953908,0), (175380575,385588905994,0), (176231075,604893520369,1), (177754500,113298199283,1), (180816300,340068502658,1), (181666800,582703395158,0),
  (182007000,248613812408,0), (182857500,491248704908,1), (183367800,1067973180158,1), (190512000,519245038658,1), (191369975,1059367338244,1), (194764500,654560651783,0),
  (195615000,897195544283,1), (196465500,61971587408,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (3233576548125, 22281758836, [
  (35721000,708191935711,0), (41852075,2124756189098,0), (49506575,822926669723,0), (53581500,2667935298211,1), (59712575,165012826598,0), (62264075,808928502848,1),
  (103088075,1410849678473,1), (105639575,2054765354723,1), (107163000,2080012289461,1), (113294075,752935835348,0), (142884000,2765922466336,1), (160744500,1492089280711,0),
  (166875575,1340858844098,1), (169427075,1984774520348,1), (178605000,218256095086,1), (179633075,1326860677223,0), (182184575,1970776353473,0), (233214575,1914783685973,1),
  (235766075,2558699362223,1), (250047000,1590076448836,1), (267907500,316243263211,1), (279141575,570959665973,0), (289347575,3146622370973,1), (297002075,1844792851598,1),
  (303628500,1002153440086,0), (321489000,2961896802586,0), (355686575,486970664723,1), (357210000,414230431336,1), (375070500,2373973793836,0), (392931000,1100140608211,1),
  (410791500,3059883970711,0), (416922575,3006640702223,0), (457746575,374985329723,0), (464373000,2471960961961,0), (470504075,360987162848,0), (482233500,1198127776336,0),
  (511328075,962908338473,1), (516431075,2250739690973,0), (517954500,1884037953211,0), (531740075,2880657200348,1), (535815000,610204767586,1), (577667075,1536833180348,1),
  (585321575,235003660973,1), (587873075,878919337223,1), (589396500,22281758836,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (3233576548125, 29003047264, [
  (5103000,84995714764,0), (7321775,923772310952,1), (17860500,224977383514,1), (22963500,280970051014,0), (25182275,727797974702,1), (30618000,364959052264,0),
  (43042775,531823638452,1), (60903275,335849302202,0), (73993500,840896726014,0), (78763775,139874965952,1), (79096500,896889393514,1), (96624275,3177477177827,0),
  (104611500,1176852731014,1), (112266000,1260841732264,0), (117369000,1316834399764,0), (130126500,1456816068514,1), (132345275,2785528505327,0), (142884000,1596797737264,0),
  (150205775,2589554169077,1), (168066275,2393579832827,0), (178605000,1988746409764,1), (185926775,2197605496577,1), (186259500,2072735411014,0), (203787275,2001631160327,1),
  (211774500,2352698748514,1), (221647775,1805656824077,0), (221980500,2464684083514,0), (224532000,2492680417264,1), (234738000,2604665752264,1), (239508275,1609682487827,0),
  (255150000,2828636422264,1), (257368775,1413708151577,1), (267907500,2968618091014,0), (275229275,1217733815327,1), (278113500,3080603426014,0), (290871000,3220585094764,0),
  (311283000,210979216639,1), (321489000,322964551639,1), (328810775,629810806577,0), (329143500,406953552889,0), (339349500,518938887889,0), (341901000,546935221639,0),
  (346671275,433836470327,0), (364531775,237862134077,1), (364864500,798902225389,1), (372519000,882891226639,0), (382392275,41887797827,1), (385276500,1022872895389,0),
  (398034000,1162854564139,1), (400252775,3079490009702,0), (418113275,2883515673452,1), (433755000,1554803236639,0), (438858000,1610795904139,0), (446512500,1694784905389,0),
  (453834275,2491567000952,0), (459270000,1834766574139,0), (471694775,2295592664702,0), (489555275,2099618328452,0), (489888000,2170722579139,0), (502645500,2310704247889,0),
  (507415775,1903643992202,0), (507748500,2366696915389,1), (525276275,1707669655952,0), (543136775,1511695319702,1), (560997275,1315720983452,1), (576639000,3122597926639,1),
  (578857775,1119746647202,0), (589396500,29003047264,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3233576548125, 31180539889, [
  (1368275,843205083827,0), (12084575,1372335791702,0), (19228775,647230747577,0), (22963500,283147543639,0), (29087100,1643769363889,0), (29945075,1176361455452,1),
  (30618000,367136544889,1), (37089275,451256411327,0), (41844600,1783751032639,1), (43375500,507118213639,1), (46947600,1839743700139,0), (47805575,980387119202,1),
  (56133000,647099882389,0), (65666075,784412782952,1), (72810275,59307738827,0), (73993500,843074218639,0), (79096500,899066886139,0), (80117100,2203696038889,0),
  (81648000,927063219889,0), (83526575,588438446702,0), (85220100,2259688706389,1), (90323100,2315681373889,0), (90670775,3096909950702,0), (91854000,1039048554889,1),
  (101387075,392464110452,0), (119247575,196489774202,0), (126391775,2704961278202,1), (130126500,1458993561139,0), (135229500,1514986228639,1), (137108075,515437952,1),
  (144252275,2508986941952,0), (146456100,2931600716389,0), (147987000,1654967897389,1), (154968575,3038117649827,0), (172829075,2842143313577,0), (186259500,2074912903639,1),
  (190689575,2646168977327,0), (191362500,2130905571139,0), (197486100,257950843264,0), (197833775,1921063933202,0), (199017000,2214894572389,0), (204120000,2270887239889,1),
  (207692100,369936178264,0), (215694275,1725089596952,1), (216877500,2410868908639,1), (226410575,2254220304827,1), (244271075,2058245968577,0), (251415275,1333140924452,1),
  (253619100,873870185764,0), (255150000,2830813914889,0), (262131575,1862271632327,0), (266376600,1013851854514,1), (267907500,2970795583639,1), (269275775,1137166588202,0),
  (276582600,1125837189514,1), (279992075,1666297296077,1), (298525500,73175040514,0), (304996775,745217915702,0), (307200600,1461793194514,1), (308731500,185160375514,0),
  (309752100,1489789528264,1), (311283000,213156709264,1), (315713075,1274348623577,1), (329143500,409131045514,0), (332715600,1741756532014,0), (333573575,1078374287327,0),
  (341901000,549112714264,1), (347004000,605105381764,0), (351434075,882399951077,0), (353127600,1965727202014,1), (359761500,745087050514,1), (364864500,801079718014,1),
  (369294575,686425614827,1), (377622000,941061386764,1), (394299275,2998922782577,1), (403137000,1221024724264,0), (406709100,2553650210764,0), (412159775,2802948446327,0),
  (414363600,2637639212014,1), (422876075,98502606077,0), (427121100,2777620880764,1), (428652000,1500988061764,1), (440736575,3136104817952,1), (458597075,2940130481702,1),
  (459270000,1836944066764,1), (465741275,2215025437577,0), (469476000,1948929401764,0), (475599600,75974673889,0), (476457575,2744156145452,0), (489888000,2172900071764,0),
  (494318075,2548181809202,1), (512178575,2352207472952,1), (513872100,495919680139,1), (518975100,551912347639,1), (519322775,1627102428827,1), (525609000,2564848744264,0),
  (530039075,2156233136702,1), (538366500,2704830413014,1), (544490100,831875685139,1), (547899575,1960258800452,0), (557247600,971857353889,1), (562350600,1027850021389,1),
  (563881500,2984793750514,1), (565760075,1764284464202,1), (572904275,1039179420077,0), (575108100,1167831690139,1), (576639000,3124775419264,0), (582762600,1251820691389,1),
  (583620575,1568310127952,0), (589396500,31180539889,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (3233576548125, 44056685086, [
  (1878575,278553513473,1), (3572100,3022866596086,0), (17860500,2003800047586,0), (21432600,1749033410461,0), (29434775,765689720723,1), (35721000,729966861961,1),
  (39293100,475200224836,1), (40151075,236559012848,0), (42192275,751691553848,0), (42702575,880474689098,0), (47295275,2039522906348,1), (52908575,222560845973,1),
  (53581500,2689710224461,0), (57153600,2434943587336,1), (71442000,1415877038836,0), (85567775,1997528405723,0), (89302500,142043853211,1), (92874600,3120853764211,0),
  (93732575,824482021598,0), (96284075,1468397697848,1), (98835575,2112313374098,0), (105979775,681700719473,1), (106490075,810483854723,0), (107163000,2101787215711,0),
  (109041575,1454399530973,1), (110735100,1847020578586,1), (111593075,2098315207223,0), (116696075,152570011598,1), (125023500,827954030086,0), (142884000,2787697392586,1),
  (149865575,2056320706598,1), (160071575,1398406863473,0), (162112775,1913539404473,1), (162623075,2042322539723,0), (164316600,1259097569836,0), (165174575,2686238215973,1),
  (167726075,96577344098,0), (178605000,240031021336,0), (196465500,2199774383836,0), (208039775,569715384473,1), (213142775,1857546736973,0), (214326000,925941198211,1),
  (215694275,2501462413223,1), (216204575,2630245548473,1), (217898100,671174561086,0), (218245775,3145378089473,1), (223348775,1199632893848,0), (223859075,1328416029098,1),
  (232186500,2885684560711,0), (235758600,2630917923586,1), (250047000,1611851375086,0), (261621275,1157638393223,0), (269275775,3089385421973,1), (271479600,83251552336,0),
  (272337575,628507685348,0), (276930275,1787555902598,0), (282033275,3075387255098,1), (285768000,2297761551961,1), (289340100,2042994914836,0), (290198075,1902340870973,1),
  (297852575,600511351598,0), (303628500,1023928366336,0), (315202775,1745561401973,0), (321489000,2983671728836,0), (322857275,443731882598,1), (325061100,2728905091711,1),
  (325408775,1087647558848,0), (328470575,1860346370348,0), (330511775,2375478911348,1), (339349500,1709838543211,1), (342921600,1455071906086,0), (343779575,2490263879723,0),
  (348882575,544518684098,0), (351434075,1188434360348,1), (357210000,436005357586,1), (375070500,2395748720086,1), (376438775,1031654891348,0), (378990275,1675570567598,0),
  (386644775,373741048223,0), (392931000,1121915534461,1), (394299275,2305488076973,0), (402464075,1132441692848,1), (405015575,1776357369098,1), (410791500,3081658896961,1),
  (414363600,2826892259836,0), (415221575,1118443525973,1), (428652000,1807825711336,0), (432224100,1553059074211,1), (437674775,317748380723,1), (442777775,1605579733223,1),
  (456045575,1720364701598,1), (471354575,2350282210973,0), (482233500,1219902702586,1), (485805600,965136065461,1), (500094000,3179646065086,0), (509627075,2308287710348,0),
  (517954500,1905812879461,1), (522384575,2294289543473,1), (527487575,348544347848,0), (535815000,631979693836,1), (539387100,377213056711,0), (553675500,2591723056336,1),
  (567801275,821682388223,0), (571536000,1317889870711,1), (575966075,2882212552223,1), (578007275,163768545098,1), (578517575,292551680348,0), (581069075,936467356598,0),
  (588723575,2868214385348,1), (589396500,44056685086,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (3233576548125, 46234177711, [
  (17860500,2005977540211,1), (20079275,1492350116723,1), (25182275,2780181469223,0), (32836775,1478351949848,1), (35388275,2122267626098,1), (35721000,732144354586,0),
  (45594275,1464353782973,1), (53581500,2691887717086,0), (71442000,1418054531461,1), (78763775,134527929848,0), (86418275,2066274958598,0), (91521275,120529762973,1),
  (96624275,1408361115473,1), (99175775,2052276791723,0), (106830275,750447272348,1), (107163000,2103964708336,1), (125023500,830131522711,0), (139999775,2654197967348,0),
  (142551275,64537095473,1), (142884000,2789874885211,0), (145102775,708452771723,0), (162963275,1982285957348,0), (178605000,242208513961,1), (196465500,2201951876461,1),
  (203787275,2584207132973,0), (206338775,3228122809223,1), (214326000,928118690836,0), (232186500,2887862053336,1), (250047000,1614028867711,0), (267907500,340195682086,1),
  (270126275,3158131974848,0), (275229275,1212386779223,1), (285768000,2299939044586,1), (303628500,1026105858961,0), (321156275,3102139307348,1), (321489000,2985849221461,1),
  (333913775,3088141140473,0), (341568275,1786311621098,1), (375070500,2397926212711,1), (387495275,442487601098,0), (392598275,1730318953598,0), (392931000,1124093027086,0),
  (397701275,3018150306098,1), (410791500,3083836389586,0), (428652000,1810003203961,1), (446512500,536170018336,0), (448731275,2962157638598,1), (451282775,372496766723,0),
  (461488775,2948159471723,1), (464373000,2495913380836,0), (482233500,1222080195211,0), (499761275,2906164971098,0), (500094000,3181823557711,0), (502312775,316504099223,0),
  (504864275,960419775473,1), (507415775,1604335451723,0), (515070275,302505932348,1), (517954500,1907990372086,0), (535815000,634157186461,0), (553342775,260511431723,1),
  (553675500,2593900548961,0), (558445775,1548342784223,1), (560997275,2192258460473,1), (571203275,1534344617348,0), (571536000,1320067363336,1), (573754775,2178260293598,0),
  (578857775,232515097973,0), (589396500,46234177711,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (3233576548125, 164940801139, [
  (7654500,248929802389,0), (13785575,3016342723577,1), (43375500,640878474889,1), (49506575,2624394051077,1), (61236000,836852811139,0), (67367075,2428419714827,0),
  (73993500,976834479889,0), (81648000,1060823481139,0), (94405500,1200805149889,1), (103088075,2036471042327,0), (120948575,1840496706077,1), (137781000,1676742823639,0),
  (156669575,1448548033577,1), (160744500,1928709827389,0), (168399000,2012698828639,1), (181156500,2152680497389,1), (192390575,1056599361077,1), (211774500,2488636502389,0),
  (228111575,664650688577,0), (234738000,2740603506139,1), (242392500,2824592507389,0), (263832575,272702016077,0), (267907500,3104555844889,0), (298525500,206935301764,1),
  (311283000,346916970514,0), (317414075,2918355555452,0), (335274575,2722381219202,0), (370995575,2330432546702,0), (390379500,1214803316764,0), (415894500,1494766654264,0),
  (428652000,1634748323014,0), (442437575,1546535201702,0), (472027500,2110685996764,0), (478158575,1154586529202,1), (489888000,2306660333014,1), (496019075,958612192952,1),
  (497542500,2390649334264,0), (510300000,2530631003014,1), (520506000,2642616338014,0), (531740075,566663520452,1), (533263500,2782598006764,1), (549600575,370689184202,1),
  (567461075,174714847952,1), (585321575,3212317059827,0), (589396500,164940801139,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (14012165041875, 176381939128, [
  (2551500,13642618472878,0), (3402000,4119198942253,1), (4252500,8607944453503,0), (4430075,5394742939829,1), (10206000,12004832948503,0), (11907000,6970158929128,1),
  (16159500,1389556401628,1), (17860500,10367047424128,1), (18208175,736153003829,0), (19909175,7772564886329,1), (20759675,11290770827579,0), (21262500,297699385378,0),
  (22963500,9275190407878,0), (28244075,5819354001704,0), (29767500,3148659372253,1), (30795575,2361806783579,0), (30965675,11472746996954,1), (31468500,12126150394753,1),
  (38620175,1100105342579,1), (39470675,4618311283829,0), (39973500,964945339753,1), (40824000,5453690851003,0), (41001575,2543782952954,0), (41171675,11654723166329,1),
  (44403575,2604441676079,1), (49329000,8304650837878,1), (49506575,9701512281704,1), (56983500,6666865313503,1), (57331175,8439810840704,1), (58011575,2847076568579,1),
  (58684500,1632191294128,1), (62264075,6425941232954,1), (63114575,9944147174204,0), (65488500,9517825300378,1), (65836175,1585375127579,1), (67189500,4483151281003,1),
  (68217575,3029052737954,1), (73490675,5224898515079,1), (75872075,6668576125454,0), (76545000,11822856779128,1), (80975075,13765646731079,0), (81825575,3271687630454,1),
  (82498500,1207580232253,1), (84377075,13826305454204,1), (84547175,8925080625704,1), (85050000,661651724128,1), (89650175,2009986189454,1), (91854000,8547285730378,0),
  (92031575,3453663799829,0), (92201675,12564604013204,0), (94405500,8001357222253,0), (94583075,14008281623579,1), (94753175,9107056795079,0), (96106500,2966683202878,0),
  (97985075,56775304829,1), (99508500,6909500206003,1), (99686075,7093187187329,1), (102060000,6363571697878,1), (102237575,3635639969204,0), (103088075,7153845910454,0),
  (103761000,1328897678503,0), (107510675,5831485746329,0), (108013500,9760460192878,0), (109714500,4725786173503,0), (110912675,5892144469454,1), (113464175,2434597251329,1),
  (115668000,8122674668503,1), (115845575,3878274861704,0), (116696075,7396480802954,1), (117369000,3088000649128,1), (118219500,7576746160378,1), (119920500,2542072141003,1),
  (121799075,481386366704,0), (123500075,7517798249204,1), (123670175,2616573420704,1), (127575000,904286616628,0), (129276000,9881777639128,0), (129453575,4120909754204,0),
  (131827500,9335849131003,0), (132175175,9774302749454,1), (134556575,11217980359829,1), (135229500,13278666134128,0), (136080000,3755246603503,1), (137781000,12732737626003,0),
  (139659575,4302885923579,1), (140510075,7821091864829,0), (141183000,2663389587253,0), (142884000,11640880609753,1), (143231675,13474484860079,0), (143734500,2117461079128,1),
  (145435500,11094952101628,0), (145783175,10016937641954,0), (147136500,6060278082253,1), (148334675,6559390423829,0), (150035675,13595802306329,0), (153090000,9457166577253,1),
  (153940500,13945912088503,0), (155641500,8911238069128,0), (155819075,1087973597954,0), (157342500,3876564049753,1), (158370575,11642591421704,1), (161595000,12308126564128,0),
  (163296000,7273452544753,1), (163473575,4727496985454,1), (163643675,13838437198829,1), (164997000,2238778525378,1), (166025075,1269949767329,0), (166195175,10380889980704,1),
  (167548500,1692850017253,0), (169249500,10670341039753,0), (169427075,1330608490454,1), (174530075,8427679096079,1), (177081575,4970131877954,1), (178605000,3997881496003,0),
  (182857500,12429444010378,0), (187457675,250883218829,1), (188138075,8670313988579,1), (188811000,1814167463503,1), (190512000,10791658486003,1), (192390575,12249178652954,0),
  (194764500,5211055958503,1), (195112175,3890406606329,0), (196465500,176381939128,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (14012165041875, 183031561109, [
  (850500,3701237502359,0), (1871100,2318218615109,1), (2551500,10737649384859,0), (2899175,9032546657287,0), (5450675,10488356012287,0), (6974100,9415289220734,1),
  (8852675,12429435152287,1), (9525600,5957742002609,0), (12254675,358349250412,0), (12927600,6018400725734,0), (15656675,2299428390412,0), (17357675,3269967960412,1),
  (18030600,13115471331359,0), (18711000,7522737059234,0), (19058675,4240507530412,0), (20582100,9657924113234,1), (20759675,5211047100412,0), (25862675,8122665810412,0),
  (27216000,668301346109,0), (29264675,10063744950412,0), (31638600,13358106223859,1), (33517175,12490093875412,0), (34367675,12975363660412,1), (34870500,4307824733609,1),
  (35891100,2924805846359,1), (36068675,13945903230412,1), (36919175,419007973537,0), (38620175,1389547543537,0), (39470675,1874817328537,1), (44396100,10082535175109,0),
  (45927000,8008006844234,1), (47125175,6242245393537,1), (51030000,1092912407984,1), (53581500,11647530231734,1), (53929175,10124403673537,1), (55630175,11094943243537,0),
  (56133000,8189983013609,0), (57331175,12065482813537,0), (65836175,2906015621662,1), (68210100,10507146236984,0), (68890500,4914411964859,1), (70761600,7049599018859,0),
  (70939175,5817634331662,0), (72292500,4975070687984,1), (74844000,1517523469859,0), (76892675,9214522826662,0), (77743175,9699792611662,1), (80967600,7231575188234,1),
  (84369600,7292233911359,0), (85050000,1699499639234,0), (87098675,1025595204787,0), (88799675,1996134774787,0), (89472600,377139475109,1), (92201675,3937213914787,0),
  (93555000,8857228967984,0), (95603675,5878293054787,1), (97304675,6848832624787,0), (97977600,7534868803859,0), (102230100,11113733468234,0), (103080600,619774367609,1),
  (104108675,10730990904787,1), (104611500,12557411078609,0), (105809675,11701530474787,0), (107163000,9099863860484,1), (107510675,12672070044787,0), (108183600,7716844973234,0),
  (109211675,13642609614787,0), (109714500,5642316642359,0), (110912675,600984142912,0), (111415500,12678728524859,1), (112613675,1571523712912,0), (115165175,3027333067912,0),
  (115838100,11356368360734,0), (119417675,5453681992912,1), (120941100,4441273924484,1), (121791600,7959479865734,1), (121969175,6909491347912,0), (124343100,4501932647609,0),
  (124520675,8365300702912,1), (125023500,12921363417359,1), (127575000,9463816199234,1), (130474175,11762189197912,1), (131997600,8141456035109,1), (134549100,4683908816984,1),
  (137951100,4744567540109,0), (139652100,11780979422609,0), (140680175,3573261576037,0), (142203600,8323432204484,1), (142381175,4543801146037,1), (143054100,11841638145734,1),
  (145783175,6484880286037,0), (148334675,7940689641037,1), (148837500,13345974479234,0), (149185175,8425959426037,0), (154288175,11337578136037,1), (155811600,8566067096984,1),
  (156492000,2973332824859,0), (156662100,12084273038234,0), (158540675,13763927061037,1), (159391175,237031804162,1), (160241675,722301589162,0), (161765100,5169178601984,1),
  (161942675,1692841159162,0), (162793175,2178110944162,0), (163466100,12205590484484,0), (163643675,2663380729162,1), (164494175,3148650514162,0), (168746675,5574999439162,1),
  (169419600,8808701989484,1), (174522600,1893607553234,0), (176053500,13831244264234,0), (177251675,10427697289162,1), (177754500,6855491104859,1), (178605000,10373697046109,0),
  (178952675,11398236859162,0), (179625600,8990678158859,1), (180476100,12508884100109,0), (180653675,12368776429162,0), (184055675,297690527287,1), (187457675,2238769667287,1),
  (188811000,10555673215484,0), (195785100,5775765833234,1), (196465500,183031561109,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (14012165041875, 230300804128, [
  (1701000,9207791826628,1), (2551500,13696537337878,0), (4252500,8661863318503,0), (5620775,835902904079,0), (10206000,12058751813503,0), (15826775,1017879073454,1),
  (17860500,10420966289128,1), (21780275,11633155620329,0), (25515000,8783180764753,1), (26883275,4718061184079,1), (29434775,1260513965954,1), (35721000,6599466732253,0),
  (37422000,1564792712878,0), (39123000,10542283735378,0), (39640775,1442490135329,1), (39973500,1018864204753,0), (40491275,4960696076579,1), (43375500,4961681207878,0),
  (45076500,13939172230378,1), (45594275,12057766682204,0), (49329000,8358569702878,1), (51030000,3323895683503,0), (53248775,1685125027829,1), (53581500,2777967175378,1),
  (55282500,11755458197878,0), (56650775,1745783750954,1), (56983500,6720784178503,0), (58351775,8782195633454,1), (59202275,12300401574704,0), (61753775,8842854356579,1),
  (64638000,5082998654128,0), (69408275,12482377744079,0), (74511275,5567283307829,0), (75361775,9085489249079,0), (79096500,11330847136003,1), (79614275,12664353913454,1),
  (80464775,2170394812829,1), (80797500,6296173116628,0), (82498500,1261499097253,1), (83016275,12725012636579,1), (85050000,715570589128,1), (90670775,2352370982204,1),
  (91003500,4112459084128,1), (92704500,13089950106628,1), (93222275,12906988805954,1), (98325275,5991894369704,1), (98658000,2474673559753,1), (100359000,11452164582253,0),
  (104278775,2595005874704,0), (111933275,6234529262204,0), (119587775,9874052649704,1), (122472000,2050062497878,1), (128092775,3019616936579,0), (130644275,13574234760329,0),
  (131827500,9389767996003,1), (133195775,10116687542204,0), (136080000,3809165468503,0), (141183000,2717308452253,1), (145435500,11148870966628,1), (149688000,5568268439128,1),
  (151056275,13938187099079,0), (153940500,13999830953503,1), (159043500,12907973937253,0), (162112775,3626204167829,1), (164997000,2292697390378,0), (170617775,10783933496579,1),
  (172318775,3808180337204,0), (173169275,7326386278454,1), (176904000,9086474380378,1), (181156500,3505871852878,1), (183375275,7508362447829,1), (184225775,11026568389079,1),
  (186777275,7569021170954,0), (188478275,593268011579,0), (191029775,11147885835329,1), (193581275,7690338617204,1), (194764500,5264974823503,0), (196465500,230300804128,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (14012165041875, 243780520378, [
  (11056500,2548811999128,0), (11234075,7672814986079,0), (13608000,2002883491003,1), (15309000,10980374513503,1), (18888575,11312338373579,1), (22290575,11372997096704,1),
  (22963500,9342588989128,1), (25515000,8796660481003,0), (28917000,12739477484128,0), (32496575,11554973266079,0), (33169500,7158874956628,1), (37599575,4639878829829,0),
  (40151075,1182331611704,1), (51030000,3337375399753,0), (51207575,4882513722329,0), (62264075,8582695832954,1), (64815575,5125148614829,1), (73993500,12436183868503,0),
  (78246000,6855581341003,1), (80124575,12404195389829,1), (82498500,1274978813503,0), (82676075,8946648171704,1), (91854000,8614684311628,1), (97807500,12011572806628,1),
  (101387075,2274188627954,0), (103938575,12828806451704,0), (109041575,5913712015454,1), (113967000,13224747269128,1), (115668000,8190073249753,1), (127575000,971685197878,0),
  (131154575,13314076236704,1), (133528500,4368573692878,1), (133706075,9856529018579,0), (136257575,6398981800454,1), (141183000,2730788168503,1), (143912075,10038505187954,0),
  (145435500,11162350682878,0), (147314075,10099163911079,0), (149015075,3123410751704,1), (151566575,13678028575454,1), (154968575,13738687298579,0), (157520075,10281140080454,0),
  (159043500,12921453653503,1), (162623075,3366045644204,0), (168399000,6248994109753,0), (174352500,9645882604753,0), (176904000,9099954096628,1), (178605000,4065280077253,1),
  (193914000,789709028503,0), (194091575,7430180093579,1), (194942075,10948386034829,1), (196465500,243780520378,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (14012165041875, 532156211984, [
  (1878575,8412479709787,1), (2551500,11086774035734,0), (10206000,714132381359,1), (12084575,223552087912,1), (13608000,774791104484,0), (15309000,7811202986984,1),
  (17860500,4353655768859,0), (21262500,4414314491984,1), (23814000,956767273859,1), (23991575,7017329077912,0), (28917000,8053837879484,1), (36749075,284210811037,0),
  (41852075,3195829521037,1), (50357075,8048527371037,0), (52058075,9019066941037,1), (55460075,10960146081037,1), (60385500,12117972328859,1), (60563075,13871764791037,0),
  (61236000,1624013228234,1), (73993500,12360607221359,0), (78423575,10050265234162,1), (81648000,1987965566984,1), (83526575,12961883944162,1), (85050000,2048624290109,1),
  (86928575,890798042287,0), (95256000,2230600459484,0), (95433575,5743495892287,1), (100359000,9327671065109,1), (100536575,8655114602287,0), (102910500,5870123846984,0),
  (103938575,10596193742287,0), (113294075,1921996335412,0), (113967000,9570305957609,1), (123500075,7745233755412,1), (125023500,13270488068234,0), (127575000,9812940850109,1),
  (137108075,1497385273537,0), (138809075,2467924843537,0), (140510075,3438464413537,1), (142884000,3079822583234,0), (145435500,13634440406984,1), (149865575,8776432048537,1),
  (156669575,12658590328537,1), (164146500,6961980863234,1), (166698000,3504433645109,1), (171801000,10601504250734,0), (171978575,7381281416662,1), (175380575,9322360556662,0),
  (177081575,10292900126662,0), (193914000,3989703430109,1), (194942075,6471400569787,1), (196465500,532156211984,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (14012165041875, 804446480234, [
  (1368275,11229740406037,1), (9873275,2070273214162,0), (10206000,986422649609,1), (11056500,4504628590859,0), (11574275,3040812784162,0), (13608000,1047081372734,1),
  (15309000,8083493255234,0), (17860500,4625946037109,1), (20412000,1168398818984,1), (24331775,10319859559162,1), (26032775,11290399129162,0), (27733775,12260938699162,0),
  (28917000,8326128147734,0), (29434775,13231478269162,0), (32836775,1160392367287,0), (36238775,3101471507287,0), (39123000,8508104317109,0), (45076500,5111215822109,1),
  (46444775,8924708927287,0), (50179500,12208286427734,0), (52731000,8750739209609,0), (54099275,13292136992287,1), (62937000,8932715378984,1), (63787500,12450921320234,1),
  (64305275,5103209370412,0), (68890500,5535826883984,1), (71109275,8985367650412,0), (72810275,9955907220412,0), (76545000,9175350271484,0), (77913275,12867525930412,1),
  (79614275,13838065500412,0), (79947000,9236008994609,0), (81315275,796440028537,1), (81648000,2260255835234,1), (82498500,5778461776484,1), (85050000,2320914558359,1),
  (86418275,3708058738537,1), (91521275,6619677448537,0), (92704500,5960437945859,0), (97474775,10016565943537,0), (97807500,13057508551484,1), (98658000,2563549450859,1),
  (102910500,6142414115234,1), (103761000,9660620056484,0), (104278775,13898724223537,0), (106312500,6203072838359,1), (107680775,1827638321662,0), (112783775,4739257031662,0),
  (113967000,9842596225859,0), (116518500,6385049007734,0), (119587775,8621415311662,0), (121288775,9591954881662,0), (121621500,13482119613359,0), (124690775,11533034021662,1),
  (127575000,10085231118359,1), (131494775,1403027259787,0), (135229500,13724754505859,0), (135747275,3829376184787,1), (139149275,5770455324787,1), (142551275,7711534464787,1),
  (142884000,3352112851484,0), (151389000,10509842180234,0), (153940500,7052294962109,1), (154458275,493146412912,0), (156492000,3594747743984,0), (157860275,2434225552912,0),
  (166365275,7286923402912,1), (171468275,10198542112912,1), (172318775,10683811897912,0), (174352500,7416247300859,1), (179122775,553805136037,1), (180823775,1524344706037,1),
  (185409000,11116429411484,0), (189328775,6377042556037,0), (192730775,8318121696037,1), (193914000,4261993698359,1), (195615000,11298405580859,0), (196465500,804446480234,0)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (25221897075375, 78951252703, [
  (4770275,12606070551554,0), (6123600,6520907648578,0), (19901700,14709835270453,1), (21432600,10014850100578,1), (22963500,5319864930703,1), (38272500,8813807382703,1),
  (46104575,16864312914929,0), (49166375,19048026947429,0), (53581500,12307749834703,0), (55112400,7612764664828,1), (56820875,24507312028679,0), (58174200,23444691400453,1),
  (71952300,6411721946953,1), (75014100,22243648682578,0), (75191675,12387699148304,0), (82846175,17846984229554,1), (87438875,21122555278304,0), (90323100,515694059203,0),
  (90500675,23306269310804,1), (104101200,8704621681078,0), (110224800,15146578076953,0), (111933275,13370370462929,1), (119587775,18829655544179,0), (122472000,2808593793328,1),
  (124002900,23335505698828,0), (127242275,24288940625429,1), (131834975,2342614598804,1), (142373700,17439477811078,0), (145613075,12169327745054,0), (147143975,13261184761304,0),
  (153267575,17628612826304,1), (157860275,20904183875054,1), (163983875,49714864679,1), (176231075,8784570994679,0), (180646200,952436865703,1), (183885575,14243856075929,1),
  (190009175,18611284140929,0), (197663675,24070569222179,1), (209910875,7583528276804,1), (215856900,19077263335453,1), (216034475,11950956341804,1), (217565375,13042813358054,1),
  (218918700,9687292995703,1), (223688975,17410241423054,0), (231165900,22571205787453,0), (232696800,17876220617578,0), (238997975,3106914510179,0), (243590675,6382485558929,0),
  (246474900,843251164078,0), (248005800,21370163069578,1), (252598500,7285207559953,0), (254129400,2590222390078,1), (263314800,24864105521578,0), (264845700,20169120351703,0),
  (265023275,21668483786429,0), (267907500,10779150011953,1), (270969300,1389179672203,0), (272677775,1905871792304,0), (280332275,7365156873554,1), (283216500,14273092463953,0),
  (283394075,9548870906054,1), (284747400,9578107294078,0), (286278300,4883122124203,0), (287986775,12824441954804,0), (289340100,20715048859828,0), (300056400,13072049746078,0),
  (303295775,23743012117304,1), (306180000,19514006141953,1), (306357575,704829074429,1), (318427200,7176021858328,1), (332382875,19266398350679,0), (336975575,22541969399429,0),
  (338328900,21806905876078,0), (339859800,17111920706203,0), (340037375,24725683431929,1), (347691875,4963071437804,1), (350753675,7146785470304,1), (353637900,78951252703,0)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (25221897075375, 299749004878, [
  (4770275,14627219206079,0), (7654500,2046720230878,0), (9355500,22051967117503,1), (10043375,1573461989579,1), (16839900,24320603362378,1), (21432600,10235647852753,0),
  (22963500,5540662682878,1), (23133600,5018997664003,0), (25352375,12492032152079,1), (29257200,11460954059878,0), (30795575,7966891406954,1), (33006875,17951317233329,0),
  (36068675,20135031265829,0), (38450075,13426176488204,0), (39803400,4339619965003,1), (41504400,24344866851628,1), (42865200,20171546700628,1), (43042775,16701747536954,0),
  (43723175,372419271704,1), (44566200,14954896511878,1), (46784975,2556133304204,1), (50697275,22161032618204,0), (54439475,8015418385454,1), (55112400,7833562417003,0),
  (59705100,18970503982753,1), (61406100,13753853794003,1), (61413575,4582134656579,1), (64467900,4363883454253,1), (65155775,15658417499204,0), (66686675,16750274515454,1),
  (72810275,21117702580454,1), (75014100,22464446434753,0), (76545000,17769461264878,0), (81307800,3162840736378,0), (82846175,19868132884079,0), (87438875,23143703932829,0),
  (91181075,8998089700079,0), (91854000,21263403716878,0), (94915800,11873433377128,0), (98835575,14457374781329,0), (99678600,22488709924003,0), (107163000,24757346168878,0),
  (121118675,21942661214954,0), (121799075,5613332949704,0), (124002900,23556303451003,0), (127064700,14166333111253,1), (128595600,9471347941378,1), (128773175,2180049220829,1),
  (129453575,11072618030954,1), (130126500,4776362771503,0), (132515375,13256332063454,0), (134896775,6547477285829,1), (137108075,16531903112204,1), (140169875,18715617144704,0),
  (142551275,12006762367079,1), (143904600,12965290393378,0), (145435500,8270305223503,1), (147143975,15282333415829,0), (151729200,14190596600503,1), (157860275,22925332529579,0),
  (162275400,7069262505628,1), (163133375,9871575313079,0), (163976400,1852612316878,1), (165507300,22379524222378,1), (170100000,8294568712753,0), (170787875,15330860394329,1),
  (173849675,17514574426829,0), (182177100,21700146523378,1), (183878100,16483496334628,0), (183885575,16265004730454,1), (186939900,7093525994878,1), (191540075,21724289811704,0),
  (196813175,8670532595204,0), (200547900,15804118635628,1), (202248900,10587468446878,1), (202936775,13037960660204,1), (204467675,14129817676454,0), (205310700,1197498107128,1),
  (206849075,7420962898829,1), (207529475,16313531708954,0), (215856900,19298061087628,1), (218245775,23956530822704,1), (219088800,9386425729003,0), (225900275,4193918828579,0),
  (233554775,9653203909829,0), (237459600,3490397841253,0), (238147475,12928774958579,0), (242052300,14627339407003,1), (248005800,21590960821753,0), (251925575,22755488104829,1),
  (254306975,16046633327204,1), (257361300,18121281859003,1), (259580075,2992876110704,1), (261961475,21505918408454,1), (267234575,8452161191954,1), (267907500,10999947764128,1),
  (269438400,6304962594253,1), (271139400,1088312405503,0), (272500200,22136889329878,0), (274201200,16920239141128,1), (280332275,9386305528079,1), (282543575,19370731354454,1),
  (284747400,9798905046253,1), (287809200,408934706503,0), (290198075,24830016435704,1), (294102900,6329226083503,0), (295641275,20304875690579,1), (300056400,13292847498253,1),
  (300233975,23580446739329,0), (301587300,8597862328378,0), (304649100,24429789064003,0), (311630675,14894117587829,1), (312473700,433198195753,1), (314012075,8185262810204,0),
  (316896300,12091804780378,1), (319958100,2701834440628,0), (321489000,23228746346128,0), (323877875,23628973717829,0), (324720900,13317110987503,1), (330001475,2774504707454,1),
  (332382875,21287547005204,1), (336798000,1500791722753,1), (340037375,1524935011079,0), (344630075,4800506059829,0), (348372275,15876788902454,0), (353637900,299749004878,0)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (25221897075375, 365260425853, [
  (3061800,16197187161478,1), (18370800,19691129613478,0), (19901700,14996144443603,1), (25352375,4499638793129,1), (31475975,8867066858129,1), (62093975,5482310107754,1),
  (76545000,17834972685853,1), (78075900,13139987515978,0), (95773775,4281267389879,0), (98835575,6464981422379,1), (101897375,8648695454879,0), (121799075,22842836666129,0),
  (124860875,25026550698629,1), (128595600,9536859362353,1), (132515375,5263938704504,0), (142373700,17725786984228,1), (146966400,3640831474603,1), (148497300,24167743380103,1),
  (153947975,20549936932004,1), (158540675,23825507980754,0), (160744500,11829759096478,1), (166195175,4062895986629,1), (169256975,6246610019129,0), (176911475,11705895100379,1),
  (177584400,10628716378603,1), (182177100,21765657944353,1), (192220475,22624465262879,1), (195282275,24808179295379,1), (218245775,15964137463754,1), (234227700,13467544620853,1),
  (237289500,4077574281103,1), (247332875,11487523697129,0), (249536700,16961487072853,0), (254987375,16946808778379,1), (259580075,20222379827129,0), (266376600,15760444354978,1),
  (272500200,22202400750853,1), (289340100,21001358032978,1), (291728975,17929480093004,1), (303118200,3968388579478,0), (303976175,1442439147629,1), (304649100,24495300484978,0),
  (306180000,19800315315103,0), (307710900,15105330145228,1), (317754275,11269152293879,0), (319285175,12361009310129,1), (321489000,23294257767103,0), (335267100,6261288313603,1),
  (337655975,241396429754,1), (338328900,22093215049228,1), (339859800,17398229879353,0), (343779575,4608824494754,0), (351434075,10068109576004,1), (353637900,365260425853,0)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (42036495125625, 70399280603, [
  (3402000,9593818811228,0), (6981575,1651688603254,1), (7314300,22647576027728,0), (9533075,20031281710129,1), (12084575,38410874817004,0), (14636075,14753972798254,1),
  (15309000,21907539605603,0), (16839900,32498552663228,1), (17187575,33133565905129,0), (22290575,27856256993254,0), (22963500,32826109768103,0), (26365500,313034173103,0),
  (32496575,17301639169504,0), (37599575,12024330257629,0), (37932300,24285361552103,1), (38272500,12626754967478,0), (42702575,6747021345754,0), (45254075,25126614452629,0),
  (50357075,19849305540754,1), (53241300,4086006751478,0), (53581500,34463895292478,0), (56983500,1950819697478,0), (60563075,9294687717004,0), (60895800,15004576913978,1),
  (63114575,27674280823879,1), (64638000,12869389859978,1), (65666075,4017378805129,1), (68217575,22396971912004,0), (68890500,14264540491853,1), (70421400,24855553549478,1),
  (73320575,17119663000129,0), (76545000,25183110654353,0), (83526575,6565045176379,0), (83859300,5723792275853,0), (85730400,4656198748853,0), (91181075,19667329371379,0),
  (91854000,4983755853728,1), (99168300,27560932600853,0), (101039400,26493339073853,1), (106490075,3835402635754,1), (108693900,37411909236353,1), (109041575,22214995742629,1),
  (114477300,7361577800228,0), (114817500,37739466341228,0), (116348400,6293984273228,1), (121799075,30039971025754,0), (122472000,6621541378103,1), (124350575,6383069007004,0),
  (132005075,19485353202004,1), (134556575,37864946308879,1), (137108075,14208044290129,0), (137781000,28458681703103,0), (139659575,32587637397004,1), (144762575,27310328485129,0),
  (145095300,8999363324603,0), (146966400,7931769797603,1), (148837500,6864176270603,1), (152749800,19917933487103,1), (154968575,16755710661379,0), (156492000,17782746433103,1),
  (160071575,11478401749504,0), (162275400,29768910122603,0), (164146500,28701316595603,1), (168058800,41755073812103,1), (168399000,30096467227478,1), (169929900,40687480285103,0),
  (172829075,19303377032629,0), (175380575,37682970139504,1), (175713300,10637148848978,1), (176053500,41015037389978,1), (179455500,8501961794978,0), (180483575,32405661227629,0),
  (183035075,8748759208879,1), (183708000,9897112426853,1), (185586575,27128352315754,1), (187110000,19420531957478,0), (188138075,3471450297004,0), (190689575,21851043403879,0),
  (191362500,20815682589353,1), (198676800,1356364210853,1), (200547900,288770683853,0), (206331300,12274934373353,1), (208202400,11207340846353,1), (210073500,10139747319353,1),
  (218756075,13844091951379,0), (221640300,34112074698353,0), (221980500,22453468113728,1), (226410575,26946376146379,0), (228962075,3289474127629,1), (229635000,33372038276228,1),
  (231513575,21669067234504,1), (233037000,858962681228,1), (236616575,16391758322629,0), (237289500,2254113313103,1), (238820400,12845126370728,0), (240691500,11777532843728,0),
  (241719575,11114449410754,1), (244944000,13172683475603,1), (246822575,5837140498879,0), (249374075,24216733605754,1), (251925575,559831587004,1), (252258300,35749860222728,1),
  (254129400,34682266695728,1), (254477075,18939424693879,1), (256000500,33614673168728,0), (259580075,13662115782004,1), (259912800,4631935259603,0), (267567300,15550505422103,1),
  (267907500,3891898837478,1), (272337575,21487091065129,0), (274889075,39866684172004,0), (277440575,16209782153254,1), (279992075,34589375260129,1), (284747400,36320052220103,0),
  (287646575,5655164329504,1), (290530800,6269720783978,0), (290871000,36647609324978,1), (298185300,17188290946478,1), (298525500,5529684361853,0), (300404075,13480139612629,0),
  (301927500,15053103892478,0), (305507075,8202830700754,1), (308058575,26582423807629,0), (313161575,21305114895754,0), (313494300,39025431271478,1), (318264575,16027805983879,1),
  (321148800,7907506308353,0), (321489000,38285394849353,1), (323367575,10750497072004,1), (331022075,23852781267004,0), (332545500,16690889416853,0), (333573575,195879248254,0),
  (336798000,18086040048728,0), (338328900,28677053106353,0), (338676575,36955065462004,1), (341228075,13298163443254,0), (343779575,31677756550129,0), (344452500,29004610211228,1),
  (347854500,38528029741853,0), (351434075,2743545619504,0), (351766800,9545291832728,1), (352107000,39923180373728,1), (355509000,7410104778728,1), (359088575,15845829814504,0),
  (359421300,20463861995228,0), (359761500,8805255410603,0), (363163500,18328674941228,0), (364191575,10568520902629,0), (366743075,28948114009504,0), (367075800,31382432157728,0),
  (368946900,30314838630728,0), (371846075,23670805097629,0), (378472500,40165815266228,0), (387155075,7838878362004,1), (389706575,26218471468879,1), (390379500,10443040934978,0),
  (391910400,21034053992603,1), (394809575,20941162557004,0), (397361075,39320755663879,0), (405015575,10386544733254,0), (405348300,1902292718978,1), (405688500,32280181259978,0),
  (407219400,834699191978,1), (412670075,23488828928254,0), (422876075,12934211104504,1), (424399500,21604245989978,0), (425427575,31313804211379,0), (427979075,7656902192629,0),
  (430530575,26036495299504,1), (440736575,15481877475754,1), (443288075,33861470582629,1), (443961000,2800041821228,1), (450942575,4927259652004,1), (453146400,24309625041353,1),
  (455017500,23242031514353,0), (456045575,41686445865754,0), (458597075,18029543847004,1), (461148575,36409136953879,0), (466584300,5177863767728,0), (468455400,4110270240728,0),
  (470326500,3042676713728,1), (474238800,16096433930228,1), (476109900,15028840403228,0), (477981000,13961246876228,0), (479009075,38956803325129,1), (481560575,15299901306379,1),
  (484112075,33679494413254,0), (486663575,10022592394504,1), (489547800,37933574255228,1), (489888000,26274967670603,1), (496869575,41504469696379,0), (497202300,6815649292103,1),
  (497542500,37193537833103,1), (499073400,5748055765103,1), (500944500,4680462238103,1), (501972575,36227160784504,1), (504524075,12570258765754,1), (506727900,16666625927603,1),
  (508599000,15599032400603,1), (512178575,25672542960754,1), (512851500,16994183032478,1), (514730075,2015640942004,1), (519833075,38774827155754,0), (527487575,9840616225129,1),
  (527820300,8453434816478,0), (529691400,7385841289478,1), (532590575,4563307313254,1), (537345900,18304411451978,0), (540245075,17665591508254,0), (543129300,30290575141478,0),
  (550783800,41209145303978,0), (555554075,1833664772629,0), (558105575,20213257879504,0), (558438300,10091220340853,0), (558778500,40469108881853,1), (562180500,7956033286853,0),
  (563208575,14935948967629,0), (565760075,33315542074504,1), (566092800,21009790503353,1), (566433000,9351183918728,0), (568311575,9658640055754,1), (570863075,28038233162629,1),
  (573414575,4381331143879,1), (573747300,31928360665853,0), (575966075,22760924250754,0), (578517575,41140517357629,1), (581069075,17483615338879,1), (583272900,41779337301353,1),
  (586172075,12206306427004,1), (589056300,11729005865228,0), (589396500,70399280603,1)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (54970801318125, 558875920381, [
  (10206000,30067011692881,1), (12084575,22169590351658,0), (52908575,6225678281033,0), (58011575,38589440096033,1), (60215400,9744473023756,1), (70421400,39252608796256,1),
  (76545000,1986688941631,1), (86751000,31494824714131,1), (88629575,12888805713533,0), (90833400,43298079023131,1), (96957000,6032159168506,1), (121451400,21880883704381,0),
  (129453575,51915694961033,1), (142884000,28877167508506,0), (165174575,3608021075408,0), (199017000,26259510302881,1), (200895575,10271148507908,1), (211101575,20027870819783,0),
  (250047000,8887785211006,1), (262131575,13840681061033,0), (267234575,46204442876033,0), (272337575,23597403372908,1), (285768000,2224657778506,1), (289850400,14027912087506,1),
  (292749575,43110847996658,0), (300056400,43536047860006,1), (302955575,52867570308533,0), (306180000,6270128005381,0), (331695000,25069666118506,1), (335777400,36872920427506,1),
  (343779575,36923658237908,1), (353985575,46680380549783,0), (359088575,24073341046658,0), (364191575,1466301543533,1), (372519000,33160606572256,1), (379500575,43586785670408,0),
  (392931000,37206076799131,0), (398034000,51960144685381,1), (408240000,26497479139756,1), (412322400,38300733448756,1), (425427575,5035834096658,1), (428652000,30542949366631,1),
  (435633575,14792556408533,1), (438858000,5080283821006,0), (440736575,47156318223533,0), (442940400,16883538130006,1), (481560575,31212406152908,1), (488867400,39728546470006,1),
  (496869575,18362088961658,0), (517281575,37875533585408,1), (519485400,18311351151256,1), (522384575,15268494082283,1), (525609000,36016232614756,1), (527487575,47632255897283,0),
  (551124000,54815770727881,1), (571536000,3890439636631,0), (573414575,9081304323533,0), (578517575,41445066138533,1), (583620575,18838026635408,0), (585824400,45201829718131,0),
  (593826575,28594748947283,1), (596030400,19739164172506,1), (607257000,52198113522256,0), (627669000,1272782431006,1), (629547575,35257876379783,0), (652163400,17121506966881,1),
  (655062575,32164281500408,0), (658287000,34826388430381,0), (665268575,41921003812283,1), (694008000,28163260997881,1), (698090400,39966515306881,0), (704214000,2700595452256,1),
  (708296400,14503849761256,0), (714420000,32208731224756,1), (721401575,13126774550408,1), (731607575,22883496862283,0), (736710575,276457359158,0), (741813575,32640219174158,0),
  (746916575,10033179671033,1), (754223400,37348858101256,0), (787740575,49060068918533,0), (792843575,26453029415408,0), (797946575,3845989912283,1), (801171000,8173878700381,1),
  (803049575,36209751727283,0), (808152575,13602712224158,1), (811377000,37682014472881,1), (820562400,9268535350006,1), (826686000,26973416813506,0), (840974400,13314005576881,1),
  (847098000,31018887040381,1), (854079575,30022561968533,1), (861386400,17359475803756,0), (864285575,39779284280408,0), (867510000,35064357267256,0), (869388575,17172244777283,1),
  (871592400,46867611576256,1), (889800575,36685689401033,1), (917519400,14741818598131,0), (945933575,7891460139158,0), (948137400,48295424597506,0), (951036575,40255221954158,0),
  (954261000,11029504742881,0), (961242575,50011944266033,0), (973652400,12124161392506,1), (979776000,29829042856006,1), (1002066575,34068032195408,1), (1007169575,11460992692283,1),
  (1012272575,43824754507283,0), (1029785400,9506504186881,0), (1032684575,8367397812908,1), (1056321000,31256855877256,1), (1078611575,24787247557283,0), (1080815400,47105580413131,1),
  (1122660000,3176533126006,1), (1143072000,7222003352881,0), (1147154400,19025257661881,0), (1150053575,38113502422283,0), (1165362575,25263185231033,0), (1168587000,26021541466006,0),
  (1170465575,2656145727908,0), (1175568575,35019907542908,0), (1178793000,558875920381,1)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (54970801318125, 5212488730381, [
  (64815575,47420728042283,0), (76545000,6640301751631,0), (80124575,34570410851033,1), (131154575,28383221092283,0), (156669575,25289626212908,1), (173502000,12113584999756,1),
  (183708000,41621720772256,1), (279141575,32428691319158,0), (289347575,42185413631033,1), (294450575,19578374127908,0), (295974000,36386406361006,1), (326592000,14969211042256,1),
  (370995575,10297589489783,1), (382725000,12351553836631,1), (418446000,5688426404131,0), (427128575,36474161546033,1), (428652000,35196562176631,1), (442437575,23623844354783,1),
  (447540575,1016804851658,0), (494991000,7116239425381,0), (503673575,27193376907908,0), (508776575,4586337404783,0), (515403000,11161709652256,0), (518982575,14343059716658,1),
  (525609000,40669845424756,1), (602154000,42097658446006,1), (612360000,16634992900381,0), (656763575,8631807631658,1), (704214000,7354208262256,0), (717999575,12201340184783,0),
  (723102575,44565101999783,1), (734832000,40907814261631,1), (748617575,41471507120408,0), (770553000,34244686829131,0), (799647575,35284317361658,0), (836892000,6164364077881,0),
  (847098000,35672499850381,1), (857304000,10209834304756,0), (871089575,48610572226658,1), (877716000,14255304531631,0), (881295575,3396493220408,0), (891501575,13153215532283,0),
  (923643000,37100312871631,0), (947634575,39329787588533,0), (954261000,15683117552881,1), (962943575,26479470397283,1), (1013973575,20292280638533,1), (1046115000,6402332914756,0),
  (1056321000,35910468687256,1), (1090518575,11011496000408,0), (1132866000,37338281708506,1), (1178793000,5212488730381,1)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (54970801318125, 14752394990881, [
  (30618000,48306000990256,0), (40824000,22843335444631,0), (43042775,42370500504158,1), (53248775,52127222816033,0), (66339000,41642873557756,0), (96957000,20225678239006,0),
  (107163000,49733814011506,0), (117369000,24271148465881,0), (124690775,10482676362908,0), (134896775,20239398674783,0), (153090000,17608021033381,1), (173502000,21653491260256,0),
  (183708000,51161627032756,1), (191029775,46415970731033,0), (193914000,25698961487131,1), (196132775,23808931227908,0), (201235775,1201891724783,1), (209223000,14990363827756,0),
  (211441775,10958614036658,0), (219429000,44498499600256,1), (295974000,45926312621506,0), (306180000,20463647075881,0), (326592000,24509117302756,1), (344119775,27854401454783,0),
  (352107000,43308655415881,0), (354325775,37611123766658,1), (362313000,17845989870256,0), (405355775,31423934007908,1), (408240000,40690998210256,1), (415561775,41180656319783,1),
  (425767775,50937378631658,0), (428652000,44736468437131,0), (438858000,19273802891506,0), (459270000,23319273118381,1), (469476000,52827408890881,0), (497209775,9292832178533,0),
  (512518775,51413316305408,0), (515403000,20701615912756,0), (546021000,54255221912131,0), (553342775,35469404234783,0), (563548775,45226126546658,0), (568651775,22619087043533,0),
  (578857775,32375809355408,0), (589063775,42132531667283,1), (617463000,40928967047131,0), (627669000,15466301501506,0), (645196775,13338302405408,0), (648081000,19511771728381,1),
  (701329775,39514874461658,1), (726844775,36421279582283,1), (734832000,50447720522131,0), (777874775,30234089823533,1), (793183775,17383772632283,1), (803389775,27140494944158,0),
  (826686000,41166935884006,0), (836892000,15704270338381,0), (847098000,45212406110881,0), (854419775,20953305185408,1), (859522775,53317067000408,1), (867510000,49257876337756,0),
  (874831775,40466749809158,1), (879934775,17859710306033,0), (923643000,46640219132131,1), (925861775,34279560050408,1), (941170775,21429242859158,1), (944055000,50685689359006,0),
  (951376775,31185965171033,0), (997303775,47605814915408,0), (1007509775,2391735909158,1), (1017715775,12148458221033,0), (1022818775,44512220036033,1), (1030806000,26650836834631,1),
  (1056321000,45450374947756,1), (1066527000,19987709402131,0), (1094260775,2867673582908,1), (1104466775,12624395894783,0), (1153278000,50923658195881,0), (1178793000,14752394990881,1)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (79402268570625, 276837984139, [
  (340200,77822949627139,0), (517775,24688046442827,1), (1701000,70398321916639,0), (2041200,68542164989014,1), (2218775,45312012305327,0), (2721600,64829851133764,1),
  (3402000,61117537278514,1), (3919775,65935978167827,0), (5103000,51836752640389,0), (5620775,7157675459702,1), (6804000,42555968002264,1), (7144200,40699811074639,1),
  (7321775,27781641322202,0), (7824600,36987497219389,0), (8505000,33275183364139,0), (8845200,31419026436514,0), (9022775,48405607184702,0), (9525600,27706712581264,0),
  (10546200,22138241798389,0), (10723775,69029573047202,1), (11907000,14713614087889,1), (12424775,10251270339077,0), (13608000,5432829449764,0), (13948200,3576672522139,0),
  (14125775,30875236201577,0), (14628600,79266627237514,1), (15826775,51499202064077,1), (17010000,66273528744139,1), (17350200,64417371816514,0), (19051200,55136587178389,0),
  (19228775,13344865218452,1), (19731600,51424273323139,1), (20412000,47711959467889,1), (20752200,45855802540264,0), (20929775,33968831080952,1), (21432600,42143488685014,0),
  (22453200,36575017902139,1), (22630775,54592796943452,0), (23814000,29150390191639,0), (24154200,27294233264014,1), (24331775,75216762805952,1), (25855200,18013448625889,0),
  (26032775,16438460097827,1), (27733775,37062425960327,1), (28236600,5020350132514,1), (29257200,78854147920264,1), (29434775,57686391822827,1), (32836775,19532054977202,0),
  (34020000,52867950933514,1), (34360200,51011794005889,0), (34537775,40156020839702,1), (35040600,47299480150639,0), (35721000,43587166295389,0), (36061200,41731009367764,1),
  (36238775,60779986702202,0), (37422000,34306381657264,0), (37762200,32450224729639,1), (37939775,2001683994077,0), (39640775,22625649856577,0), (40824000,15744812381014,0),
  (41341775,43249615719077,0), (42525000,6464027742889,0), (42865200,4607870815264,1), (43042775,63873581581577,0), (44566200,74729354747764,1), (44743775,5095278873452,1),
  (45927000,67304727037264,1), (46267200,65448570109639,0), (46444775,25719244735952,1), (46947600,61736256254389,1), (47968200,56167785471514,1), (49846775,66967176460952,0),
  (51030000,39462373122889,0), (52731000,30181588484764,1), (53248775,28812839615327,0), (53751600,24613117701889,1), (54772200,19044646919014,0), (54949775,49436805477827,0),
  (56473200,9763862280889,0), (56650775,70060771340327,0), (58174200,483077642764,1), (58351775,11282468632202,1), (58854600,76173032358139,1), (59535000,72460718502889,0),
  (60052775,31906434494702,0), (61236000,63179933864764,1), (61576200,61323776937139,1), (61753775,52530400357202,1), (62256600,57611463081889,1), (63454775,73154366219702,0),
  (63957600,48330678443764,0), (64638000,44618364588514,1), (64978200,42762207660889,1), (65155775,14376063511577,1), (65658600,39049893805639,1), (67359600,29769109167514,0),
  (68557775,55623995236577,0), (70258775,76247961099077,0), (71782200,5639069108389,1), (72462600,1926755253139,1), (73143000,77616709968514,0), (74163600,72048239185639,0),
  (75361775,58717590115952,1), (77062775,79341555978452,1), (78586200,47918199126514,0), (78763775,20563253270327,0), (80287200,38637414488389,1), (80464775,41187219132827,1),
  (81648000,31212786777889,0), (82165775,61811184995327,1), (82668600,25644315995014,0), (83689200,20075845212139,0), (85567775,23656848149702,0), (87091200,1514275935889,0),
  (88969775,64904779874702,0), (90153000,64211132157889,0), (90493200,62354975230264,0), (90670775,6126477166577,0), (92194200,53074190592139,1), (93555000,45649562881639,0),
  (93895200,43793405954014,1), (94072775,47374408891577,0), (95256000,36368778243514,1), (95596200,34512621315889,0), (95773775,67998374754077,1), (96957000,27087993605389,1),
  (97297200,25231836677764,0), (97474775,9220072045952,0), (97977600,21519522822514,1), (99175775,29844037908452,0), (100699200,6670267401514,0), (100876775,50468003770952,1),
  (101379600,2957953546264,0), (102400200,76791751334014,0), (102577775,71091969633452,0), (103080600,73079437478764,1), (103761000,69367123623514,0), (104101200,67510966695889,0),
  (104278775,12313666925327,0), (105802200,58230182057764,0), (105979775,32937632787827,0), (107163000,50805554347264,0), (107503200,48949397419639,1), (107680775,53561598650327,0),
  (108864000,41524769709139,0), (109204200,39668612781514,0), (109381775,74185564512827,1), (111082775,15407261804702,0), (112266000,22963200432889,1), (112606200,21107043505264,0),
  (112783775,36031227667202,0), (114307200,11826258867139,0), (114484775,56655193529702,0), (116185775,77279159392202,1), (116688600,78235428944389,1), (117369000,74523115089139,1),
  (117886775,18500856684077,0), (118389600,68954644306264,1), (119070000,65242330451014,1), (119410200,63386173523389,1), (120090600,59673859668139,1), (121111200,54105388885264,0),
  (121288775,59748788409077,0), (121791600,50393075030014,0), (122812200,44824604247139,1), (122989775,970485700952,1), (124173000,37399976536639,1), (124513200,35543819609014,1),
  (124690775,21594451563452,1), (125874000,28119191898514,1), (126214200,26263034970889,0), (127915200,16982250332764,0), (128092775,62842383288452,0), (129793775,4064080580327,0),
  (130296600,3989151839389,1), (130977000,276837984139,1)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (79402268570625, 949800777616, [
  (517775,50388470209013,0), (5443200,19305130395241,1), (8505000,24667361519491,1), (10546200,1774759412116,1), (10723775,40076487277763,0), (12247200,22398725274616,1),
  (14125775,10171736777138,1), (18208175,37807851032888,0), (26713175,2747109066638,0), (28917000,33948146157616,0), (29257200,69833846758366,0), (30115175,52244627136638,1),
  (32319000,75196077882616,0), (34360200,52303475775241,0), (35721000,37041741036991,1), (36061200,72927441637741,0), (36238775,14296529949638,0), (37939775,39045288984638,1),
  (41164200,55397070654616,1), (46444775,3984547018388,0), (48826175,6871902239138,0), (52731000,5074593950116,1), (53929175,1715910773513,1), (56133000,46322525675116,1),
  (57834000,66946491537616,0), (58174200,23429923567741,1), (59032175,75962187878513,1), (59535000,8168188829491,0), (60052775,43170082157138,1), (70939175,10996695411638,0),
  (72640175,35745454446638,0), (73660775,2953348725263,0), (76545000,55603310313241,1), (79947000,17448973467616,1), (83349000,58696905192616,0), (83689200,15180337222741,0),
  (84547175,50182230550388,1), (88452000,41166534209491,0), (88792200,77052234810241,0), (89650175,45026239084763,0), (94753175,39870247619138,0), (95773775,7078141897763,1),
  (98155175,9965497118513,1), (103761000,67977689830741,1), (105462000,9199387122616,0), (109381775,46263677036513,1), (112606200,48178682602741,1), (117709200,30648311619616,1),
  (117886775,11202935070263,0), (119587775,35951694105263,0), (120268175,14090290291013,0), (125371175,8934298825388,0), (130474175,3778307359763,1), (130977000,949800777616,0)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (79402268570625, 3867710021866, [
  (3402000,45115641746866,1), (14125775,71783925164888,1), (23814000,54396426384991,1), (27216000,16242089539366,1), (31135775,1662441232388,0), (32319000,78113987126866,1),
  (36238775,75908718337388,1), (51030000,66770805902491,0), (60052775,25380001974263,0), (61236000,31710063936241,1), (62937000,52334029798741,0), (63454775,74877520044263,1),
  (66856775,44972769543638,1), (71959775,39816778078013,1), (79947000,20366882711866,1), (83349000,61614814436866,0), (85567775,79002313216763,0), (86751000,23460477591241,0),
  (90670775,73846321751138,1), (95773775,68690330285513,1), (103761000,70895599074991,0), (107163000,32741262229366,1), (107680775,3724837818638,1), (108864000,53365228091866,1),
  (121288775,42910372957388,0), (122989775,67659131992388,1), (126391775,37754381491763,0), (130977000,3867710021866,0)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (79402268570625, 4730861185741, [
  (2218775,37326625162763,1), (4600175,40213980383513,1), (5103000,66602758773241,1), (5620775,7421874662138,1), (8845200,64334122528366,1), (10546200,5555819820241,0),
  (10723775,2265883196513,1), (12247200,26179785682741,1), (13948200,46803751545241,1), (18208175,79399515522263,0), (23814000,55259577548866,0), (24331775,41451418335263,0),
  (27216000,17105240703241,1), (27556200,52990941303991,0), (29434775,36295426869638,0), (30618000,58353172428241,0), (31816175,39182782090388,0), (34360200,56084536183366,1),
  (36061200,76708502045866,0), (37762200,17930199337741,0), (37939775,1234684903388,1), (56473200,6587018113366,1), (59875200,47834949838366,0), (61576200,68458915700866,0),
  (65155775,203486610263,0), (83349000,62477965600741,0), (83689200,18961397630866,1), (87091200,60209329355866,1), (89650175,7215635003513,1), (92371775,78574556887763,1),
  (95773775,48669806387138,0), (97474775,73418565422138,0), (100876775,43513814921513,0), (112266000,16074042410116,1), (116008200,13805406165241,1), (117886775,52794599559638,0),
  (119587775,77543358594638,1), (125371175,50525963314763,1), (127072175,75274722349763,0), (128092775,42482616628388,0), (130474175,45369971849138,0), (130977000,4730861185741,0)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (79402268570625, 5250279585241, [
  (23814000,55778995948366,1), (25515000,76402961810866,0), (27216000,17624659102741,1), (29094575,16206156418388,0), (39300575,5894173487138,0), (47805575,50235700091513,0),
  (52731000,9375072757741,0), (73143000,18655857395866,0), (75021575,49204501798388,0), (76545000,59903789120866,0), (88629575,8987768366513,1), (92031575,58485286436513,0),
  (98658000,10406271050866,1), (100359000,31030236913366,0), (107163000,34123831792741,0), (110742575,13112561539013,0), (115845575,7956570073388,0), (119247575,57454088143388,0),
  (122472000,60934987413991,0), (124350575,52298096677763,0), (127752575,22393346177138,1), (130977000,5250279585241,0)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (79402268570625, 6243285348991, [
  (1878575,49013539151513,0), (3579575,73762298186513,1), (6981575,43857547685888,0), (15486575,8796805719638,0), (19568975,36432919975388,1), (23814000,56772001712116,1),
  (26875800,62134232836366,1), (27216000,18617664866491,1), (28917000,39241630728991,0), (33176975,75618455114138,0), (45586800,50791051611991,0), (51207575,52107134030888,1),
  (52731000,10368078521491,1), (59535000,13461673400866,0), (61413575,41795151099638,0), (66516575,36639159634013,0), (75021575,1578417667763,1), (76545000,60896794884616,1),
  (79606800,66259026008866,1), (97134575,5703210840263,1), (98317800,54915844784491,0), (100359000,32023242677116,1), (104618975,3434574595388,1), (107163000,35116837556491,0),
  (110565000,76364769281491,1), (110742575,44888745979013,0), (112266000,17586466573366,0), (113123975,47776101199763,1), (120948575,34576763047763,1), (126731975,7559367767888,0),
  (127234800,8511921593866,0), (130977000,6243285348991,0)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (79402268570625, 7648770429991, [
  (517775,74190054515513,1), (14125775,33973321083638,0), (30618000,61271081672491,1), (34020000,23116744826866,0), (41341775,32942122790513,1), (47628000,29303934585616,1),
  (49846775,77283649394888,0), (54432000,32397529464991,1), (56133000,53021495327491,1), (59535000,14867158481866,0), (68557775,31910924497388,1), (71959775,2006173996763,0),
  (73660775,26754933031763,0), (79947000,24147943119991,1), (81648000,44771908982491,1), (95773775,30879726204263,1), (100876775,25723734738638,0), (102060000,54052693620616,0),
  (104278775,75221252808638,1), (107163000,36522322637491,0), (112783775,40160510842388,1), (121288775,5099768876138,1), (129276000,66427073138116,1), (130977000,7648770429991,0)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (79402268570625, 9718805522116, [
  (5280575,50923165620263,0), (8682575,21018415119638,1), (13785575,15862423654013,1), (20412000,18999590160241,0), (23814000,60247521885241,0), (28917000,42717150902116,1),
  (32496575,49891967327138,0), (35898575,19987216826513,0), (47628000,31373969677741,0), (49506575,59172751965263,0), (56133000,55091530419616,1), (63114575,18956018533388,1),
  (73320575,8644035602138,1), (79947000,26217978212116,0), (81648000,46841944074616,1), (86928575,47829570740888,0), (100359000,35498762850241,0), (100536575,7612837309013,1),
  (103938575,57110355379013,1), (105462000,17968391867116,0), (107163000,38592357729616,0), (109041575,51954363913388,0), (125874000,27249176505241,0), (127575000,47873142367741,1),
  (127752575,6581639015888,0), (130977000,9718805522116,0)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (79402268570625, 18312124631491, [
  (32496575,7269104544638,1), (83349000,76059229046491,1), (103938575,14487492596513,0), (130977000,18312124631491,0)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (79402268570625, 23804210355616, [
  (9022775,287510174888,1), (22113000,53708960856241,0), (22630775,39473045313638,1), (23814000,74332926718741,1), (32836775,29161062382388,0), (46444775,68346597521138,1),
  (47628000,45459374511241,0), (49846775,38441847020513,1), (52731000,27929003528116,0), (54432000,48552969390616,0), (73143000,37209788166241,0), (73660775,67315399228013,1),
  (81648000,60927348908116,0), (82165775,32254657261763,1), (95773775,71440192400513,0), (102060000,70208133546241,1), (104278775,36379450434263,1), (105462000,32053796700616,1),
  (107163000,52677762563116,0), (108864000,73301728425616,1), (109381775,31223458968638,0), (114484775,26067467503013,1), (117886775,75564985573013,0), (125874000,41334581338741,1),
  (126391775,40504243606763,1), (130977000,23804210355616,0)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (126109485376875, 58804071262, [
  (7314300,107412612257887,0), (11574275,59337536822441,1), (34537775,31495182908066,1), (37089275,112474578279941,1), (42865200,1587403894012,1), (50357075,104795183932316,1),
  (57501275,3652828993691,1), (58174200,56180254706512,0), (60052775,84632224365566,0), (73483200,110773105519012,1), (81137700,11960045548387,1), (83016275,56789870451191,1),
  (91854000,75396938192512,1), (92194200,121449040789012,0), (96284075,49110476103566,1), (103428275,74077606541816,0), (106822800,83937686408512,1), (107163000,3880303628137,1),
  (114477300,111234111814762,1), (114817500,31176729034387,0), (130126500,85769579846887,1), (130466700,5712197066512,0), (137440800,67013902656637,1), (138121200,33008622472762,0),
  (142211075,119535253651691,0), (145095300,94310328062887,0), (165174575,91692899737316,0), (174870275,71529940170566,1), (180646200,114594605075887,1), (181504175,4635500308316,0),
  (188300700,15781545105262,0), (197833775,43687586256191,1), (211101575,36008191908566,0), (211264200,97670821324012,1), (218918700,124967246730262,0), (222320700,81050331187762,1),
  (229635000,62294653997512,1), (229975200,108346756594012,1), (244603800,70835402213512,1), (245284200,36830122029637,1), (250394675,47217923942066,0), (267567300,26615193055387,0),
  (275562000,99963721058137,1), (296321675,117642701490191,1), (298185300,9691409303512,0), (319285175,89800347575816,0), (335614775,2742948146816,0), (356026775,20030684237441,1),
  (358578275,101010079609316,0), (367756200,95244472399012,0), (371846075,93330685261691,0), (372008700,40348327970887,1), (378990275,118297815699941,0), (381541775,73167725694941,0),
  (383065200,23727837834637,1), (388175675,6273285832691,0), (390039300,85029543424762,0), (390379500,4972160644387,0), (394809575,65488331347316,1), (397693800,112325968831012,0),
  (404505275,45325371780566,0), (405348300,13512908860387,1), (411139175,104540417295191,0), (413343000,86861436863137,1), (417773075,37645977432941,1), (424917275,62613107871191,1),
  (427468775,17483017866191,0), (440736575,9803623518566,1), (448553700,61093611279637,0), (456208200,88390036685887,0), (470844275,6928400042441,1), (473395775,87907795414316,0),
  (486663575,80228401066691,0), (493807775,105195531504941,0), (502993175,119280487014566,1), (504856800,116147468387887,0), (512511300,17334408417262,0), (519322775,32223087585566,1),
  (528500700,37921979045887,1), (532590575,24543693237941,1), (539734775,49510823676191,0), (551124000,73759152668137,0), (558438300,55003475477887,1), (578517575,94968470786066,1),
  (601481075,67126116871691,0), (609298200,3771117926512,1), (635323500,121800861383137,1), (639916200,112956819551512,1), (640774175,78335848905191,0), (642978000,22987801412512,1),
  (654552275,36408539481191,0), (665601300,58824975034762,0), (673255800,86121400441012,0), (680067275,89545580938691,0), (693335075,81866186591066,0), (709664675,120918272538941,0),
  (731770200,62185468295887,1), (746406275,51148609200566,1), (755591675,65233564710191,0), (773444700,28641194407762,0), (778555175,37391210795816,1), (780418800,89942899997887,0),
  (781099200,55937619814012,0), (785189075,96606256310441,1), (788073300,117239325404137,0), (792333275,121573386748691,0), (795727800,18426265433512,1), (801518675,9548856881441,0),
  (803722500,91774793436262,0), (811377000,119071218842512,1), (815296775,93731032834316,1), (817848275,48600942829316,0), (826345800,1502481681637,0), (846587700,93303393259012,0),
  (854242200,120599818665262,0), (861223775,38046325005566,1), (877205700,76379609507137,0), (884860200,103676034913387,1), (892514700,4862974942762,1), (900006575,83503972115441,1),
  (907150775,108471102553691,0), (909702275,63341012548691,1), (922970075,55661618201066,0), (930114275,80628748639316,1), (933508800,5323981238512,0), (941163300,32620406644762,0),
  (941843700,124724611837762,0), (948817800,59916832051012,1), (949158000,105968934647512,1), (956472300,87213257457262,0), (962263175,66871350234566,0), (964467000,34452300083137,1),
  (971781300,15696622892887,1), (991860575,98244041834816,1), (1001556275,78081082268066,0), (1007332200,35980899905887,0), (1008190175,11186642405816,1), (1014986700,63277325312137,0),
  (1022641200,90573750718387,1), (1037950200,19057116154012,0), (1045604700,46353541560262,1), (1049006700,2436626017762,0), (1054117175,81611419953941,0), (1056661200,29733051424012,1),
  (1060751075,14716980091691,1), (1067895275,39684110529941,0), (1071289800,118331182420387,1), (1078944300,19518122449762,0), (1083714575,112984111554191,0), (1093410275,92821151987441,0),
  (1094593500,120163075858762,1), (1094933700,40105693078387,0), (1100044175,25926712125191,1), (1106678075,85141757639816,1), (1109562300,2594338697887,1), (1113822275,110108888078066,1),
  (1116373775,64978798073066,1), (1136785775,82266534163691,1), (1139337275,37136444158691,1), (1145113200,22878615710887,1), (1145971175,96351489673316,0), (1152767700,50175041117137,0),
  (1159749275,54424180249316,1), (1175568575,1614695896691,1), (1175731200,5954831959012,0), (1179133200,88147401793387,0), (1182712775,26581826334941,1), (1185264275,107561221706816,0),
  (1186107300,23339622006637,0), (1186787700,115443827199637,1), (1194102000,96688150009387,0), (1198532075,99881827359191,1), (1209751200,71223618041512,0), (1217065500,52467940851262,1),
  (1221495575,72039473444816,1), (1228639775,97006603883066,1), (1231191275,51876513878066,1), (1232034300,61008689067262,1), (1239688800,88305114473512,0), (1244459075,44197119530441,1),
  (1251603275,69164249968691,1), (1260788675,83249205478316,1), (1282894200,9776331515887,0), (1283752175,55406851563941,1), (1290386075,114621897078566,1), (1297530275,13479542139941,1),
  (1305857700,91665607734637,0), (1313349575,86779543164191,1), (1313512200,118962033140887,1), (1316574000,28993015001887,0), (1323045275,66616583597441,0), (1332223200,3528483034012,1),
  (1336313075,58937189249816,1), (1339877700,30824908440262,0), (1354506300,119423039436637,1), (1355186700,85417759252762,0), (1362160800,20609979466012,0), (1369815300,47906404872262,1),
  (1377810000,121254932875012,0), (1382240075,3252481421066,0), (1389384275,28219611859316,1), (1398569675,42304567368941,0), (1414899275,81356653316816,0), (1420675200,122783532697762,1),
  (1421533175,14462213454566,1), (1428167075,73677258969191,1), (1454355000,15890730806887,1), (1458274775,70802035493066,0), (1462349700,89239258809637,1), (1477318500,97780007025637,1),
  (1481238275,42959681578691,0), (1484973000,125076432431887,0), (1492967700,72315475057762,1), (1497057575,116259682602941,1), (1504201775,15117327664316,1), (1506753275,96096723036191,0),
  (1507596300,34804120677262,0), (1520021075,88417328688566,0), (1522905300,89396971489762,0), (1527838200,495546877762,1), (1529716775,68254369121816,1), (1535492700,27791972284012,1),
  (1550128775,85542105212441,0), (1565948075,32732620859816,1), (1573092275,57699751298066,1), (1582277675,71784706807691,1), (1584821700,21544123802137,0), (1588911575,4890266945441,1),
  (1591795800,82845829392262,1), (1596055775,29857397383691,0), (1599450300,110142254798512,0), (1599790500,30084872018137,0), (1607445000,57381297424387,0), (1611875075,103157398407941,1),
  (1614759300,38625620234137,0), (1619019275,2015043469316,0), (1623094200,31916765456512,1), (1628204675,16099998978941,1), (1630748700,59213190862762,1), (1651168175,114367130441441,0),
  (1664946275,72439821017441,1), (1665619200,113502748059637,1), (1680928200,41986113495262,1), (1688582700,69282538901512,0), (1696237200,96578964307762,0), (1710873275,16755113188691,1),
  (1713424775,97734508560566,0), (1720058675,30840068698316,0), (1726692575,90055114212941,0), (1737571500,16982587823137,1), (1765985675,101264846246441,0), (1768189500,58804071262,1)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (126109485376875, 257428296017, [
  (3402000,107138098442267,1), (12424775,120225898843906,1), (35388275,2305341088906,1), (49329000,36713320894142,1), (58862075,44305440980656,1), (61236000,32467210275392,0),
  (70088675,31494318656656,0), (76545000,8992284426017,0), (79947000,115872954572267,0), (93052175,39683246278531,1), (102237575,17736920251906,0), (110565000,68923102873517,1),
  (125874000,45448177024142,0), (127242275,35061051576406,1), (138979175,56061101522281,0), (148164575,34114775495656,0), (150205775,43249979198281,0), (150716075,77061151468156,1),
  (156492000,124607810702267,0), (171128075,42303703117531,1), (183708000,96886774234142,0), (187110000,77657959003517,0), (196132775,59627834442031,1), (199017000,73411848384767,1),
  (202419000,54183033154142,0), (219096275,67816762063906,1), (229635000,26461996686017,0), (230833175,88816812009781,0), (248346000,109867740982892,1), (253796675,97005739631656,1),
  (260253000,105621630364142,0), (276760175,105194667253531,0), (278964000,62917889284142,1), (287986775,92383544929531,0), (290020500,95006353817267,0), (290871000,58671778665392,1),
  (308909075,91437268848781,1), (310950275,100572472551406,1), (311460575,8274159444406,0), (322687175,121572522497281,1), (324891000,118602597112892,1), (333913775,108761400173281,0),
  (334424075,16463087066281,0), (352107000,90881560644767,0), (368614175,11840892364156,1), (370818000,48177819564767,1), (382725000,43931708946017,0), (398034000,20456783096642,1),
  (401436000,1227967866017,1), (403314575,41029869931906,1), (412492500,33316432399142,1), (423726575,6272421581281,1), (425767775,15407625283906,0), (426278075,49218797553781,0),
  (447363000,56912675694767,0), (469653575,22650276825031,0), (471694775,31785480527656,1), (472205075,65596652797531,1), (489888000,5716713377267,1), (493290000,112597383523517,1),
  (494658275,39974408149531,1), (504346500,18576362679767,0), (508599000,89122457674142,1), (529358675,69163385717281,1), (539217000,42172605975392,1), (550273500,74261070508517,0),
  (551124000,37926495356642,0), (554526000,18697680126017,0), (561507575,55405987312531,0), (563548775,64541191015156,1), (564059075,98352363285031,0), (566433000,14451569507267,0),
  (569835000,121332239653517,0), (581742000,117086129034767,1), (584471075,63594914934406,1), (586512275,72730118637031,0), (596200500,3836292960392,1), (597051000,93611203185392,0),
  (598249175,93730168582906,0), (600453000,74382387954767,1), (607434575,71783842556281,0), (611509500,106470852487892,0), (630398075,79972770178156,0), (632439275,89107973880781,1),
  (642978000,23186425637267,0), (646380000,3957610406642,1), (655402775,97296901502656,1), (661689000,106592169934142,1), (673596000,102346059315392,0), (676325075,96350625421906,1),
  (701840075,21376443639406,1), (703363500,91730782768517,0), (707616000,36167392386017,1), (715270500,87484672149767,1), (722925000,12692466536642,1), (733981500,44780931069767,0),
  (736030175,16754248937281,0), (745215575,120917408287531,0), (747256775,3943126613281,0), (747767075,37754298883156,0), (753543000,91852100214767,1), (758993675,24943176559156,0),
  (768179075,2996850532531,1), (768852000,68377174365392,0), (770730575,45943226505031,0), (793183775,20320981857031,0), (793694075,54132154126906,0), (799470000,21427322666642,0),
  (826686000,119815771575392,0), (827884175,49509959424781,0), (837069575,27563633398156,0), (839110775,36698837100781,0), (839621075,70510009370656,1), (841144500,6565935501017,0),
  (841995000,96340845726017,0), (850847675,57698887046656,0), (853051500,2319824882267,1), (871762500,85725569179142,1), (872613000,49390994027267,1), (876015000,30162178796642,0),
  (891324000,6687252947267,1), (905960075,52130416263781,0), (908001275,61265619966406,0), (919738175,82265669912281,0), (928923575,60319343885656,0), (930964775,69454547588281,0),
  (931475075,103265719858156,0), (933849000,81600776006642,1), (942701675,90454597534156,1), (951887075,68508271507531,1), (964467000,34650924307892,0), (967869000,15422109077267,1),
  (974850575,76697199129406,0), (976891775,85832402832031,0), (983178000,118056668604767,0), (988628675,106832452777906,0), (990832500,43264462991642,1), (994234500,24035647761017,0),
  (1006141500,19789537142267,1), (1036759500,98949170820392,1), (1041012000,43385780437892,1), (1066704575,109452909616906,0), (1068745775,118588113319531,1), (1069256075,26289800212531,0),
  (1075032000,103316598885392,1), (1082686500,28524393272267,0), (1089668075,117641837238781,0), (1091709275,667555564531,0), (1102248000,75595562417267,1), (1112631575,125830764860656,0),
  (1115183075,42667655456281,1), (1116706500,88455211719767,0), (1120959000,32891821337267,1), (1126409675,29856533132281,1), (1132866000,28645710718517,0), (1135595075,7910207105656,1),
  (1137636275,17045410808281,0), (1138146575,50856583078156,0), (1160599775,25234338430156,0), (1162633500,18030434171642,0), (1163484000,107805344396642,0), (1172336675,46234388376031,1),
  (1174540500,13784323552892,0), (1182195000,65101603316642,0), (1183563275,33423266052031,1), (1186447500,9538212934142,0), (1193251500,97190067849767,0), (1201756500,112172772461642,1),
  (1206526775,41612193673906,1), (1207037075,75423365943781,1), (1212813000,18151751617892,0), (1227449075,40665917593156,0), (1229490275,49801121295781,1), (1241227175,70801171241656,0),
  (1243431000,97311385296017,1), (1251085500,22519179682892,0), (1273376075,57043772836906,1), (1275417275,66178976539531,1), (1275927575,99990148809406,1), (1285105500,82449998130392,1),
  (1296339575,65232700458781,1), (1297012500,78203887511642,1), (1298891075,108179076431281,0), (1324228500,50482851043517,0), (1327630500,31254035812892,1), (1333081175,103556881729156,1),
  (1344818075,124556931675031,0), (1346341500,114659780109767,0), (1358248500,110413669491017,0), (1365230075,89799483324406,0), (1365903000,35621463877892,1), (1367271275,98934687027031,1),
  (1367781575,6636373920031,0), (1370155500,106167558872267,1), (1376959500,67709928411017,0), (1390234775,107123614648906,0), (1390745075,14825301541906,1), (1404175500,39988891942892,0),
  (1411157075,106177338568156,0), (1411830000,91306171706642,0), (1434120575,114366266190031,0), (1436161775,123501469892656,0), (1438195500,99919710390392,0), (1442448000,44356320007892,0),
  (1459125275,5580912137656,0), (1465411500,72198673922267,1), (1477318500,67952563303517,0), (1480047575,4634636056906,1), (1484122500,29494932842267,0), (1493825675,34769889705406,1),
  (1496029500,25248822223517,1), (1507936500,21002711604767,1), (1511338500,1773896374142,1), (1514740500,108654566520392,1), (1525974575,21012491300656,0), (1560667500,38229788972267,0),
  (1571901575,37390346544406,1), (1572574500,33983678353517,0), (1575976500,14754863122892,1), (1584481500,29737567734767,1), (1585679675,67525600192906,1), (1594865075,45579274166281,1),
  (1606594500,93914496801017,0), (1615099500,108897201412892,1), (1630408500,85422275563517,0), (1631606675,83903455436656,0), (1633810500,66193460332892,0), (1637212500,46964645102267,0),
  (1640792075,61957129410031,1), (1642833275,71092333112656,1), (1643343575,104903505382531,1), (1645717500,61947349714142,0), (1664428500,19243608634142,1), (1666307075,113092433004406,0),
  (1676335500,14997498015392,1), (1679737500,121878168161642,0), (1691644500,117632057542892,1), (1698448500,79174427081642,1), (1709682575,86523912275656,0), (1723460675,116659165924156,1),
  (1725664500,51453390613517,0), (1732646075,94712839897531,0), (1746424175,124848093546031,1), (1757650775,112036971222031,1), (1758161075,19738658115031,0), (1759684500,111384209061017,1),
  (1768189500,257428296017,1)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (126109485376875, 300296693629, [
  (3572100,102461718180754,0), (4430075,64124059714772,0), (7144200,78513654291004,0), (13785575,44773927037897,1), (19739075,112711696937897,1), (35721000,13038628549879,0),
  (36749075,54600640184147,0), (58684500,21227556171754,1), (88629575,16082350999772,1), (91854000,33056007181129,1), (93222275,43269590704397,0), (95426100,9107943291379,1),
  (98998200,111269364778504,0), (127575000,45794339037379,1), (142040975,70699465301522,1), (144925200,1537734645379,1), (166875575,26212357761647,0), (173502000,62172194281129,1),
  (174530075,113560919061647,0), (180483575,55389203584772,1), (190852200,17915589889129,0), (196465500,70361121903004,0), (203276975,12831043440272,1), (218585975,61418680663397,0),
  (218756075,113803553954147,0), (223348775,14881308281897,1), (234065075,36281705800397,1), (242392500,86738977146754,1), (249374075,84869343023522,1), (252598500,90378500534254,1),
  (253966775,112056582728147,1), (256170600,66430436644504,0), (259742700,42482372754754,0), (266384075,26758286269772,0), (275562000,98567428156129,0), (282706200,50671300376629,1),
  (288319500,103116832390504,0), (299893775,5600523643772,0), (302785475,13376971948397,0), (302955575,65761845239147,0), (307548275,92949084943772,0), (310439975,100725533248397,1),
  (310610075,27000921162272,1), (328633200,67049155620379,1), (334246500,119494687634254,0), (342929075,17477501631647,1), (344452500,123134211021754,1), (348024600,99186147132004,1),
  (356366975,120378959540897,1), (357210000,1574129879254,1), (367416000,5213653266754,1), (371846075,95241984677897,0), (379330475,4096187310272,0), (393951600,115564002375754,0),
  (403137000,17951985123004,1), (413343000,21591508510504,1), (420487200,99804866107879,0), (443450700,107993793729754,0), (452983775,113148439744397,0), (460638275,74387515667522,1),
  (463529975,82163963972147,0), (463700075,8439351886022,1), (471354575,95787913186022,1), (472027500,42518767988629,1), (473055575,115198704586022,0), (475947275,122975152890647,1),
  (480710075,76437780509147,0), (485805600,22210227486379,0), (488364575,37676856432272,1), (489377700,124371648973504,1), (494991000,50707695610504,0), (503673575,86264493655397,0),
  (505197000,54347218998004,1), (508769100,30399155108254,0), (509456975,101817390264647,1), (512341200,6451091218504,0), (529528775,103867655106272,0), (532590575,37919491324772,1),
  (535304700,14640018840379,0), (537183275,65106731029397,1), (540245075,125268052624772,0), (558268200,22828946462254,1), (581231700,31017874084129,1), (593656475,53775681549647,1),
  (600623100,63154865595754,1), (606073775,94586870468147,0), (621382775,17065022314397,1), (623586600,71343793217629,0), (624274475,24841470619022,1), (627158700,47395729327879,0),
  (632099075,38465419832897,0), (632772000,99841261341754,1), (633800075,57876211232897,1), (642978000,103480784729254,1), (669513600,87721648461379,0), (670201475,44494896911522,1),
  (677855975,5733972834647,1), (678699000,116219116585504,0), (688905000,119858639973004,0), (693335075,106706483348522,0), (700819475,15560685980897,0), (700989575,67945559271647,0),
  (701662500,124408044207379,0), (705582275,95132798976272,0), (711868500,1938082218004,1), (716298575,116533196494772,1), (719012700,80151439815379,0), (734832000,10127009839879,0),
  (741976200,88340367437254,0), (761367600,120477358948879,0), (766818275,37264377115022,1), (774472775,124612938415022,0), (779235575,78075566033522,0), (780759000,26504865083629,0),
  (784331100,2556801193879,0), (785189075,19903850556647,1), (787903200,104718222681004,0), (802199075,87902279179772,1), (807294600,10745728815754,0), (810866700,112907150302879,1),
  (823291475,25933327635272,1), (838770575,796352772272,1), (839443500,47432124561754,0), (846254975,35760040781522,0), (853221600,27123584059504,1), (858672275,76571229700022,1),
  (861734075,10623065918522,1), (872613000,59260575571129,0), (899148600,43501439303254,1), (915145475,65240180220272,0), (939980075,20753072680397,1), (942871775,28529520985022,0),
  (954261000,88376762671129,1), (955289075,69340709903522,0), (984035975,94720319659022,1), (991690475,55959395582147,1), (991860575,108344268872897,0), (994574700,52309085901004,1),
  (999344975,17198471505272,1), (1000188000,104754617914879,0), (1010394000,108394141302379,0), (1011762275,58009660423772,0), (1019416775,19248736346897,1), (1022478575,79410057942272,0),
  (1056321000,124771996546129,0), (1059893100,100823932656379,1), (1060580975,85439535020897,0), (1075889975,7917686867147,1), (1076060075,60302560157897,1), (1079284500,6851438791129,1),
  (1080652775,87489799862522,0), (1092042000,11400843025504,0), (1100724575,89540064704147,1), (1109392200,93253724010379,1), (1115005500,19589770647379,1), (1116033575,12018216550397,0),
  (1128783600,125390715522004,0), (1129471475,114919674459647,1), (1132355700,101442651632254,0), (1137125975,76158750382772,0), (1137969000,27778698269254,1), (1144780475,37397826305897,0),
  (1144950575,89782699596647,1), (1148175000,31418221656754,0), (1152434975,124746387605897,0), (1152605075,51021775519772,1), (1155319200,109631579254129,0), (1160259575,12260851442897,0),
  (1160932500,35967625891129,0), (1169615075,119020204142897,0), (1172506775,687167070647,1), (1206859500,52345481134879,1), (1213670975,66877965744647,1), (1217065500,55985004522379,1),
  (1236804575,2980066804772,1), (1240029000,64173932144254,0), (1247173200,16277804364754,0), (1266564600,48414795876379,0), (1270136700,24466731986629,0), (1275750000,76912264000504,1),
  (1282561475,96358105183397,0), (1285956000,80551787388004,0), (1289528100,56603723498254,0), (1297870475,18836257029647,1), (1298713500,85101191622379,1), (1305524975,106184818329647,0),
  (1308919500,88740715009879,1), (1313179475,67423894252772,1), (1313349575,119808767543522,1), (1316063700,40844587230379,1), (1322705075,100458634866647,0), (1330359575,61697710789772,1),
  (1331883000,96929642631754,0), (1333251275,69474159094397,1), (1339027200,49033514852254,0), (1358418600,81170506363879,1), (1367604000,109667974488004,0), (1379178275,89127585386897,0),
  (1381382100,89359433985754,0), (1382069975,96904033691522,1), (1402141775,98954298533147,1), (1407917700,73600297717879,0), (1430881200,81789225339754,0), (1436494500,8125271976754,0),
  (1443305975,39035611830272,1), (1450272600,113926216851379,0), (1450960475,274687753397,1), (1453844700,89978152961629,0), (1459458000,16314199598629,0), (1466439575,101247198267272,1),
  (1473236100,122115144473254,0), (1474094075,62486274190397,1), (1482421500,24503127220504,1), (1483449575,43136141513522,0), (1491104075,4375217436647,0), (1505385000,32692054842379,1),
  (1519163100,12383514340129,0), (1535330075,4617852329147,0), (1539922775,31805092033772,1), (1542814475,39581540338397,0), (1545698700,122733863449129,0), (1547577275,119153653333772,1),
  (1552340075,72616280952272,0), (1558293575,14444565475397,0), (1575303575,82442994098522,1), (1584481500,60898361095504,1), (1591625700,13002233316004,0), (1596395975,20474042554022,0),
  (1597239000,65447765329879,0), (1607445000,69087288717379,0), (1611875075,121446553067897,0), (1614589200,21191160937879,1), (1620202500,73636692951754,0), (1627184075,43924704914147,1),
  (1628885075,63335496314147,0), (1643166000,81825620573629,0), (1644194075,111923133537272,1), (1656944100,61517080071379,0), (1665286475,49954181992772,0), (1666129500,90014548195504,1),
  (1683479700,45757943803504,1), (1696074575,73404844352897,1), (1699299000,101842999204879,1), (1700667275,100592084057522,1), (1702871100,77894935315129,1), (1706443200,53946871425379,0),
  (1752370200,70324726669129,0), (1757140475,89261034577772,0), (1757310575,15536422491647,1), (1757983500,122770258683004,0), (1764794975,50500110500897,1), (1768189500,300296693629,0)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (2143861251406875, 1, [
  (6981575,1509337112145818,0), (22290575,683347279352693,1), (43042775,1516967979514943,0), (43723175,384506014005068,1), (73660775,2008849565335568,0), (83526575,1667110450993943,0),
  (136257575,727688805957068,1), (221307575,664785710076443,0), (318604775,1656179749086818,0), (319285175,523717783576943,1), (343779575,488450801952068,0), (381201575,375018989708318,0),
  (410458775,987963255141818,1), (558105575,1787760651289568,1), (564909575,1182447253225193,1), (594847175,662929553148818,1), (624784775,143411853072443,0), (625465175,1154811138969443,1),
  (649959575,1119544157344568,0), (656763575,514230759280193,0), (686020775,1127175024713693,1), (686701175,2138574310610693,0), (741813575,451327663399568,1), (748617575,1989875516742068,1),
  (778555175,1470357816665693,0), (779235575,337895851155818,0), (839110775,1442721702409943,0), (894903575,766874341095818,1), (900346775,282623622644318,1), (930964775,774505208464943,0),
  (956139575,1750637512737068,1), (961582775,1266386794285568,0), (962263175,133924828775693,0), (962943575,1145324114672693,0), (986757575,98657847150818,1), (1022818775,106288714519943,1),
  (1024179575,2129087286313943,1), (1053436775,598170300340568,1), (1115353175,449471506471943,0), (1206526775,913716978036818,1), (1207207175,1925116263933818,0), (1231701575,1889849282308943,0),
  (1238505575,1284535884244568,0), (1268443175,765018184168193,0), (1292937575,729751202543318,0), (1299741575,124437804478943,0), (1328998775,737382069912443,0), (1329679175,1748781355809443,0),
  (1359616775,1229263655733068,1), (1384791575,61534708598318,0), (1537881575,377081386294568,0), (1544005175,904229953740068,1), (1544685575,1915629239637068,0), (1573942775,384712253663693,0),
  (1604560775,876593839484318,0), (1605241175,1887993125381318,0), (1629735575,1852726143756443,1), (1665796775,1860357011125568,0), (1727032775,700258931359943,0), (1788268775,1684022103001193,1),
  (1789629575,1562959423388318,1), (1813443575,516293155866443,1), (1844061575,1008174741687068,0), (1874679575,1500056327507693,1), (1880803175,2027204894953193,1), (1881483575,894742929443318,0),
  (1910740775,1507687194876818,0), (1935915575,339958247742068,1), (1942039175,867106815187568,0), (1942719575,1878506101084568,1), (1971976775,347589115111193,1), (2002594775,839470700931818,1),
  (2027769575,1815603005203943,0), (2058387575,163623339617693,1), (2064511175,690771907063193,0), (2126427575,542073113194568,0), (2150241575,1639268097079568,1), (2180859575,2131149682900193,1),
  (2186302775,1646898964448693,1), (2242095575,971051603134568,1), (2248219175,1498200170580068,0), (2248899575,365738205070193,1), (2272713575,1462933188955193,1), (2308774775,1470564056324318,0),
  (2310135575,1349501376711443,1), (2333949575,302835109189568,1), (2339392775,1962445642144943,1), (2370010775,310465976558693,0), (2400628775,802347562379318,0), (2432607575,1173166468587068,1),
  (2462545175,653648768510693,1), (2487039575,618381786885818,0), (2492482775,134131068434318,0), (2517657575,1110263372706443,0), (2523781175,1637411940151943,0), (2524461575,504949974642068,1),
  (2553718775,1117894240075568,1), (2554399175,2129293525972568,0), (2585697575,1488713146283318,0), (2646253175,1461077032027568,1), (2670747575,1425810050402693,0), (2677551575,820496652338318,1),
  (2701365575,1917691636223318,0), (2708169575,1312378238158943,0), (2769405575,152280158393318,0), (2830641575,1136043330034568,1), (2859898775,1748987595468068,1), (2885073575,581258648333318,1),
  (2890516775,97007929881818,0), (2891197175,1108407215778818,1), (2951752775,1080771101523068,0), (2953113575,959708421910193,0), (2976927575,2056903405795193,1), (3074224775,904436193398693,1),
  (3075585575,783373513785818,0), (3099399575,1880568497670818,1), (3135460775,1888199365039943,0), (3136141175,755737399530068,0), (3160635575,720470417905193,1), (3166759175,1247618985350693,1),
  (3221871575,1704233589546443,1), (3227995175,87520905585068,1), (3258613175,579402491405693,0), (3288550775,59884791329318,0), (3289231175,1071284077226318,0), (3411022775,2027411134611818,0),
  (3466815575,1351563773297693,0), (3472258775,867313054846193,0), (3533494775,1851076226487443,0), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (2143861251406875, 10978150508126, [
  (30618000,502859736328751,0), (42525000,575043616847501,0), (42865200,699612370657001,1), (43205400,824181124466501,0), (55630175,1733953254155068,1), (98835575,743796653096443,1),
  (104441400,1807944296107751,1), (117206375,1183705844943568,1), (134379000,2050688374309376,1), (134719200,31395876712001,1), (165677400,647846216342126,0), (175380575,1504820993422693,1),
  (178102175,378958696988818,1), (178442375,506208566360443,0), (183708000,818406414025001,1), (194091575,2071980054641443,1), (195955200,1015159048353251,0), (214326000,1310287999845626,1),
  (226233000,1382471880364376,1), (239338175,1845322669812568,1), (240018575,2099822408555818,1), (256851000,1874353466185001,0), (257191200,1998922219994501,0), (282543575,855166068753943,0),
  (288149400,471511308217751,0), (297852575,149826436256443,1), (300574175,1167825391229443,1), (300914375,1295075260601068,1), (316223375,589735628103568,1), (349385400,1455274479859001,0),
  (380003400,1947156065679626,0), (398034000,2117716263362501,1), (420324575,938693130497068,0), (423046175,1956692085470068,1), (438695375,1378602322344193,1), (439035575,1505852191715818,1),
  (440559000,537920478295001,1), (471517200,1154370817925126,0), (484282175,1279194806886943,0), (484622375,1406444676258568,1), (489888000,1449499769417501,0), (499931375,701105043761068,0),
  (501795000,1521683649936251,1), (532753200,2138133989566376,0), (560827175,2040219147213193,0), (561507575,150857634549568,0), (563711400,610723077789626,0), (588723575,1755402178652068,1),
  (607434575,178699988463943,0), (612360000,1273164861293126,0), (622063175,1362721868630068,0), (673596000,113066781527501,0), (683639375,812474459418568,0), (686183400,434388169665251,0),
  (716121000,677132247866876,1), (716801400,926269755485876,1), (734832000,1096829953168751,1), (744535175,7727311463818,0), (747419400,1418151341306501,1), (772431575,1866771594309568,0),
  (777357000,1660895419508126,0), (778037400,1910032927127126,1), (790462175,35569665378193,0), (791142575,290069404121443,0), (806451575,1728591023030818,0), (808315200,133484507731376,0),
  (852038375,1629183507573568,1), (869551200,1117247679372626,1), (869891400,1241816433182126,0), (910212575,1950298656052693,0), (931127400,81718353416501,0), (974850575,401438819778943,1),
  (979776000,744160136920001,0), (989479175,1585460699945068,0), (990159575,1839960438688318,0), (992023200,940912771248251,0), (1022301000,1308225603259376,0), (1035406175,1613303053859443,0),
  (1036086575,1867802792602693,1), (1056321000,901933475768126,1), (1063302575,1328486085298318,0), (1071630000,75943642975001,1), (1093920575,2061668071710193,1), (1096642175,935805775276318,0),
  (1111951175,230466142778818,1), (1112631575,484965881522068,1), (1132866000,1059706814616251,1), (1139847575,2089510425624568,1), (1158218375,385558366064818,1), (1173527375,1824079984974193,0),
  (1175731200,1748341034765126,1), (1201083575,1412013147041443,1), (1216392575,706673514543943,0), (1237307400,712811708809001,0), (1262319575,734515868458318,0), (1267245000,955555787010626,1),
  (1267925400,1204693294629626,1), (1270647000,57382073698751,0), (1296339575,596335297179568,0), (1329161400,44595214864001,0), (1341926375,496927781722318,1), (1357575575,2062699270003318,0),
  (1359099000,287339293065626,1), (1384791575,1523382562698943,1), (1390057200,903789632695751,1), (1393119000,2024908416981251,0), (1403502575,2090541623917693,0), (1418131175,1130702252676943,1),
  (1420335000,1271102464706876,0), (1451293200,1887552804337001,0), (1451633400,2012121558146501,1), (1464398375,1285794475962943,0), (1480047575,707704712837068,1), (1481911200,235573138750751,1),
  (1491954575,873727638030193,0), (1512869400,852023478380876,0), (1525294175,481047328008193,1), (1525974575,735547066751443,1), (1568499575,1634751978356443,1), (1573765200,1711217896212626,1),
  (1586530175,1947411300831943,1), (1586870375,2074661170203568,0), (1602519575,1496571407077693,0), (1604043000,2078530728223751,0), (1607445000,1180357014911876,0), (1629735575,957254699773318,1),
  (1663075175,564574389751318,0), (1663415375,691824259122943,0), (1665959400,1167570156077126,0), (1699299000,512140520966876,1), (1709002175,592416743665693,0), (1724651375,14326980539818,0),
  (1726515000,1902195820099376,1), (1736898575,307599775104568,0), (1785547175,1353441083991943,0), (1787751000,742097740333751,0), (1788431400,991235247952751,1), (1791153000,1987785278428751,0),
  (1813443575,1068624115430818,1), (1818709200,1358548079963876,0), (1831474175,1381283437906318,0), (1847123375,803193674780443,0), (1847463575,930443544152068,0), (1849667400,1974998419594001,0),
  (1874679575,391126836847693,1), (1908019175,2142307778232568,0), (1908359375,125696396197318,0), (1910223000,565762832209376,1), (1910903400,814900339828376,1), (1944243000,159470704718126,0),
  (1953946175,26288880740068,0), (1954626575,280788619483318,1), (1956830400,480792092855876,0), (1969595375,1592060369021068,1), (1987448400,972673678676501,1), (1997151575,1179993531088318,1),
  (1999873175,54131234654443,1), (2002077000,2041407589671251,0), (2005479000,1143233876359376,0), (2015522375,1619902722935443,0), (2036097000,1635115462180001,1), (2058387575,502496252505193,1),
  (2061109175,1520495207478193,0), (2063313000,881309509905626,1), (2063653200,1005878263715126,1), (2077098575,1069655313723943,0), (2092407575,364315681226443,1), (2094271200,1497759849535751,1),
  (2137994375,264908165769193,1), (2155167000,213093015960626,0), (2155507200,337661769770126,1), (2165550575,1996702579243318,1), (2180859575,1291362946745818,1), (2185785000,704974601781251,1),
  (2186125200,829543355590751,1), (2198890175,1604022269221318,0), (2216743200,1321424941411376,1), (2232392400,620003862427751,0), (2247021000,1688737773422501,1), (2281041000,1282445645931251,1),
  (2308257000,528639693656876,1), (2321362175,249027712055068,0), (2324246400,2095648619889626,1), (2342277000,122347566165626,0), (2349258575,2108071994900818,0), (2382598175,1715391684878818,1),
  (2430729000,352304785532501,0), (2434131000,1597992323627501,1), (2487039575,47737805237068,1), (2507614200,634646878190126,1), (2532966575,75580159151443,1), (2538572400,1251097217820251,1),
  (2548275575,1514101778060818,1), (2550997175,388239481626943,0), (2551337375,515489350998568,1), (2553201000,175969877408126,0), (2566986575,2081260839279568,0), (2587221000,1913539001323751,0),
  (2599808400,90999138054626,1), (2679075000,1245322507378751,0), (2689118375,599016412741693,1), (2734705175,499608897284443,0), (2750014175,1938130516193818,0), (2752898400,406545815750876,0),
  (2783176200,773858647762001,0), (2811590375,1387883106982318,0), (2814134400,1390308987392126,1), (2839146575,975816269049568,1), (2844752400,1882190573212751,1), (2854455575,270476636552068,1),
  (2862783000,2052750770895626,1), (2875370400,230210907626501,0), (2893401000,400771105309376,0), (2915691575,1736840609375818,0), (2924019000,892652691130001,1), (2936606400,1213974079267751,1),
  (2961618575,1764682963290193,1), (2967224400,1705855665088376,1), (2985255000,1876415862771251,1), (2994958175,1372002653268193,0), (3022854575,1087185684707068,1), (3056194175,694505374685068,0),
  (3056534375,821755244056693,1), (3056874575,949005113428318,1), (3058738200,913070417333876,0), (3077109000,1208199368826251,1), (3089356200,1404952003154501,1), (3102461375,849597597971068,1),
  (3107727000,1700080954646876,0), (3117430175,17008096101943,1), (3120314400,2021402342784626,1), (3150252000,120285169579376,0), (3150592200,244853923388876,0), (3163357175,44850450016318,0),
  (3178666175,1483372068925693,1), (3199581000,1031864460701876,1), (3230199000,1523746046522501,0), (3240582575,1060374529085818,0), (3242446200,1720498680850751,1), (3242786400,1845067434660251,0),
  (3273404400,193087769074001,0), (3283107575,1959579440690818,1), (3285829175,833717144256943,1), (3286509575,1088216883000193,0), (3291435000,363647966756876,0), (3322053000,855529552577501,0),
  (3362374175,1594741484583193,1), (3363054575,1849241223326443,1), (3383289000,1839292724218751,0), (3395196000,1911476604737501,1), (3423950375,1044494075371693,0), (3426154200,384065692960751,0),
  (3466815575,2070948856348318,0), (3484846175,239746927416943,1), (3487730400,1492397618411501,0), (3512742575,2098791210262693,1), (3518348400,1984279204232126,1), (3536379000,10978150508126,1)
])

private def orbList_0 : List Orbit := [orb0, orb1]
private lemma orbList_0_ok : ∀ o ∈ orbList_0, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_1 : List Orbit := [orb2, orb3]
private lemma orbList_1_ok : ∀ o ∈ orbList_1, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_2 : List Orbit := [orb4, orb5]
private lemma orbList_2_ok : ∀ o ∈ orbList_2, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_3 : List Orbit := [orb6, orb7]
private lemma orbList_3_ok : ∀ o ∈ orbList_3, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_4 : List Orbit := [orb8, orb9]
private lemma orbList_4_ok : ∀ o ∈ orbList_4, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_5 : List Orbit := [orb10, orb11]
private lemma orbList_5_ok : ∀ o ∈ orbList_5, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_6 : List Orbit := [orb12, orb13]
private lemma orbList_6_ok : ∀ o ∈ orbList_6, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_7 : List Orbit := [orb14, orb15]
private lemma orbList_7_ok : ∀ o ∈ orbList_7, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_8 : List Orbit := [orb16, orb17]
private lemma orbList_8_ok : ∀ o ∈ orbList_8, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_9 : List Orbit := [orb18, orb19]
private lemma orbList_9_ok : ∀ o ∈ orbList_9, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_10 : List Orbit := [orb20, orb21]
private lemma orbList_10_ok : ∀ o ∈ orbList_10, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_11 : List Orbit := [orb22, orb23]
private lemma orbList_11_ok : ∀ o ∈ orbList_11, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_12 : List Orbit := [orb24, orb25]
private lemma orbList_12_ok : ∀ o ∈ orbList_12, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_13 : List Orbit := [orb26, orb27]
private lemma orbList_13_ok : ∀ o ∈ orbList_13, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_14 : List Orbit := [orb28, orb29]
private lemma orbList_14_ok : ∀ o ∈ orbList_14, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_15 : List Orbit := [orb30, orb31]
private lemma orbList_15_ok : ∀ o ∈ orbList_15, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_16 : List Orbit := [orb32, orb33]
private lemma orbList_16_ok : ∀ o ∈ orbList_16, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_17 : List Orbit := [orb34, orb35]
private lemma orbList_17_ok : ∀ o ∈ orbList_17, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_18 : List Orbit := [orb36, orb37]
private lemma orbList_18_ok : ∀ o ∈ orbList_18, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_19 : List Orbit := [orb38, orb39]
private lemma orbList_19_ok : ∀ o ∈ orbList_19, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_20 : List Orbit := [orb40, orb41]
private lemma orbList_20_ok : ∀ o ∈ orbList_20, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_21 : List Orbit := [orb42, orb43]
private lemma orbList_21_ok : ∀ o ∈ orbList_21, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_22 : List Orbit := [orb44]
private lemma orbList_22_ok : ∀ o ∈ orbList_22, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22))))))))))))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (forall_append orbList_12_ok (forall_append orbList_13_ok (forall_append orbList_14_ok (forall_append orbList_15_ok (forall_append orbList_16_ok (forall_append orbList_17_ok (forall_append orbList_18_ok (forall_append orbList_19_ok (forall_append orbList_20_ok (forall_append orbList_21_ok (orbList_22_ok))))))))))))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [2154, 13284, 13494, 22734, 42054, 68304, 98334, 98544, 106104, 117654, 126684, 172254, 174354, 183594, 192834, 193044, 200604, 202704, 211734, 211944, 228954, 231054] [
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,36,35),(30,63,72),(7,36,45),(26,32,33),(40,52,53),(24,115,118),(10,48,55),(9,16,21),(14,30,31),(13,87,89),(42,18,20),(41,198,199),(18,98,106),(17,64,69),(27,103,104),(31,11,17),(44,80,81),(43,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,8,58),(30,126,17),(7,13,54),(26,210,229),(40,219,224),(23,20,30),(4,28,43),(6,61,76),(15,6,10),(12,41,47),(42,83,89),(41,166,173),(22,4,22),(19,58,72),(29,39,44),(32,3,13),(44,153,157),(43,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,6,9),(30,129,20),(7,135,186),(26,206,223),(40,199,205),(25,48,4),(10,123,22),(9,69,95),(14,54,63),(13,43,48),(42,183,194),(41,94,102),(18,62,92),(17,56,89),(27,12,15),(31,33,51),(44,190,195),(43,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,72,9),(30,21,113),(7,31,106),(26,205,5),(40,45,51),(23,53,72),(4,0,29),(6,17,48),(15,59,2),(12,4,12),(42,90,101),(41,168,178),(22,42,69),(19,1,34),(29,72,76),(36,6,22),(44,155,163),(43,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,40,42),(30,140,148),(7,103,40),(26,181,9),(40,152,177),(24,63,109),(8,21,1),(5,4,41),(11,29,37),(16,20,28),(42,51,72),(41,35,54),(21,5,42),(20,1,38),(28,27,33),(34,19,21),(44,232,244),(43,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,23,1),(30,134,88),(7,146,180),(26,215,78),(40,88,116),(24,5,87),(10,113,2),(9,74,85),(14,24,68),(13,4,47),(42,71,106),(41,213,242),(18,117,7),(17,67,86),(27,87,111),(33,14,36),(44,98,115),(43,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,44,1),(30,156,64),(7,157,81),(26,161,50),(40,155,206),(23,24,17),(4,14,63),(6,8,63),(15,44,18),(12,53,20),(42,138,188),(41,184,230),(22,6,58),(19,31,73),(29,15,37),(32,8,23),(44,178,194),(43,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,41,29),(30,158,66),(7,78,212),(26,157,46),(40,132,184),(25,0,46),(10,97,49),(9,121,73),(14,14,77),(13,59,8),(42,245,31),(41,117,162),(18,64,22),(17,13,92),(27,101,9),(31,44,12),(44,205,228),(43,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,47,35),(30,40,141),(7,2,162),(26,193,101),(40,141,201),(24,108,105),(10,68,30),(9,66,34),(14,70,19),(13,96,56),(42,98,144),(41,218,16),(18,85,52),(17,93,55),(27,37,77),(35,22,12),(44,106,134),(43,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,14,35),(30,107,97),(7,28,14),(26,139,53),(40,24,78),(24,8,22),(8,26,24),(5,1,49),(11,20,2),(16,5,32),(42,108,156),(41,51,107),(21,35,32),(20,18,16),(28,45,5),(37,4,2),(44,250,21),(43,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,6,9),(30,167,20),(7,214,20),(26,145,72),(40,133,200),(23,49,67),(4,11,15),(6,49,58),(15,20,60),(12,11,58),(42,159,220),(41,194,2),(22,32,40),(19,14,26),(29,35,62),(32,21,25),(44,183,202),(43,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,33,1),(30,112,157),(7,118,86),(26,156,144),(40,189,16),(24,0,77),(10,124,102),(9,124,97),(14,62,55),(13,17,12),(42,140,224),(41,236,56),(18,102,82),(17,96,73),(27,19,86),(31,36,49),(44,125,172),(43,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,13,50),(30,121,8),(7,122,98),(26,105,91),(40,239,67),(24,98,48),(8,22,12),(5,48,42),(11,25,22),(16,39,36),(42,141,225),(41,62,144),(21,19,12),(20,7,51),(28,12,42),(37,23,8),(44,2,49),(43,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,3,50),(30,14,106),(7,15,23),(26,103,106),(40,82,161),(25,2,35),(10,79,81),(9,45,48),(14,88,89),(13,77,78),(42,48,132),(41,137,221),(18,68,72),(17,88,94),(27,62,2),(31,0,30),(44,225,8),(43,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,69,50),(30,74,38),(7,111,148),(26,102,115),(40,179,15),(23,66,42),(4,47,64),(6,3,16),(15,16,19),(12,27,32),(42,208,42),(41,207,42),(22,44,59),(19,19,37),(29,23,67),(36,18,12),(44,192,234),(43,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,67,1),(30,76,41),(7,33,67),(26,95,111),(40,151,248),(25,25,9),(10,28,50),(9,104,4),(14,71,78),(13,22,27),(42,54,143),(41,139,226),(18,1,27),(17,2,20),(27,114,54),(33,11,38),(44,227,14),(43,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,72,9),(30,117,113),(7,169,27),(26,138,160),(40,165,7),(24,45,30),(10,118,32),(9,54,89),(14,6,20),(13,60,73),(42,161,5),(41,241,81),(18,21,54),(17,76,117),(27,53,122),(31,2,1),(44,130,185),(43,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,52,58),(30,131,135),(7,176,35),(26,84,112),(40,213,54),(24,16,124),(8,19,32),(5,24,39),(11,1,7),(16,14,19),(42,164,7),(41,66,170),(21,36,51),(20,49,17),(28,26,3),(37,9,10),(44,9,64),(43,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,41,29),(30,23,66),(7,141,38),(26,86,126),(40,83,180),(23,54,48),(4,73,31),(6,1,38),(15,58,3),(12,21,34),(42,221,61),(41,212,53),(22,35,71),(19,63,29),(29,8,54),(32,0,5),(44,199,243),(43,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,39,58),(30,26,69),(7,60,167),(26,83,122),(40,64,153),(25,16,12),(10,72,125),(9,99,37),(14,35,52),(13,11,31),(42,68,171),(41,140,240),(18,111,46),(17,70,9),(27,97,36),(31,22,37),(44,233,28),(43,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,32,15),(30,127,75),(7,5,173),(26,119,173),(40,140,2),(24,89,102),(10,107,86),(9,113,83),(14,75,96),(13,98,25),(42,180,29),(41,1,98),(18,58,35),(17,58,30),(27,84,34),(31,26,7),(44,138,191),(43,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,12,64),(30,143,98),(7,11,183),(26,63,129),(40,196,47),(24,64,79),(8,11,3),(5,46,34),(11,28,38),(16,29,42),(42,182,34),(41,77,187),(21,50,43),(20,45,31),(28,40,19),(37,17,12),(44,19,72),(43,0,24),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [240294, 240504, 258984, 276204, 277884, 287334, 295104, 296784, 296994, 297204, 304554, 315684, 316104, 325134, 344244, 372384, 372594, 380154, 382254, 391494, 399054, 401154] [
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,2,64),(30,36,25),(7,109,102),(26,62,140),(40,43,143),(25,36,49),(10,57,52),(9,33,27),(14,94,16),(13,55,86),(42,88,201),(41,146,10),(18,31,28),(17,48,45),(27,117,79),(31,45,43),(44,239,40),(43,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,75,15),(30,37,27),(7,29,26),(26,57,135),(40,22,122),(24,119,18),(8,47,43),(5,22,21),(11,21,33),(16,7,22),(42,193,46),(41,82,197),(21,24,21),(20,9,6),(28,7,46),(34,13,12),(44,22,79),(43,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,55,15),(30,149,51),(7,21,77),(26,55,158),(40,217,84),(23,0,27),(4,13,32),(6,35,60),(15,9,35),(12,45,5),(42,3,124),(41,220,87),(22,55,72),(19,22,49),(29,13,71),(39,11,25),(44,204,5),(43,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,44,1),(30,93,64),(7,89,211),(26,87,204),(40,35,156),(24,122,66),(10,13,87),(9,43,114),(14,95,44),(13,29,83),(42,216,91),(41,9,133),(18,90,36),(17,119,60),(27,95,59),(35,6,1),(44,150,208),(43,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,28,71),(30,101,80),(7,51,177),(26,43,167),(40,113,249),(23,70,32),(4,33,77),(6,34,2),(15,51,25),(12,38,7),(42,13,139),(41,224,99),(22,46,10),(19,65,40),(29,77,61),(36,23,21),(44,207,13),(43,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,16,22),(30,159,5),(7,65,12),(26,38,170),(40,198,80),(23,25,76),(4,8,65),(6,73,53),(15,42,21),(12,1,43),(42,16,148),(41,225,106),(22,76,60),(19,9,66),(29,34,19),(39,24,1),(44,209,20),(43,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,18,58),(30,42,94),(7,121,94),(26,79,213),(40,187,74),(24,110,73),(10,47,33),(9,38,19),(14,64,21),(13,24,84),(42,229,116),(41,12,142),(18,76,56),(17,63,42),(27,68,43),(33,22,31),(44,159,217),(43,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,3,50),(30,49,106),(7,84,57),(26,34,176),(40,26,154),(23,60,36),(4,60,45),(6,31,25),(15,34,11),(12,35,8),(42,21,165),(41,232,112),(22,36,25),(19,39,30),(29,66,50),(32,4,14),(44,212,27),(43,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,0,1),(30,52,108),(7,216,189),(26,30,171),(40,0,131),(25,21,6),(10,44,26),(9,26,11),(14,101,65),(13,32,95),(42,129,11),(41,163,45),(18,114,99),(17,22,11),(27,51,27),(31,34,52),(44,252,67),(43,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,74,29),(30,54,110),(7,124,105),(26,22,169),(40,237,112),(24,83,43),(8,39,34),(5,19,12),(11,26,8),(16,41,26),(42,230,118),(41,92,234),(21,8,1),(20,46,41),(28,32,24),(34,8,18),(44,37,107),(43,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,6,9),(30,99,20),(7,135,140),(26,70,223),(40,11,146),(24,42,12),(10,0,5),(9,98,103),(14,49,8),(13,72,35),(42,236,127),(41,13,150),(18,10,12),(17,106,111),(27,116,102),(35,18,4),(44,161,221),(43,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,54,29),(30,170,132),(7,113,156),(26,20,188),(40,178,73),(23,50,39),(4,76,16),(6,29,47),(15,17,62),(12,29,10),(42,36,186),(41,235,126),(22,24,45),(19,0,17),(29,51,43),(39,7,3),(44,216,34),(43,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,49,9),(30,172,139),(7,155,206),(26,12,178),(40,127,32),(24,69,58),(8,2,13),(5,16,26),(11,11,42),(16,35,27),(42,243,134),(41,96,245),(21,0,13),(20,23,33),(28,25,13),(37,24,19),(44,43,118),(43,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,39,58),(30,60,69),(7,131,213),(26,15,196),(40,1,145),(23,9,7),(4,54,1),(6,70,21),(15,6,52),(12,62,47),(42,44,200),(41,237,134),(22,62,11),(19,27,53),(29,2,75),(32,15,17),(44,218,39),(43,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,12,64),(30,6,98),(7,83,16),(26,228,203),(40,129,44),(25,33,41),(10,76,27),(9,82,42),(14,18,5),(13,65,54),(42,157,66),(41,176,79),(18,19,101),(17,77,35),(27,60,52),(35,11,28),(44,3,89),(43,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,53,42),(30,15,55),(7,0,34),(26,211,226),(40,130,59),(23,28,64),(4,70,2),(6,26,36),(15,23,26),(12,13,17),(42,82,251),(41,0,169),(22,0,12),(19,59,68),(29,7,10),(39,2,8),(44,231,63),(43,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,51,71),(30,18,58),(7,129,160),(26,208,218),(40,110,41),(25,3,22),(10,63,83),(9,13,30),(14,85,90),(13,102,1),(42,178,104),(41,182,97),(18,55,77),(17,61,80),(27,93,98),(35,21,30),(44,10,101),(43,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,56,1),(30,68,130),(7,56,114),(26,21,40),(40,119,48),(24,116,53),(10,23,60),(9,88,127),(14,24,32),(13,38,47),(42,28,212),(41,29,208),(18,78,112),(17,18,44),(27,28,33),(33,27,4),(44,180,256),(43,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,34,50),(30,79,154),(7,61,126),(26,199,221),(40,173,94),(24,86,27),(8,31,44),(5,36,2),(11,9,13),(16,3,10),(42,30,215),(41,114,39),(21,9,23),(20,24,42),(28,14,18),(34,14,4),(44,55,152),(43,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,24,50),(30,133,85),(7,163,49),(26,198,2),(40,21,202),(25,50,27),(10,96,29),(9,10,72),(14,50,67),(13,94,3),(42,196,126),(41,185,110),(18,44,103),(17,12,65),(27,66,78),(33,0,29),(44,17,112),(43,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,30,58),(30,12,163),(7,91,1),(26,11,51),(40,34,215),(24,103,62),(10,67,8),(9,84,32),(14,97,10),(13,33,51),(42,45,234),(41,33,217),(18,60,17),(17,91,33),(27,11,18),(31,47,42),(44,184,6),(43,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,10,29),(30,29,13),(7,95,17),(26,184,4),(40,79,9),(24,75,36),(8,42,25),(5,33,18),(11,39,3),(16,0,11),(42,47,237),(41,118,50),(21,2,34),(20,4,34),(28,6,10),(37,5,3),(44,61,166),(43,0,46),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [410184, 410394, 419634, 427404, 474654, 476544, 476754, 485784, 495234, 495444, 503004, 514134, 533034, 551934, 552354, 559704, 569154, 578604, 580494, 580704, 589734, 597504] [
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,0,1),(30,86,108),(7,69,25),(26,189,19),(40,197,123),(23,13,75),(4,37,17),(6,22,5),(15,44,63),(12,3,20),(42,109,39),(41,6,196),(22,63,47),(19,69,54),(29,60,70),(32,22,27),(44,240,78),(43,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,74,29),(30,89,110),(7,197,144),(26,183,14),(40,174,101),(25,40,29),(10,6,99),(9,9,106),(14,14,40),(13,88,8),(42,206,142),(41,189,124),(18,33,5),(17,82,47),(27,46,61),(31,10,21),(44,23,122),(43,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,65,29),(30,142,43),(7,85,68),(26,182,27),(40,23,214),(23,45,34),(4,10,3),(6,64,57),(15,36,54),(12,36,57),(42,117,53),(41,8,202),(22,18,14),(19,13,8),(29,12,26),(36,0,7),(44,241,84),(43,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,68,64),(30,24,115),(7,139,149),(26,220,73),(40,10,208),(24,24,9),(10,54,61),(9,18,25),(14,51,91),(13,74,109),(42,64,9),(41,41,239),(18,109,115),(17,72,78),(27,35,58),(31,14,46),(44,188,24),(43,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,3,50),(30,150,106),(7,15,188),(26,190,106),(40,139,106),(24,56,95),(10,85,62),(9,77,59),(14,80,34),(13,103,66),(42,103,63),(41,49,20),(18,13,118),(17,6,112),(27,44,83),(35,0,20),(44,198,48),(43,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,62,71),(30,164,122),(7,99,71),(26,151,54),(40,212,182),(25,1,15),(10,78,56),(9,64,47),(14,4,79),(13,5,75),(42,1,222),(41,206,174),(18,45,32),(17,87,66),(27,26,69),(33,13,41),(44,38,160),(43,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,60,22),(30,165,125),(7,19,200),(26,143,49),(40,194,157),(24,26,72),(8,0,45),(5,31,25),(11,30,14),(16,30,17),(42,105,69),(41,138,105),(21,33,25),(20,19,15),(28,23,41),(38,0,3),(44,77,197),(43,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,51,71),(30,53,58),(7,202,204),(26,150,67),(40,62,33),(23,62,19),(4,46,48),(6,12,14),(15,33,12),(12,52,30),(42,154,130),(41,21,244),(22,26,27),(19,18,20),(29,1,31),(39,16,17),(44,255,117),(43,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,37,22),(30,109,153),(7,4,44),(26,141,77),(40,128,104),(23,18,59),(4,23,34),(6,55,68),(15,24,4),(12,15,64),(42,167,136),(41,24,3),(22,65,74),(19,48,56),(29,38,65),(32,1,7),(44,257,121),(43,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,34,50),(30,111,154),(7,133,170),(26,134,68),(40,109,89),(25,47,20),(10,106,1),(9,61,81),(14,88,53),(13,106,78),(42,12,244),(41,211,186),(18,34,51),(17,31,50),(27,10,50),(31,24,40),(44,44,169),(43,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,39,58),(30,160,69),(7,60,123),(26,172,122),(40,118,98),(24,96,49),(10,80,108),(9,7,49),(14,29,105),(13,42,14),(42,123,102),(41,55,37),(18,49,89),(17,115,25),(27,74,119),(35,13,26),(44,200,60),(43,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,11,1),(30,62,10),(7,39,138),(26,127,85),(40,42,27),(23,10,69),(4,42,4),(6,54,9),(15,1,55),(12,9,65),(42,177,162),(41,27,14),(22,57,15),(19,7,50),(29,22,53),(39,4,23),(44,4,131),(43,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,63,58),(30,7,44),(7,73,30),(26,116,100),(40,195,188),(23,3,71),(4,67,49),(6,52,33),(15,45,40),(12,6,67),(42,195,184),(41,31,26),(22,49,28),(19,55,42),(29,6,47),(36,14,19),(44,7,141),(43,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,36,35),(30,123,72),(7,104,125),(26,107,113),(40,93,95),(23,73,1),(4,12,19),(6,50,59),(15,29,31),(12,66,2),(42,203,207),(41,36,38),(22,39,48),(19,21,32),(29,74,36),(32,24,12),(44,11,151),(43,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,32,15),(30,127,75),(7,145,173),(26,92,104),(40,55,61),(24,100,107),(8,10,16),(5,27,32),(11,21,23),(16,21,22),(42,150,153),(41,152,158),(21,11,14),(20,35,44),(28,38,9),(34,1,16),(44,96,224),(43,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,38,71),(30,4,151),(7,159,215),(26,142,159),(40,86,91),(24,61,80),(10,58,90),(9,3,28),(14,38,48),(13,16,26),(42,155,168),(41,65,75),(18,16,39),(17,79,113),(27,8,75),(35,8,3),(44,211,88),(43,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,26,22),(30,71,82),(7,181,48),(26,133,164),(40,162,176),(24,117,19),(10,12,66),(9,63,111),(14,17,36),(13,68,80),(42,169,175),(41,68,83),(18,66,119),(17,118,37),(27,56,4),(31,16,20),(44,213,92),(43,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,13,50),(30,121,8),(7,193,98),(26,128,168),(40,245,3),(24,46,85),(10,94,37),(9,0,67),(14,0,23),(13,7,30),(42,172,189),(41,73,90),(18,122,63),(17,26,99),(27,112,57),(33,23,33),(44,215,95),(43,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,73,71),(30,136,31),(7,70,192),(26,81,124),(40,58,75),(25,51,10),(10,88,31),(9,112,60),(14,45,69),(13,21,40),(42,74,87),(41,227,243),(18,37,108),(17,114,53),(27,99,45),(31,35,53),(44,66,201),(43,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,70,22),(30,138,35),(7,198,108),(26,76,120),(40,40,49),(24,20,60),(8,8,36),(5,0,29),(11,0,10),(16,33,44),(42,174,192),(41,160,179),(21,26,4),(20,29,10),(28,51,28),(34,10,20),(44,103,238),(43,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,62,71),(30,28,122),(7,172,110),(26,80,136),(40,148,175),(23,56,11),(4,59,35),(6,44,24),(15,51,5),(12,59,7),(42,232,248),(41,44,61),(22,20,75),(19,38,10),(29,48,17),(36,8,1),(44,25,176),(43,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,65,29),(30,77,43),(7,18,196),(26,117,177),(40,138,167),(24,38,93),(10,127,110),(9,125,101),(14,84,107),(13,107,34),(42,185,210),(41,80,103),(18,110,91),(17,103,81),(27,91,41),(31,39,29),(44,219,104),(43,0,68),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [599394, 599604, 608634, 618084, 625854, 635304, 637194, 656304, 663654, 673104, 674784, 692004, 693894, 694104, 701454, 712584, 713004, 720354, 722034, 731484, 740934, 750804] [
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,46,50),(30,91,61),(7,101,80),(26,66,137),(40,210,240),(25,42,13),(10,120,101),(9,108,91),(14,7,41),(13,9,44),(42,85,112),(41,233,7),(18,24,9),(17,54,38),(27,73,25),(35,31,23),(44,68,206),(43,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,44,1),(30,93,64),(7,24,211),(26,60,130),(40,192,216),(24,3,70),(8,23,17),(5,50,44),(11,31,43),(16,31,2),(42,187,214),(41,167,193),(21,20,15),(20,11,2),(28,43,22),(37,0,22),(44,109,248),(43,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,34,50),(30,145,154),(7,205,217),(26,64,152),(40,60,85),(23,46,16),(4,75,6),(6,42,46),(15,34,56),(12,54,8),(42,246,15),(41,47,76),(22,13,16),(19,77,4),(29,33,4),(32,16,19),(44,30,182),(43,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,23,1),(30,39,88),(7,8,50),(26,58,154),(40,126,164),(23,6,58),(4,52,66),(6,4,20),(15,27,47),(12,16,44),(42,247,24),(41,48,84),(22,50,64),(19,25,45),(29,63,42),(36,20,2),(44,31,186),(43,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,25,35),(30,87,169),(7,63,132),(26,98,197),(40,117,158),(24,81,44),(10,122,39),(9,58,93),(14,30,82),(13,45,89),(42,204,242),(41,86,122),(18,30,65),(17,84,4),(27,115,82),(31,4,32),(44,226,119),(43,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,12,64),(30,143,98),(7,83,183),(26,90,203),(40,204,246),(24,6,112),(10,82,11),(9,120,52),(14,13,72),(13,90,37),(42,213,2),(41,88,130),(18,83,20),(17,121,49),(27,42,13),(33,18,40),(44,229,126),(43,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,72,9),(30,155,113),(7,169,64),(26,41,160),(40,20,63),(25,30,24),(10,74,3),(9,102,40),(14,54,103),(13,99,48),(42,115,151),(41,241,30),(18,121,54),(17,76,17),(27,24,122),(31,25,9),(44,76,223),(43,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,43,15),(30,105,147),(7,116,82),(26,26,165),(40,144,203),(24,92,94),(8,15,4),(5,47,38),(11,34,18),(16,24,6),(42,226,19),(41,180,231),(21,3,47),(20,48,36),(28,11,1),(37,20,1),(44,124,16),(43,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,51,71),(30,152,58),(7,129,117),(26,74,218),(40,183,241),(24,57,67),(10,77,69),(9,51,44),(14,76,37),(13,28,92),(42,233,27),(41,93,147),(18,2,120),(17,110,101),(27,72,49),(33,28,7),(44,236,139),(43,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,37,22),(30,46,153),(7,143,168),(26,65,227),(40,8,71),(24,111,4),(10,21,40),(9,110,126),(14,58,25),(13,76,46),(42,240,43),(41,95,156),(18,53,67),(17,15,27),(27,1,109),(35,24,15),(44,237,145),(43,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,21,15),(30,56,173),(7,107,134),(26,24,185),(40,92,149),(23,63,77),(4,41,51),(6,0,7),(15,30,13),(12,0,51),(42,33,97),(41,59,123),(22,21,30),(19,3,11),(29,21,9),(36,15,5),(44,47,203),(43,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,11,1),(30,162,10),(7,182,52),(26,52,10),(40,160,236),(24,97,13),(10,64,111),(9,107,31),(14,24,108),(13,71,47),(42,250,62),(41,101,172),(18,40,94),(17,90,14),(27,106,94),(33,5,12),(44,245,156),(43,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,70,22),(30,175,35),(7,53,147),(26,8,191),(40,233,46),(25,14,34),(10,51,103),(9,94,23),(14,66,43),(13,79,58),(42,146,219),(41,4,64),(18,80,11),(17,40,105),(27,90,76),(31,13,23),(44,91,251),(43,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,69,50),(30,1,38),(7,184,66),(26,1,187),(40,209,28),(24,71,114),(8,41,18),(5,45,17),(11,9,44),(16,18,10),(42,0,67),(41,188,5),(21,44,16),(20,3,25),(28,49,44),(34,2,6),(44,133,36),(43,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,74,29),(30,54,110),(7,197,105),(26,47,14),(40,244,66),(24,32,84),(10,19,91),(9,46,119),(14,3,98),(13,10,100),(42,6,81),(41,104,177),(18,96,43),(17,3,68),(27,23,17),(35,9,17),(44,246,162),(43,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,46,50),(30,116,61),(7,178,120),(26,230,209),(40,147,234),(23,40,8),(4,9,68),(6,74,56),(15,53,48),(12,60,55),(42,58,135),(41,67,148),(22,3,66),(19,12,71),(29,73,69),(39,0,14),(44,54,220),(43,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,41,29),(30,119,66),(7,3,166),(26,216,202),(40,103,191),(24,59,123),(8,9,48),(5,43,30),(11,39,35),(16,15,11),(42,10,93),(41,195,18),(21,40,27),(20,30,20),(28,37,35),(37,14,7),(44,136,46),(43,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,49,9),(30,172,139),(7,22,206),(26,37,28),(40,136,225),(24,15,90),(10,53,41),(9,39,24),(14,87,83),(13,0,104),(42,14,100),(41,108,190),(18,84,69),(17,71,52),(27,7,3),(33,24,21),(44,249,173),(43,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,33,1),(30,9,157),(7,190,171),(26,224,212),(40,235,65),(23,4,47),(4,62,53),(6,32,28),(15,44,41),(12,23,20),(42,70,147),(41,72,157),(22,41,31),(19,44,33),(29,27,24),(32,6,2),(44,56,222),(43,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,20,29),(30,73,90),(7,210,7),(26,214,222),(40,57,134),(23,35,15),(4,30,36),(6,72,77),(15,36,37),(12,56,57),(42,79,160),(41,74,165),(22,73,1),(19,60,64),(29,57,59),(36,9,11),(44,59,230),(43,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,8,58),(30,126,17),(7,13,54),(26,210,229),(40,125,224),(23,74,55),(4,5,20),(6,30,51),(15,28,32),(12,18,22),(42,83,173),(41,78,173),(22,29,51),(19,5,23),(29,11,16),(39,9,15),(44,62,235),(43,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,68,64),(30,24,115),(7,72,149),(26,195,225),(40,170,12),(24,34,14),(8,38,5),(5,40,10),(11,12,19),(16,8,13),(42,35,131),(41,203,43),(21,28,48),(20,43,12),(28,17,21),(34,0,9),(44,148,65),(43,0,90),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [760044, 767604, 769284, 777054, 778944, 779154, 788184, 788394, 798054, 816744, 824304, 826404, 833754, 835854, 854754, 873654, 882684, 890454, 892134, 892344, 911034, 911454] [
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,57,64),(30,83,48),(7,174,75),(26,194,6),(40,18,108),(25,26,23),(10,115,59),(9,20,87),(14,59,81),(13,101,15),(42,199,41),(41,19,116),(18,93,38),(17,43,116),(27,71,85),(33,16,2),(44,105,29),(43,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,62,71),(30,124,122),(7,99,32),(26,7,54),(40,31,121),(24,47,54),(10,84,42),(9,96,56),(14,104,27),(13,36,63),(42,50,149),(41,120,222),(18,116,71),(17,5,85),(27,14,22),(31,6,5),(44,0,189),(43,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,45,64),(30,137,144),(7,58,209),(26,192,17),(40,107,218),(23,21,26),(4,74,55),(6,69,43),(15,61,14),(12,46,61),(42,107,205),(41,85,192),(22,61,33),(19,70,51),(29,32,41),(39,18,21),(44,69,247),(43,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,48,22),(30,19,59),(7,115,79),(26,0,61),(40,97,211),(24,104,120),(10,38,14),(9,29,8),(14,93,12),(13,85,6),(42,55,166),(41,121,229),(18,42,23),(17,36,16),(27,64,81),(33,19,25),(44,1,193),(43,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,31,42),(30,32,78),(7,207,175),(26,180,18),(40,171,30),(25,17,28),(10,24,7),(9,17,1),(14,26,56),(13,93,23),(42,211,60),(41,22,129),(18,81,57),(17,0,108),(27,48,67),(31,28,41),(44,110,35),(43,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,28,71),(30,34,80),(7,119,88),(26,175,13),(40,142,4),(24,78,91),(8,33,27),(5,14,6),(11,36,5),(16,25,34),(42,56,170),(41,209,58),(21,45,37),(20,32,26),(28,29,39),(34,7,11),(44,158,75),(43,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,19,42),(30,92,174),(7,93,92),(26,179,31),(40,19,120),(23,14,31),(4,22,21),(6,67,66),(15,39,64),(12,40,63),(42,120,228),(41,89,205),(22,53,52),(19,47,46),(29,20,30),(36,3,16),(44,71,254),(43,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,17,71),(30,95,2),(7,9,10),(26,174,23),(40,250,99),(25,43,5),(10,104,105),(9,79,80),(14,4,46),(13,39,75),(42,217,80),(41,25,136),(18,14,15),(17,28,29),(27,105,121),(33,26,10),(44,114,42),(43,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,3,50),(30,150,106),(7,152,188),(26,166,25),(40,50,168),(24,65,101),(8,51,7),(5,13,23),(11,25,40),(16,23,36),(42,73,191),(41,214,71),(21,41,49),(20,14,22),(28,20,31),(37,21,13),(44,164,86),(43,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,56,1),(30,100,130),(7,56,154),(26,163,40),(40,232,96),(25,7,32),(10,98,34),(9,12,75),(14,71,9),(13,81,27),(42,238,111),(41,29,154),(18,50,112),(17,18,75),(27,6,33),(33,3,17),(44,120,53),(43,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,61,9),(30,146,47),(7,201,112),(26,201,93),(40,243,111),(24,7,82),(10,71,15),(9,86,36),(14,6,73),(13,13,73),(42,92,218),(41,132,11),(18,73,26),(17,98,39),(27,70,108),(31,48,18),(44,15,210),(43,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,39,58),(30,160,69),(7,203,123),(26,153,42),(40,38,159),(24,106,55),(8,46,28),(5,35,20),(11,1,27),(16,37,19),(42,94,223),(41,216,91),(21,6,38),(20,8,39),(28,34,50),(37,6,16),(44,170,99),(43,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,47,35),(30,40,141),(7,2,162),(26,193,101),(40,70,201),(24,68,23),(10,20,112),(9,22,123),(14,100,60),(13,64,20),(42,98,231),(41,135,16),(18,6,95),(17,7,104),(27,0,31),(33,6,30),(44,18,214),(43,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,27,9),(30,50,166),(7,6,179),(26,147,48),(40,100,247),(24,41,121),(8,30,20),(5,11,51),(11,41,24),(16,16,40),(42,99,235),(41,219,100),(21,30,18),(20,21,13),(28,2,16),(34,3,17),(44,174,102),(43,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,2,64),(30,171,25),(7,43,59),(26,131,59),(40,14,150),(24,28,1),(8,40,49),(5,9,15),(11,28,16),(16,12,42),(42,114,4),(41,223,113),(21,22,29),(20,0,5),(28,48,8),(37,15,18),(44,179,113),(43,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,53,42),(30,114,55),(7,76,158),(26,121,75),(40,166,72),(24,10,11),(8,6,29),(5,8,28),(11,15,6),(16,9,43),(42,128,17),(41,228,127),(21,17,39),(20,28,50),(28,36,4),(38,2,1),(44,181,123),(43,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,43,15),(30,0,147),(7,47,164),(26,125,88),(40,39,193),(23,51,61),(4,58,24),(6,62,23),(15,9,66),(12,14,5),(42,179,84),(41,109,17),(22,7,54),(19,35,74),(29,25,58),(39,10,5),(44,94,45),(43,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,46,50),(30,57,61),(7,101,37),(26,162,137),(40,29,186),(24,33,51),(10,126,93),(9,15,100),(14,0,99),(13,41,30),(42,133,40),(41,145,52),(18,86,47),(17,102,57),(27,55,113),(33,35,37),(44,32,242),(43,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,31,42),(30,67,78),(7,62,218),(26,118,97),(40,105,25),(23,12,23),(4,27,7),(6,18,75),(15,65,57),(12,48,39),(42,190,96),(41,115,23),(22,43,19),(19,57,36),(29,56,14),(32,18,20),(44,97,51),(43,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,28,71),(30,70,80),(7,191,130),(26,114,89),(40,90,251),(25,38,53),(10,119,89),(9,5,90),(14,45,33),(13,49,40),(42,32,198),(41,46,210),(18,0,87),(17,51,19),(27,40,100),(31,3,8),(44,140,90),(43,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,5,22),(30,11,104),(7,97,100),(26,108,110),(40,17,185),(23,5,29),(4,50,56),(6,15,19),(15,42,43),(12,42,43),(42,202,121),(41,119,34),(22,34,37),(19,24,28),(29,46,3),(39,19,6),(44,100,58),(43,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,0,1),(30,16,108),(7,137,142),(26,96,99),(40,227,135),(24,113,35),(8,35,37),(5,5,7),(11,31,32),(16,1,2),(42,145,65),(41,238,151),(21,7,10),(20,37,40),(28,15,47),(37,11,25),(44,187,143),(43,0,112),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [918804, 948834, 949254, 956604, 967734, 967944, 975504, 977394, 994404, 996294, 1005744, 1014984, 1015194, 1052784, 1070004, 1071684, 1090584, 1098354, 1117254] [
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,8,58),(30,65,17),(7,150,185),(26,146,155),(40,5,181),(24,74,125),(10,121,16),(9,76,92),(14,64,74),(13,82,84),(42,152,78),(41,153,69),(18,8,29),(17,83,107),(27,89,21),(33,20,1),(44,41,253),(43,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,30,58),(30,84,163),(7,161,87),(26,82,132),(40,77,6),(23,68,38),(4,18,69),(6,11,65),(15,6,22),(12,31,47),(42,227,158),(41,128,57),(22,17,67),(19,41,6),(29,18,64),(32,10,26),(44,111,74),(43,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,25,35),(30,87,169),(7,208,132),(26,71,123),(40,36,221),(24,88,52),(8,14,50),(5,3,37),(11,4,17),(16,38,4),(42,176,113),(41,246,183),(21,46,31),(20,47,27),(28,0,30),(34,15,5),(44,196,167),(43,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,32,15),(30,127,75),(7,5,173),(26,119,173),(40,69,2),(24,50,21),(10,75,43),(9,71,41),(14,102,28),(13,67,91),(42,180,122),(41,164,98),(18,105,74),(17,109,74),(27,39,118),(35,25,16),(44,50,12),(43,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,4,35),(30,33,22),(7,195,187),(26,69,148),(40,231,172),(23,57,44),(4,40,38),(6,10,6),(15,46,7),(12,25,50),(42,241,181),(41,131,70),(22,8,2),(19,2,75),(29,0,52),(39,13,12),(44,116,85),(43,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,2,64),(30,36,25),(7,109,102),(26,62,140),(40,207,143),(25,18,11),(10,17,9),(9,122,117),(14,18,57),(13,18,54),(42,88,26),(41,60,10),(18,70,61),(17,100,95),(27,80,32),(35,7,5),(44,165,128),(43,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,7,71),(30,81,103),(7,41,55),(26,109,186),(40,222,163),(24,39,31),(10,100,114),(9,68,78),(14,76,109),(13,57,92),(42,197,137),(41,171,111),(18,88,100),(17,46,59),(27,16,107),(33,8,15),(44,52,26),(43,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,66,15),(30,96,118),(7,127,151),(26,56,149),(40,37,238),(25,44,39),(10,95,109),(9,57,70),(14,2,47),(13,70,105),(42,95,38),(41,63,15),(18,3,18),(17,8,24),(27,5,96),(31,15,27),(44,168,132),(43,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,59,50),(30,30,128),(7,74,153),(26,94,200),(40,115,81),(24,25,40),(10,18,73),(9,65,118),(14,39,92),(13,50,97),(42,209,163),(41,175,125),(18,75,4),(17,1,41),(27,120,92),(31,19,50),(44,57,33),(43,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,38,71),(30,45,151),(7,159,42),(26,45,159),(40,190,137),(25,37,45),(10,4,65),(9,53,105),(14,85,22),(13,61,1),(42,110,59),(41,65,28),(18,113,39),(17,79,10),(27,110,75),(35,19,10),(44,171,142),(43,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,26,22),(30,102,82),(7,181,90),(26,39,164),(40,13,226),(25,8,19),(10,92,36),(9,116,62),(14,66,11),(13,108,58),(42,119,77),(41,68,32),(18,41,119),(17,118,62),(27,30,4),(31,38,31),(44,175,147),(43,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,16,22),(30,159,5),(7,65,12),(26,38,170),(40,102,80),(23,2,22),(4,61,39),(6,45,27),(15,0,38),(12,49,19),(42,16,239),(41,141,106),(22,23,5),(19,43,15),(29,5,68),(36,10,13),(44,129,108),(43,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,13,50),(30,161,8),(7,193,136),(26,35,168),(40,87,56),(25,31,52),(10,46,10),(9,50,14),(14,50,106),(13,52,3),(42,125,86),(41,73,40),(18,97,63),(17,26,122),(27,88,57),(33,34,39),(44,177,154),(43,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,39,58),(30,60,69),(7,131,213),(26,15,196),(40,169,145),(23,65,33),(4,26,57),(6,41,71),(15,28,15),(12,37,22),(42,44,23),(41,149,134),(22,9,38),(19,52,76),(29,55,49),(39,20,22),(44,137,127),(43,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,31,42),(30,168,78),(7,207,128),(26,44,18),(40,242,230),(24,99,76),(10,35,116),(9,55,6),(14,15,1),(13,19,2),(42,8,249),(41,191,181),(18,25,104),(17,34,120),(27,29,20),(35,14,29),(44,73,70),(43,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,14,35),(30,3,97),(7,165,96),(26,3,207),(40,76,68),(23,52,37),(4,44,25),(6,40,13),(15,8,67),(12,33,24),(42,57,49),(41,155,143),(22,77,56),(19,16,67),(29,45,40),(36,4,17),(44,144,135),(43,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,66,15),(30,120,118),(7,199,194),(26,219,217),(40,229,228),(23,43,41),(4,72,71),(6,39,37),(15,50,49),(12,28,26),(42,76,75),(41,161,159),(22,70,68),(19,62,61),(29,29,28),(32,11,9),(44,149,146),(43,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,69,50),(30,1,38),(7,46,66),(26,29,36),(40,220,223),(24,17,29),(10,25,45),(9,115,2),(14,80,86),(13,62,66),(42,22,25),(41,200,201),(18,59,79),(17,21,32),(27,63,65),(35,27,2),(44,82,83),(43,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,41,29),(30,119,66),(7,78,166),(26,16,46),(40,114,124),(24,2,37),(10,70,117),(9,109,35),(14,42,61),(13,53,69),(42,37,52),(41,204,215),(18,48,107),(17,97,23),(27,38,47),(33,9,32),(44,87,93),(43,0,6),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (checkRows_sound orbitTable_ok rowChunk_5)))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 :=
  A249609OrbitProof.all_rows
