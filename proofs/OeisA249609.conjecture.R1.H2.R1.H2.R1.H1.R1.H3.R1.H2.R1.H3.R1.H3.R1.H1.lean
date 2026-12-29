import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib.Tactic

/- 下降階乗22の商を2進長除法で求め、49個の余りの周期を使って119行の桁和が偶数であることを示す。 -/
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
  (18815,364677087037,0), (22680,922608129059,0), (45360,785115023309,1), (68040,647621917559,0), (113400,372635706059,0), (136080,235142600309,0),
  (158760,97649494559,1), (177575,268431913012,0), (204120,881360197334,1), (226800,743867091584,0), (249480,606373985834,1), (272160,468880880084,1),
  (294840,331387774334,1), (317520,193894668584,0), (336335,172186738987,1), (340200,56401562834,1), (362880,977605371359,0), (430920,565126054109,0),
  (476280,290139842609,1), (495095,75941564962,1), (498960,152646736859,1), (521640,15153631109,0), (567000,798864333884,1), (589680,661371228134,0),
  (612360,523878122384,1), (635040,386385016634,0), (653855,1038393305212,0), (657720,248891910884,0), (680400,111398805134,0), (703080,1032602613659,0),
  (748440,757616402159,1), (771120,620123296409,1), (793800,482630190659,1), (812615,942148131187,1), (816480,345137084909,1), (839160,207643979159,0),
  (884520,991354681934,0), (907200,853861576184,0), (929880,716368470434,1), (952560,578875364684,0), (971375,845902957162,1), (975240,441382258934,1),
  (997920,303889153184,1), (1020600,166396047434,1), (1043280,28902941684,0), (1065960,950106750209,1), (1088640,812613644459,0), (1111320,675120538709,1),
  (1130135,749657783137,1), (1134000,537627432959,0), (1156680,400134327209,0), (1179360,262641221459,1), (1202040,125148115709,1), (1224720,1046351924234,1),
  (1247400,908858818484,1), (1270080,771365712734,1), (1288895,653412609112,0), (1292760,633872606984,0), (1315440,496379501234,0), (1338120,358886395484,0),
  (1360800,221393289734,1), (1383480,83900183984,0), (1406160,1005103992509,1), (1428840,867610886759,1), (1447655,557167435087,1), (1451520,730117781009,0),
  (1474200,592624675259,0), (1496880,455131569509,0), (1519560,317638463759,0), (1542240,180145358009,1), (1564920,42652252259,0), (1587600,963856060784,0),
  (1606415,460922261062,1), (1610280,826362955034,1), (1632960,688869849284,0), (1655640,551376743534,0), (1678320,413883637784,0), (1701000,276390532034,0),
  (1723680,138897426284,0), (1746360,1404320534,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 1280445634, [
  (2094035,482601325937,0), (2551500,967153960009,1), (2944535,725236218437,1), (8047535,25327874687,1), (12757500,519212620009,0), (13150535,403278380312,1),
  (15309000,407227285009,1), (15702035,53324208437,1), (17010000,691856678134,0), (19561500,579871343134,0), (20805035,431274714062,0), (29767500,131930003134,0),
  (33562535,837221553437,1), (34020000,304574061259,1), (34413035,1997596562,0), (34870500,985818182509,0), (35263535,244632489062,0), (38272500,477218119384,1),
  (38665535,137313209687,0), (51030000,995150293759,1), (53124035,1028529834062,0), (53581500,883164958759,1), (55282500,89935502509,0), (66339000,323238283759,0),
  (66732035,599252716562,1), (68890500,211252948759,1), (70984535,734568329687,0), (73143000,383897006884,1), (83742035,62656319687,0), (84592535,305291212187,0),
  (87601500,108599725009,1), (89695535,683241717812,1), (92247035,333287545937,1), (96106500,453887841259,1), (97350035,711238051562,0), (104611500,799175957509,0),
  (107163000,687190622509,1), (108864000,971820015634,0), (109257035,874549998437,0), (109714500,575205287509,0), (111415500,859834680634,0), (116911535,902546332187,1),
  (119920500,127263947509,1), (122472000,15278612509,0), (122865035,445272880937,0), (123715535,687907773437,1), (124173000,299908005634,1), (127968035,823223386562,1),
  (136930500,817840180009,0), (142426535,636581161562,0), (145435500,85269446884,1), (147529535,1014531667187,0), (147987000,1051142961259,1), (155184035,1042528000937,0),
  (160287035,342619657187,1), (161137535,585254549687,1), (162445500,775845679384,1), (173044535,748566496562,1), (177754500,103933669384,0), (180699035,776562830312,1),
  (183708000,561207120634,1), (186652535,319289379062,0), (190512000,621865843759,0), (190905035,454604992187,0), (191755535,697239884687,1), (196465500,1280445634,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 3769008634, [
  (4252500,176413066759,1), (4815635,907523458187,1), (5666135,72299501312,0), (5953500,461042459884,1), (13320635,100295835062,0), (14458500,806330576134,0),
  (17010000,694345241134,0), (27216000,246403901134,0), (29767500,134418566134,0), (31181135,884193180062,1), (39973500,764336075509,0), (46777500,824994798634,0),
  (56696135,618228009437,1), (64350635,646224343187,0), (65488500,722341574884,0), (68040000,610356239884,1), (69453635,1024174848812,0), (70591500,498370904884,0),
  (74556635,324266505062,1), (76257635,809536290062,1), (77108135,1052171182562,0), (89302500,395717681134,0), (94118135,515574785687,1), (102623135,786206011937,0),
  (106312500,8435064259,1), (113116500,69093787384,1), (119070000,526367238634,1), (134091635,62967390062,0), (134379000,932314078009,1), (138344135,198283003187,1),
  (145998635,226279336937,1), (147136500,372387403009,0), (153940500,433046126134,1), (157905635,389591283812,1), (158756135,632226176312,0), (159894000,890319577384,0),
  (163859135,1010176681937,0), (165847500,269734179259,0), (166698000,950978300509,0), (170100000,442378237384,1), (171513635,1038173015687,1), (175766135,95629779437,0),
  (177467135,580899564437,0), (182857500,960310411759,1), (184271135,366261005687,0), (189374135,744211511312,0), (195327635,286938060062,1), (196465500,3769008634,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 4424278699, [
  (1923935,870192179357,0), (2551500,116409613699,0), (2944535,794602078232,1), (4475435,142287501857,0), (5496035,66697400732,1), (5953500,265723393699,1),
  (7026935,492241673732,1), (8047535,416651572607,0), (8505000,377708728699,1), (10599035,766605744482,0), (11056500,489694063699,0), (12757500,564350953699,1),
  (13150535,38701066982,1), (13608000,601679398699,1), (15309000,676336288699,1), (16159500,713664733699,1), (18253535,738609410732,1), (18711000,825650068699,0),
  (21262500,937635403699,1), (22963500,1012292293699,1), (23356535,360658905107,1), (24377135,285068803982,0), (26928635,635022975857,0), (27438935,58298500607,1),
  (28459535,1060567248857,1), (28917000,195732559324,0), (29480135,984977147732,1), (30618000,270389449324,0), (31011035,332662571357,1), (33169500,382374784324,0),
  (36114035,1032570915107,1), (37644935,380256338732,0), (38272500,606345454324,1), (38665535,304666237607,0), (40824000,718330789324,0), (41217035,654620409482,0),
  (41674500,755659234324,1), (42237635,579030308357,1), (42747935,2305833107,1), (43375500,830316124324,1), (44226000,867644569324,0), (44789135,928984480232,1),
  (46320035,276669903857,0), (47850935,702214176857,0), (48478500,1054286794324,0), (48871535,626624075732,0), (54432000,237727059949,0), (54995135,173083468982,1),
  (56133000,312383949949,0), (56526035,598627741982,0), (56983500,349712394949,0), (58684500,424369284949,1), (59077535,948581913857,1), (59535000,461697729949,1),
  (60608435,296267337482,1), (61629035,220677236357,1), (63787500,648339954949,1), (65201135,495041307107,1), (66339000,760325289949,0), (66732035,920585580107,1),
  (67189500,797653734949,0), (68262935,268271003732,0), (68890500,872310624949,0), (69741000,909639069949,1), (71442000,984295959949,1), (71835035,542635074482,0),
  (72292500,1021624404949,0), (72855635,467044973357,0), (73993500,18422445574,1), (74386535,892589246357,0), (74844000,55750890574,1), (77395500,167736225574,0),
  (78468935,590228841857,1), (79489535,514638740732,0), (79947000,279721560574,1), (80510135,439048639607,1), (82041035,864592912607,1), (82498500,391706895574,0),
  (84592535,136688235107,1), (85050000,503692230574,0), (86751000,578349120574,0), (87144035,486642406982,0), (89302500,690334455574,0), (89695535,836596578857,1),
  (90716135,761006477732,0), (91226435,184282002482,0), (91854000,802319790574,1), (92247035,108691901357,0), (92704500,839648235574,0), (94405500,914305125574,0),
  (94798535,458646073232,1), (96957000,1026290460574,1), (97350035,808600245107,1), (97807500,1063618905574,0), (98370635,733010143982,0), (99508500,60416946199,0),
  (99901535,80695567607,0), (100359000,97745391199,1), (100922135,5105466482,0), (101432435,506239840607,1), (102060000,172402281199,1), (102910500,209730726199,0),
  (104611500,284387616199,0), (105462000,321716061199,0), (106535435,128289334982,0), (107163000,396372951199,0), (107556035,52699233857,1), (108013500,433701396199,0),
  (109714500,508358286199,0), (110107535,402653405732,1), (112266000,620343621199,1), (112659035,752607577607,1), (113116500,657672066199,1), (114189935,100293001232,0),
  (115210535,24702900107,1), (115668000,769657401199,0), (117369000,844314291199,0), (118219500,881642736199,0), (118782635,299066970857,0), (119920500,956299626199,1),
  (120771000,993628071199,0), (121844435,72296667482,1), (122472000,1068284961199,1), (123885635,998975314607,0), (124395935,422250839357,0), (125416535,346660738232,0),
  (126437135,271070637107,1), (126947435,772205011232,0), (127968035,696614910107,1), (130126500,326382116824,1), (130519535,1046569081982,0), (130977000,363710561824,1),
  (132050435,394254505607,1), (133071035,318664404482,0), (135229500,550352786824,1), (136080000,587681231824,0), (137153435,16303999982,1), (137781000,662338121824,1),
  (138174035,1018572748232,0), (140332500,774323456824,1), (142884000,886308791824,1), (143734500,923637236824,1), (144297635,565032141482,1), (148380035,262671736982,1),
  (148837500,69749057449,1), (150538500,144405947449,0), (150931535,612625908857,0), (151389000,181734392449,1), (153940500,293719727449,1), (154503635,886989979607,0),
  (155641500,368376617449,0), (156034535,234675403232,1), (157565435,660219676232,0), (158193000,480361952449,1), (158586035,584629575107,0), (159043500,517690397449,0),
  (159606635,509039473982,0), (160116935,1010173848107,0), (160744500,592347287449,1), (161595000,629675732449,0), (162158135,858993645857,0), (165219935,632223342482,0),
  (166240535,556633241357,1), (166698000,853646402449,1), (168399000,928303292449,1), (168792035,906587413232,0), (169249500,965631737449,0), (170950500,1040288627449,0),
  (171343535,178682735732,1), (171801000,1077617072449,0), (172364135,103092634607,1), (173895035,528636907607,1), (174352500,111743558074,1), (176053500,186400448074,0),
  (176446535,878591079482,0), (177467135,803000978357,1), (177977435,226276503107,0), (178605000,298385783074,0), (179455500,335714228074,0), (180018635,75096300857,1),
  (181549535,500640573857,1), (183708000,522356453074,0), (184101035,850594745732,0), (184558500,559684898074,0), (187110000,671670233074,0), (188183435,548234341232,1),
  (188811000,746327123074,0), (190224635,397054138982,0), (191362500,858312458074,1), (191755535,822598411982,0), (192213000,895640903074,1), (193914000,970297793074,1),
  (194307035,94693734482,1), (194764500,1007626238074,0), (196465500,4424278699,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1077858849375, 10596586808, [
  (2264135,393310363969,1), (5953500,631181984933,0), (6804000,873816877433,1), (14458500,901813211183,0), (23526635,486631476469,0), (28629635,724600313344,1),
  (32319000,607851706808,1), (40536635,561288366469,0), (57834000,341886536183,0), (64350635,234664472719,1), (65488500,369882869933,1), (70304135,691937923969,0),
  (70591500,747833375558,0), (72005135,52688303344,0), (73706135,491297532094,1), (74556635,710602146469,1), (75694500,47925031808,1), (76257635,71352525844,1),
  (77108135,290657140219,1), (77395500,533194816808,0), (78246000,775829709308,0), (79659635,948570983344,0), (95256000,239233312433,1), (103473635,621947089594,0),
  (103761000,509864538683,1), (107726135,640611312094,1), (112829135,878580148969,1), (115380635,458635142719,0), (135229500,864484766183,1), (139482000,999800379308,1),
  (145998635,808589314594,0), (147136500,1027796713058,1), (147699635,169339693969,1), (151101635,1046558151469,1), (153653135,626613145219,0), (159043500,113249810558,0),
  (159894000,355884703058,0), (164997000,733835208683,0), (172651500,761831542433,1), (176904000,897147155558,1), (178605000,304558091183,1), (181719635,318653473969,0),
  (184271135,976567317094,0), (185409000,89919532433,0), (186822635,556622310844,0), (190512000,467870038058,1), (195327635,593950755844,1), (196465500,10596586808,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 13826950759, [
  (1701000,298456343884,1), (4252500,186471008884,1), (12129935,944748213062,0), (14458500,816388518259,0), (24664500,368447178259,1), (27216000,256461843259,1),
  (38495435,921417934937,1), (39973500,774394017634,1), (44448935,464144483687,1), (48701435,599460096812,0), (59535000,275126065759,1), (64010435,655452764312,1),
  (82498500,345116900134,1), (86751000,517760958259,1), (86973935,739441765562,0), (89302500,405775623259,0), (94628435,767438099312,1), (96106500,466434346384,0),
  (99731435,67529755562,1), (102282935,795434433062,1), (103761000,130478341384,0), (104611500,811722462634,1), (108864000,984366520759,1), (112488935,473476594937,0),
  (116518500,648410515759,1), (120143435,501472928687,1), (126947435,286834369937,0), (127797935,529469262437,1), (131827500,1054357355134,1), (133751435,72195811187,1),
  (134379000,942372020134,0), (138854435,450146316812,1), (140332500,321786622009,1), (140555435,935416101812,0), (144807935,1070731714937,0), (145658435,235507758062,0),
  (147136500,382445345134,1), (148837500,667074738259,0), (156714935,156184812437,1), (158415935,641454597437,1), (163518935,1019405103062,1), (169472435,562131651812,1),
  (170100000,452436179509,1), (171173435,1047401436812,0), (175203000,228465509509,1), (182857500,970368353884,0), (189033935,753439932437,0), (189661500,1031027077009,0),
  (190734935,160850868062,1), (196465500,13826950759,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (1077858849375, 31956752558, [
  (7654500,59953086308,1), (12757500,437903591933,0), (13830935,179086565719,1), (15309000,87949420058,1), (15531935,617695794469,1), (16382435,837000408844,1),
  (18083435,197750788219,0), (18933935,417055402594,1), (25515000,843850431308,1), (29139935,892993076344,1), (29990435,34438841344,0), (31691435,473048070094,1),
  (33169500,871846765058,0), (39973500,657208206308,0), (40824000,899843098808,0), (46777500,442569647558,0), (51880500,820520153183,1), (52103435,347064568219,0),
  (53581500,227931088808,0), (54654935,1004978411344,1), (57834000,363246701933,0), (58056935,804338019469,1), (58684500,605881594433,0), (69741000,526558648808,1),
  (71442000,1011828433808,0), (76545000,311920090058,1), (82498500,932505488183,0), (84199500,339916423808,0), (93777935,314402178844,0), (98030435,333066401344,0),
  (100581935,990980244469,1), (101432435,132426009469,1), (102060000,45954919433,0), (103761000,531224704433,1), (105684935,151090231969,1), (108236435,809004075094,1),
  (121621500,237263200058,0), (138854435,81099397594,1), (140555435,519708626344,0), (143106935,99763620094,0), (143957435,319068234469,1), (147359435,118427842594,0),
  (147987000,213932921933,1), (153940500,834518320058,0), (158193000,969833933183,1), (169472435,431053569469,0), (173502000,1025826600683,0), (177126935,249077400094,1),
  (187332935,725015073844,1), (196465500,31956752558,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (1077858849375, 42533145308, [
  (850500,285168037808,0), (5953500,663118543433,1), (6804000,905753435933,1), (12757500,448479984683,0), (14001035,345820286719,1), (14458500,933749769683,0),
  (14851535,565124901094,1), (15702035,784429515469,0), (17403035,145179894844,1), (20412000,476476318433,0), (23356535,602453346094,1), (24207035,821757960469,1),
  (24664500,611791931558,0), (25057535,1041062574844,0), (25908035,182508339844,1), (27216000,261837759683,0), (29310035,1059726797344,1), (31861535,639781791094,0),
  (38272500,182514814058,0), (44226000,803100212183,0), (50179500,345826760933,1), (51423035,294493674844,0), (55675535,313157897344,0), (56133000,966412159058,1),
  (58684500,616457987183,1), (59077535,112517505469,1), (62937000,751773600308,1), (65031035,569790956719,1), (66732035,1008400185469,0), (67582535,149845950469,0),
  (69283535,588455179219,0), (70591500,779769934058,1), (71442000,1022404826558,1), (76545000,322496482808,0), (87601500,243173537183,0), (95256000,271169870933,1),
  (95649035,919745128594,1), (98200535,499800122344,1), (100752035,79855116094,0), (102060000,56531312183,0), (102453035,518464344844,1), (102910500,299166204683,0),
  (107163000,434481817808,1), (108013500,677116710308,1), (109257035,117183561094,1), (113967000,219843259058,0), (121621500,247839592808,0), (130519535,210504673594,0),
  (131370035,429809287969,1), (132220535,649113902344,1), (133921535,9864281719,0), (134379000,653786432183,1), (138174035,28528504219,0), (138631500,789102045308,1),
  (139875035,467137732969,0), (141183000,439147873433,1), (142426535,47192726719,1), (152239500,359824927808,1), (157342500,737775433433,1), (159894000,387821261558,1),
  (171343535,1036396519219,1), (174745535,835756127344,1), (178147535,635115735469,1), (179455500,579129542183,1), (180699035,215170729219,0), (184558500,957080047808,1),
  (184951535,233834951719,0), (185802035,453139566094,0), (187503035,891748794844,1), (189204035,252499174219,0), (191362500,742441489058,1), (192213000,985076381558,1),
  (195615000,877757102183,1), (196465500,42533145308,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1077858849375, 44311847509, [
  (1701000,328941240634,0), (5496035,674428057187,1), (10206000,674229356884,1), (11449535,217154605937,0), (17403035,837740004062,0), (23356535,380466552812,1),
  (25908035,30512380937,0), (29767500,174961405009,1), (30160535,165827994062,0), (35721000,632234856259,0), (37815035,193824327812,0), (38665535,436459220312,0),
  (43768535,814409725937,1), (46777500,865537637509,0), (51030000,1038181695634,1), (53581500,926196360634,0), (54825035,735086780312,1), (55282500,132966904384,0),
  (59535000,305610962509,1), (62479535,763083114062,1), (69283535,548444555312,1), (69741000,935528471884,1), (70134035,791079447812,0), (74386535,926395060937,1),
  (75237035,91171104062,0), (76545000,996187195009,0), (78246000,202957738759,0), (81190535,711756502187,1), (86751000,548245855009,0), (88845035,739752835937,0),
  (101602535,67840825937,0), (103761000,160963238134,0), (104611500,842207359384,1), (105855035,203156439062,1), (106312500,48977903134,1), (108406535,931061116562,1),
  (108864000,1014851417509,1), (119463035,851738170937,1), (124566035,151829827187,1), (127117535,879734504687,0), (130126500,800212858759,1), (136080000,179627460634,0),
  (138631500,67642125634,1), (140332500,352271518759,0), (146679035,1071042785312,0), (148837500,697559635009,0), (149688000,300944906884,1), (151782035,371134441562,1),
  (153090000,870203693134,1), (157342500,1042847751259,0), (158586035,156495882812,1), (159436535,399130775312,0), (159894000,930862416259,1), (162838535,291811495937,0),
  (163689035,534446388437,1), (164539535,777081280937,0), (166698000,991521139384,1), (169642535,77172937187,1), (170493035,319807829687,0), (170950500,86306348134,0),
  (174352500,655565134384,1), (175203000,258950406259,0), (176446535,940393227812,0), (176904000,543579799384,0), (178147535,347804163437,0), (178605000,828209192509,0),
  (183708000,604238522509,0), (184101035,968389561562,0), (188353535,25846325312,1), (189661500,1061511973759,1), (190905035,753751002812,0), (192213000,949526638759,0),
  (195615000,440926575634,0), (196465500,44311847509,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1077858849375, 93341306558, [
  (11907000,256653253433,0), (14851535,35268362344,1), (15702035,254572976719,1), (16552535,473877591094,0), (18253535,912486819844,0), (19561500,284649587183,0),
  (22506035,931151042344,0), (23356535,72596807344,0), (25057535,511206036094,1), (25515000,905234985308,1), (25908035,730510650469,1), (29767500,1040550598433,1),
  (30618000,205326641558,1), (37422000,1068546932183,0), (38272500,233322975308,1), (43375500,611273480933,1), (48478500,989223986558,1), (50572535,623191371094,1),
  (51030000,639269814683,1), (52273535,1061800599844,0), (53974535,422550979219,1), (56133000,1017220320308,0), (59077535,660519816094,0), (60778535,21270195469,1),
  (61629035,240574809844,1), (63330035,679184038594,0), (66732035,478543646719,1), (68890500,345308310308,1), (69741000,587943202808,1), (70591500,830578095308,0),
  (73993500,723258815933,0), (88452000,536616590933,1), (99051035,189248197969,0), (102060000,107339473433,0), (104154035,427217034844,0), (106312500,242655086558,0),
  (119070000,648601925933,0), (119920500,891236818433,1), (125023500,191328474683,0), (127575000,919233152183,0), (130519535,758506984219,1), (132220535,119257363594,0),
  (132678000,219324808433,0), (133071035,338561977969,1), (139875035,1015140043594,0), (140725535,156585808594,0), (144585000,382636755308,0), (148380035,1052468488594,0),
  (152239500,410633089058,0), (158193000,1031218487183,1), (159043500,195994530308,1), (163296000,331310143433,0), (168792035,926484986719,0), (170493035,287235366094,1),
  (173044535,945149209219,0), (173895035,86594974219,0), (175596035,525204202969,0), (176446535,744508817344,1), (177754500,144667918433,1), (178998035,324563811094,0),
  (182857500,522618424058,0), (185802035,1001141876719,0), (186652535,142587641719,0), (190512000,550614757808,0), (195615000,928565263433,1), (196465500,93341306558,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3233576548125, 11684628061, [
  (14851535,2487858268823,1), (17860500,1971427990561,1), (22506035,1186028749448,0), (25057535,1829944425698,1), (26195400,1376972503936,1), (35263535,1172030582573,1),
  (35721000,697594804936,0), (42577835,1940063338448,0), (44055900,103139318311,1), (45129335,2583979014698,1), (50232335,638233819073,0), (53581500,2657338167436,1),
  (55335335,1926065171573,0), (68433035,3075781277573,1), (71442000,1383504981811,0), (78639035,2417867434448,1), (79776900,789049495186,0), (81190535,3061783110698,1),
  (88504835,596239318448,0), (89302500,109671796186,1), (107163000,2069415158686,0), (115497900,1474959672061,0), (133358400,201126486436,0), (142426535,2347876600073,0),
  (142884000,2755325335561,1), (149740835,3115909355948,1), (150081035,1046047080698,0), (152292335,526248484073,1), (152632535,1689962756948,1), (155184035,2333878433198,1),
  (157395335,1814079836573,1), (172704335,2443997345948,1), (178605000,207658964311,0), (186939900,2846780025811,0), (188353535,1004052580073,0), (196465500,2167402326811,0),
  (201111035,990054413198,0), (203662535,1633970089448,0), (210976835,2402002845323,1), (213868535,976056246323,0), (214326000,893569141186,1), (216079835,456257649698,0),
  (222660900,299113654561,1), (232186500,2853312503686,1), (249589535,290146069448,0), (250047000,1579479318061,1), (254692535,1577977421948,0), (258381900,985023831436,1),
  (267450035,1563979255073,0), (269661335,1044180658448,0), (270001535,2207894931323,0), (279867335,386266815323,1), (287521835,2318013844073,1), (294102900,1670934008311,1),
  (303628500,991556309311,0), (313377035,220155235073,1), (321489000,2951299671811,1), (329823900,2356844185186,1), (343654835,316275980948,1), (347684400,1083010999561,1),
  (357210000,403633300561,1), (361855535,2753823439448,0), (364407035,164162567573,1), (366958535,808078243823,1), (375070500,2363376663061,0), (379716035,794080076948,1),
  (383405400,1768921176436,0), (392931000,1089543477436,1), (394684835,260283313448,1), (401265900,495087990811,1), (409993835,890200822823,1), (410791500,3049286839936,0),
  (419126400,2454831353311,1), (423091535,2039916928823,1), (428194535,94171733198,1), (433297535,1382003085698,1), (443503535,724089242573,0), (446512500,501620468686,0),
  (448266335,848206322198,1), (450817835,1492121998448,0), (454847400,3140741530186,0), (468678335,2765955184073,1), (471229835,176294312198,1), (472707900,1866908344561,1),
  (481776035,682094741948,1), (482233500,1187530645561,0), (484327535,1326010418198,0), (486879035,1969926094448,0), (497085035,1312012251323,0), (499636535,1955927927573,1),
  (500094000,3147274008061,0), (501847835,1436129330948,1), (504739535,10182731948,0), (517954500,1873440822436,1), (535815000,599607636811,0), (537909035,1913933426948,0),
  (553675500,2559350999311,1), (558321035,598105740698,1), (560872535,1242021416948,1), (562010400,1964895512686,0), (570738335,2653969849073,1), (571536000,1285517813686,0),
  (575841335,708224653448,0), (586047335,50310810323,1), (589396500,11684628061,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (3233576548125, 20313814789, [
  (8047535,1288574908727,1), (9238235,1706653492727,1), (10376100,1427596191289,1), (17860500,216288151039,1), (18030600,1511585192539,1), (25908035,1092600572477,0),
  (27098735,1510679156477,0), (30618000,356269819789,0), (48478500,552244156039,1), (56133000,636233157289,1), (61629035,700651899977,0), (62819735,1118730483977,1),
  (79266600,2183497202539,0), (79489535,504677563727,0), (80680235,922756147727,0), (86751000,972189162289,1), (98540735,726781811477,0), (99508500,1112170831039,1),
  (99678600,2407467872539,0), (109714500,1224156166039,0), (115210535,112728891227,0), (117539100,2603442208789,1), (134261735,334833138977,1), (135399600,2799416545039,0),
  (147987000,1644101172289,1), (148157100,2939398213789,1), (153090000,1700093839789,0), (155641500,1728090173539,1), (160744500,1784082841039,0), (168792035,2758382430602,0),
  (178605000,1980057177289,0), (186652535,2562408094352,1), (187843235,2980486678352,0), (205703735,2784512342102,1), (209393100,377733675664,0), (216877500,2400002183539,1),
  (222373535,2170459421852,1), (240234035,1974485085602,1), (241424735,2392563669602,0), (247495500,2735958188539,1), (260253000,2875939857289,1), (260423100,937660350664,1),
  (275955035,1582536413102,1), (291041100,1273616355664,1), (293815535,1386562076852,0), (295006235,1804640660852,0), (298525500,62308315414,0), (308731500,174293650414,1),
  (308901600,1469590691914,1), (311676035,1190587740602,0), (326762100,1665565028164,0), (329536535,994613404352,0), (330727235,1412691988352,0), (339519600,1805546696914,0),
  (347397035,798639068102,1), (348587735,1216717652102,0), (352107000,650231324164,0), (354658500,678227657914,0), (364864500,790212992914,1), (370137600,2141502701914,0),
  (384308735,824768979602,1), (400978535,210716059352,1), (402169235,628794643352,0), (403307100,2505455040664,0), (416064600,2645436709414,1), (418839035,14741723102,0),
  (420029735,432820307102,0), (420997500,1406132335414,0), (436699535,3052343934977,1), (437890235,236845970852,0), (439028100,2897403713164,1), (446512500,1686095672914,0),
  (446682600,2981392714414,0), (451615500,1742088340414,1), (454560035,2856369598727,1), (459270000,1826077341664,1), (477300600,83772171289,0), (482233500,2078044345414,0),
  (484785000,2106040679164,1), (489888000,2162033346664,1), (490281035,2464420926227,0), (500264100,335739175039,0), (507918600,419728176289,1), (508141535,2268446589977,1),
  (509332235,2686525173977,1), (525609000,2553982019164,0), (538366500,2693963687914,1), (558948600,979654851289,0), (561723035,1680523581227,1), (562913735,2098602165227,1),
  (568984500,3029919692914,0), (576639000,3113908694164,1), (576809100,1175629187539,1), (581742000,3169901361664,0), (581912100,1231621855039,0), (589396500,20313814789,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (3233576548125, 88749297289, [
  (8557835,424110336602,1), (12757500,228730966039,1), (27609035,646214584352,0), (38102400,2446973810164,1), (45469535,450240248102,0), (45927000,592683304789,0),
  (63787500,788657641039,1), (68720400,2782929815164,0), (79999835,2873789539727,0), (86751000,1040624644789,0), (89302500,1068620978539,0), (94405500,1124613646039,0),
  (99051035,3095893787477,1), (99338400,3118885820164,0), (99508500,1180606313539,1), (101889900,3146882153914,0), (115720835,2481840867227,1), (116911535,2899919451227,0),
  (119750400,109279942039,0), (119920500,1404576983539,1), (132678000,1544558652289,1), (133581335,2285866530977,0), (134772035,2703945114977,1), (142884000,1656543987289,0),
  (145265400,389243279539,1), (150368400,445235947039,0), (152632535,2507970778727,1), (163296000,1880514657289,1), (169302335,1893917858477,1), (170493035,2311996442477,0),
  (173502000,1992499992289,0), (175883400,725199284539,1), (186259500,2132481661039,1), (188811000,2160477994789,1), (198846900,977166288289,0), (205023335,1501969185977,1),
  (206214035,1920047769977,1), (219429000,2496433999789,1), (222883835,1305994849727,0), (224074535,1724073433727,0), (229464900,1313122293289,0), (237119400,1397111294539,0),
  (237289500,2692408336039,0), (241935035,1528099097477,1), (242392500,2748401003539,1), (255150000,2888382672289,0), (259795535,1332124761227,0), (267737400,1733067299539,0),
  (267907500,3028364341039,0), (276465335,718071840977,0), (277656035,1136150424977,0), (280665000,3168346009789,0), (295516535,940176088727,0), (306009900,2153012305789,1),
  (306180000,214732799164,1), (313377035,744201752477,0), (324040500,410707135414,0), (330046835,130148832227,0), (331237535,548227416227,1), (347004000,662674139164,1),
  (349555500,690670472914,0), (354488400,2684942647039,0), (359761500,802655807914,1), (365767835,2971776707852,1), (366958535,156278743727,1), (367245900,2824924315789,1),
  (367416000,886644809164,1), (374900400,2908913317039,0), (380173500,1026626477914,0), (384819035,3193880955602,0), (398034000,1222600814164,0), (402679535,2997906619352,1),
  (403137000,1278593481664,0), (419349335,2383853699102,0), (420540035,2801932283102,0), (423378900,207267110164,1), (437209835,2187879362852,1), (441239400,403241446414,1),
  (455070335,1991905026602,1), (456261035,2409983610602,0), (461651400,627212116414,0), (461821500,1922509157914,1), (466924500,1978501825414,0), (471857400,739197451414,1),
  (474121535,2214009274352,0), (474408900,767193785164,1), (484785000,2174476161664,1), (490791335,1599956354102,0), (491982035,2018034938102,0), (497372400,1019160788914,1),
  (505026900,1103149790164,0), (509842535,1822060601852,1), (515232900,1215135125164,1), (527703035,1626086265602,1), (540918000,2790395504164,0), (544372835,1012033345352,1),
  (545563535,1430111929352,1), (558778500,2986369840414,1), (562233335,816059009102,1), (563424035,1234137593102,0), (571536000,3126351509164,0), (576639000,3182344176664,0),
  (580093835,620084672852,1), (589226400,2027028803914,1), (589396500,88749297289,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (3233576548125, 164109111811, [
  (8047535,259039031948,0), (17860500,2123852474311,1), (53581500,2809762651186,0), (56526035,2792707236323,0), (61629035,846962040698,1), (71442000,1535929465561,1),
  (76938035,1476879550073,1), (80967600,856551766561,1), (97690235,1324766136698,0), (98828100,2816295129061,1), (100241735,1968681812948,1), (102793235,2612597489198,1),
  (107163000,2221839642436,0), (107896235,666852293573,1), (115210535,1434885049448,1), (116688600,1542461943436,0), (125023500,948006456811,1), (125416535,776971206323,0),
  (130519535,2064802558823,1), (152409600,2228372120311,1), (153823235,2556604821698,1), (160744500,1633916633686,0), (161477735,1254775302323,0), (170270100,954538934686,1),
  (178605000,360083448061,0), (184101035,2652725567573,0), (186652535,63064695698,0), (188130600,2914282297186,1), (191755535,1350896048198,0), (205991100,1640449111561,1),
  (214326000,1045993624936,0), (222713735,540868791698,1), (223851600,366615925936,0), (232186500,3005736987436,1), (240234035,650987704448,0), (247888535,2582734733198,1),
  (259572600,1052526102811,0), (267907500,458070616186,1), (268640735,2430621319823,0), (285768000,2417813978686,1), (291264035,594995036948,1), (301470035,3170657741948,0),
  (313154100,464603094061,0), (314227535,3156659575073,0), (321489000,3103724155561,0), (322222235,3018544328573,0), (329876735,1716714809198,0), (344845535,1182918045698,1),
  (347397035,1826833721948,0), (347737235,2990547994823,0), (352500035,3114665074448,1), (355051535,525004202573,1), (360154535,1812835555073,1), (366735600,3110256633436,1),
  (370360535,1154921711948,0), (375070500,2515801146811,1), (383458235,2304637817948,0), (384596100,1836423447811,0), (392931000,1241967961186,0), (398767235,2934555327323,0),
  (401318735,344894455448,1), (402456600,562590262186,0), (406421735,1632725807948,1), (408633035,1112927211323,1), (411184535,1756842887573,0), (413736035,2400758563823,0),
  (420317100,2522333624686,0), (421390535,1098929044448,0), (423942035,1742844720698,0), (428652000,1927878138061,0), (438177600,1248500439061,0), (442142735,946815631073,1),
  (446512500,654044952436,0), (460003235,2220648816698,1), (462214535,1700850220073,0), (464373000,2613788314936,1), (464766035,2344765896323,1), (467317535,2988681572573,0),
  (473898600,1934410615936,0), (474972035,1686852053198,0), (477523535,2330767729448,0), (505930235,876824796698,0), (508481735,1520740472948,0), (513584735,2808571825448,0),
  (527480100,1346487607186,1), (535815000,752032120561,1), (553675500,2711775483061,0), (559511735,1464747805448,0), (567166235,162918286073,1), (571536000,1437942297436,1),
  (579923735,148920119198,0), (581061600,758564598436,1), (582135035,2862698070698,0), (584686535,273037198823,1), (585026735,1436751471698,0), (589396500,164109111811,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (14012165041875, 97120836209, [
  (2094035,13483998286912,0), (5103000,7194191441834,1), (5496035,1412912385037,1), (10599035,4324531095037,1), (12300035,5295070665037,1), (15702035,7236149805037,1),
  (17403035,8206689375037,0), (22506035,11118308085037,0), (32319000,7679461226834,0), (34870500,4221914008709,0), (36114035,4870459603162,1), (37422000,764366790584,1),
  (37815035,5840999173162,1), (39973500,11318984614334,1), (45076500,4403890178084,1), (50179500,11500960783709,0), (51030000,1007001683084,1), (52731000,8043413565584,0),
  (53581500,11561619506834,1), (57834000,1128319129334,0), (59077535,3960578756287,0), (66339000,8286048458084,1), (68890500,4828501239959,0), (69283535,9783816176287,1),
  (71442000,1370954021834,0), (72292500,4889159963084,1), (76545000,8468024627459,1), (87144035,5962316619412,1), (88845035,6932856189412,1), (90546035,7903395759412,0),
  (93555000,8771318243084,1), (93948035,9844474899412,0), (98658000,1856223806834,0), (102453035,685007707537,0), (104154035,1655547277537,0), (107556035,3596626417537,1),
  (108864000,2038199976209,1), (109257035,4567165987537,0), (111415500,12592817799959,0), (121621500,12774793969334,1), (122014535,11846212762537,1), (125023500,12835452692459,0),
  (125416535,13787291902537,0), (127117535,745666430662,1), (130126500,5920358256209,1), (140725535,8509982990662,1), (142426535,9480522560662,1), (143734500,6162993148709,1),
  (157342500,6405628041209,0), (157735535,4203213648787,1), (158586035,4688483433787,0), (161988035,6629562573787,1), (162445500,13502698646834,1), (165390035,8570641713787,0),
  (170100000,3130056992459,1), (175203000,10227127598084,1), (175596035,381714091912,1), (178605000,10287786321209,0), (178998035,2322793231912,1), (180699035,3293332801912,0),
  (183708000,3372691884959,1), (184101035,5234411941912,1), (186259500,13927309708709,0), (190905035,9116570221912,0), (193914000,3554668054334,1), (196465500,97120836209,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (14012165041875, 105208665959, [
  (5953500,10720485212834,1), (10206000,287184835334,1), (10769135,1877962595662,1), (16159500,10902461382209,1), (20975135,7701200015662,0), (27216000,590478450959,1),
  (34870500,4230001838459,1), (44789135,7276588953787,1), (45076500,4411978007834,0), (47628000,954430789709,0), (59247635,1514010256912,1), (62649635,3455089396912,1),
  (69453635,7337247676912,1), (74556635,10248866386912,0), (91003500,12236953290959,1), (92417135,6427366830037,0), (93555000,8779406072834,0), (98658000,1864311636584,1),
  (101209500,12418929460334,1), (104324135,13221143820037,1), (106312500,5503835024084,1), (107726135,1150057918162,1), (108864000,2046287805959,0), (111128135,3091137058162,1),
  (111415500,12600905629709,0), (112829135,4061676628162,1), (116231135,6002755768162,0), (117932135,6973295338162,1), (119070000,2228263975334,1), (123035135,9884914048162,0),
  (130689635,240177071287,1), (135229500,13025516691584,0), (135792635,3151795781287,1), (140895635,6063414491287,1), (142884000,2652875037209,0), (157905635,1756645149412,0),
  (159043500,13450127753459,1), (162445500,13510786476584,1), (164709635,5638803429412,1), (164997000,10053239258459,1), (170663135,9035691924412,0), (172651500,13692762645959,0),
  (179168135,13888389774412,0), (180306000,3320120991584,1), (188811000,10477850320334,1), (189374135,5699462152537,1), (194477135,8611080862537,1), (196465500,105208665959,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (14012165041875, 221314326628, [
  (4815635,5064579756479,0), (10206000,12049765336003,1), (16159500,1434488789128,0), (20975135,1849667430854,1), (22113000,4831377284128,1), (24377135,1910326153979,1),
  (26928635,12464943977729,0), (33169500,7136408762878,0), (34020000,11625154274128,0), (34583135,2092302323354,0), (35721000,6590480254753,0), (42237635,5731825710854,1),
  (50742635,12889555039604,1), (51030000,3314909206003,1), (58397135,2516913385229,1), (64350635,13132189932104,1), (68603135,2698889554604,0), (74556635,13314166101479,0),
  (85613135,3002183170229,1), (86751000,9684075134128,1), (93267635,6641706557729,1), (96106500,3011615590378,0), (103473635,6823682727104,1), (104611500,5862575577253,1),
  (106025135,3366135508979,0), (119920500,2587004528503,1), (137781000,12777670013503,1), (143734500,2162393466628,1), (145435500,11139884489128,0), (149400635,636492968354,1),
  (151952135,11191110792104,0), (153090000,9502098964753,0), (155641500,8956170456628,1), (157055135,4276016355854,0), (159606635,818469137729,1), (163296000,7318384932253,0),
  (164709635,7915539743354,0), (167261135,4457992525229,0), (169812635,1000445307104,0), (170950500,5680599407878,1), (173502000,5134670899753,1), (176904000,9077487902878,1),
  (177467135,4639968694604,0), (178605000,4042813883503,0), (179455500,8531559394753,0), (182857500,12474376397878,1), (193626635,1425056368979,1), (196465500,221314326628,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (14012165041875, 423510070378, [
  (393035,12857203720604,1), (2551500,13889746604128,1), (2944535,9399656502479,0), (7654500,12797889587878,1), (8505000,3274470057253,0), (10206000,12251961079753,0),
  (13150535,9581632671854,0), (16552535,9642291394979,1), (17860500,10614175555378,0), (21655535,2727196958729,0), (23814000,14011064050378,1), (25515000,8976390031003,0),
  (35263535,2969831851229,0), (35721000,6792675998503,1), (41674500,10189564493503,1), (45927000,4608961966003,0), (48871535,3212466743729,1), (51030000,3517104949753,0),
  (53974535,10309537349354,1), (56983500,6913993444753,1), (61236000,1333390917253,0), (61629035,13949060736854,0), (66732035,7033966300604,0), (68890500,13707770434753,0),
  (70134035,7094625023729,0), (70591500,8673096415378,0), (75237035,179530587479,1), (77788535,10734148411229,0), (79096500,11524056402253,1), (85443035,361506756854,1),
  (86751000,9886270877878,1), (87994535,10916124580604,1), (88452000,4851596858503,1), (90153000,13829087881003,0), (93097535,4001030144354,0), (96957000,7702556845378,1),
  (108013500,10007588324128,0), (118219500,7823874291628,0), (120313535,4486299929354,0), (122865035,1028752711229,1), (125416535,11583370534979,0), (125874000,6186088767253,0),
  (127968035,8125823316854,0), (133071035,1210728880604,0), (133528500,4548303242878,1), (138174035,8307799486229,1), (139024535,11826005427479,0), (140725535,4850252268104,0),
  (141576035,8368458209354,1), (143734500,2364589210378,0), (145435500,11342080232878,1), (145828535,11947322873729,1), (153090000,9704294708503,0), (154333535,5092887160604,0),
  (156885035,1635339942479,0), (159436535,12189957766229,1), (160287035,1695998665604,1), (161595000,12555254695378,1), (164539535,5274863329979,1), (169249500,10917469171003,1),
  (181549535,5578156945604,1), (184558500,7641898122253,0), (186652535,12675227551229,0), (187110000,7095969614128,0), (188811000,2061295594753,0), (196465500,423510070378,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (14012165041875, 567562933334, [
  (222935,2248654792537,1), (2551500,11122180757084,1), (8727935,7101352642537,0), (13608000,810197825834,0), (13830935,10012971352537,1), (15531935,10983510922537,0),
  (24036935,1824043730662,0), (24664500,4510379936459,0), (29139935,4735662440662,1), (35721000,8210562047084,1), (36794435,9103090505662,0), (38272500,4753014828959,1),
  (40196435,11044169645662,1), (40824000,1295467610834,0), (41897435,12014709215662,0), (42525000,8331879493334,1), (45299435,13955788355662,0), (47000435,914162883787,1),
  (48478500,4934990998334,0), (58684500,5116967167709,0), (63787500,12214037773334,0), (67189500,12274696496459,0), (67412435,12560637723787,1), (69113435,13531177293787,1),
  (72515435,1460091391912,1), (74844000,1902054842084,1), (90375935,11650756876912,1), (93777935,13591836016912,1), (98880935,2491289685037,1), (100581935,3461829255037,1),
  (102060000,2387324627084,1), (107385935,7343987535037,1), (108864000,2508642073334,1), (112266000,2569300796459,0), (113339435,10740876030037,1), (117369000,9666371402084,0),
  (118442435,13652494740037,1), (125246435,3522487978162,0), (128425500,13366553512709,1), (130126500,6390800353334,0), (149688000,3236546750834,1), (151611935,4553686271287,0),
  (162445500,13973140743959,0), (166920935,13288542401287,0), (173502000,3661157812709,1), (178605000,10758228418334,1), (181156500,7300681200209,1), (187332935,10922852199412,1),
  (191362500,7482657369584,1), (196465500,567562933334,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (14012165041875, 878944378709, [
  (1701000,7915356261209,0), (2094035,10478021563162,0), (2551500,11433562202459,0), (10206000,1060920548084,0), (14001035,3259633511287,0), (15309000,8157991153709,0),
  (17403035,5200712651287,0), (19104035,6171252221287,0), (22506035,8112331361287,1), (30160535,12479759426287,1), (36964535,2349752664412,0), (39123000,8582602215584,1),
  (42525000,8643260938709,1), (43768535,6231910944412,1), (48871535,9143529654412,1), (49329000,8764578384959,1), (52731000,8825237108084,0), (57376535,13996227504412,1),
  (59077535,954602032537,0), (60385500,12464760495584,0), (62479535,2895681172537,1), (62937000,9007213277459,0), (65881535,4836760312537,1), (70591500,12646736664959,0),
  (73143000,9189189446834,1), (75237035,10174727947537,1), (80340035,13086346657537,0), (81648000,2334753733709,0), (85443035,1985800325662,1), (87601500,12950030280584,1),
  (88845035,3926879465662,0), (91854000,2516729903084,1), (92704500,6034935844334,1), (100359000,9674459231834,1), (102453035,11691196025662,0), (102910500,6216912013709,1),
  (105462000,2759364795584,1), (108406535,1075919478787,0), (108864000,2820023518709,0), (110107535,2046459048787,1), (111808535,3016998618787,1), (113967000,9917094124334,0),
  (115210535,4958077758787,1), (127117535,11751854748787,0), (127575000,10159729016834,1), (128818535,12722394318787,0), (130519535,13692933888787,0), (131827500,13738593681209,0),
  (132220535,651308416912,0), (134379000,10281046463084,1), (139024535,4533466696912,0), (140332500,6884157968084,1), (144127535,7445085406912,0), (144978035,7930355191912,0),
  (146679035,8900894761912,1), (148380035,9871434331912,1), (150538500,7066134137459,0), (151782035,11812513471912,0), (153090000,3608586919334,0), (153940500,7126792860584,0),
  (156492000,3669245642459,0), (160287035,2653046280037,1), (160744500,7248110306834,1), (163689035,4594125420037,1), (164146500,7308769029959,0), (168792035,7505744130037,1),
  (176904000,4033197981209,0), (177754500,7551403922459,1), (180306000,4093856704334,0), (183250535,1743165433162,0), (187960500,7733380091834,1), (191755535,6595863283162,0),
  (193914000,4336491596834,0), (196465500,878944378709,0)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (14012165041875, 1077276308503, [
  (1243535,9271599198104,1), (3795035,5814051979979,1), (11056500,3382307787253,0), (11449535,9453575367479,1), (12757500,12359798809753,1), (14001035,5996028149354,1),
  (15309000,11813870301628,1), (19561500,6233267774128,0), (21262500,1198593754753,0), (22506035,13153757478104,0), (22963500,10176084777253,0), (28459535,9756868983104,0),
  (28917000,13572973272253,1), (30618000,8538299252878,1), (32712035,13335733647479,1), (33169500,7992370744753,1), (33562535,2841774546854,1), (34870500,2957696725378,0),
  (39123000,11389259239753,0), (40824000,6354585220378,1), (41217035,6481297934354,0), (43768535,3023750716229,0), (46320035,13578368539979,0), (46777500,9751473715378,1),
  (49722035,13639027263104,0), (50179500,13694290718503,1), (52731000,13148362210378,0), (54825035,6723932826854,0), (62086500,6475902666628,1), (68040000,9872791161628,0),
  (68433035,6966567719354,0), (70591500,9326862653503,1), (72685535,10545432383729,0), (75237035,7087885165604,1), (75694500,8235005637253,0), (81190535,3690996670604,1),
  (91396535,3872972839979,1), (93555000,4413506080378,1), (93948035,415425621854,0), (94798535,3933631563104,0), (97350035,476084344979,1), (97807500,12845068594753,1),
  (101602535,4054949009354,1), (102060000,7264466067253,0), (105004535,4115607732479,0), (107163000,6172609051003,1), (109714500,5626680542878,1), (117762035,840036683729,0),
  (118612535,4358242624979,1), (121164035,900695406854,0), (121621500,12420457532878,0), (128818535,4540218794354,0), (129276000,10782672008503,0), (133528500,5202069481003,0),
  (134772035,1143330299354,1), (137323535,11697948123104,0), (138631500,4110212464753,0), (139024535,4722194963729,0), (139482000,8598957976003,0), (139875035,8240400904979,0),
  (144585000,7507100959753,0), (147136500,6961172451628,1), (147529535,11879924292479,1), (152632535,4964829856229,0), (162445500,3685601402878,1), (164146500,12663092425378,1),
  (174352500,10479378392878,0), (176446535,5389440918104,0), (179848535,5450099641229,0), (183708000,3806918849128,0), (186652535,5571417087479,0), (190054535,5632075810604,1),
  (193914000,1623204816628,1), (196465500,1077276308503,0)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (14012165041875, 1097495882878, [
  (3402000,5040312886003,0), (4475435,868344087854,0), (7654500,13471875400378,0), (11907000,7891272872878,1), (13608000,2856598853503,1), (15531935,4568526198479,0),
  (16159500,2310670345378,0), (17232935,11604938080979,1), (35721000,7466661811003,0), (36794435,8450684478479,1), (39123000,11409478814128,1), (46777500,9771693289753,1),
  (49329000,9225764781628,1), (49551935,5175113429729,1), (60608435,8875295540354,1), (61236000,2007376729753,1), (64638000,5950193732878,1), (65711435,1960201104104,0),
  (68262935,12514818927854,0), (78468935,12696795097229,0), (83571935,5781700660979,1), (86123435,2324153442854,0), (92704500,13957145185378,1), (97179935,6024335553479,1),
  (100359000,12319359661003,1), (103761000,2250011622253,1), (108013500,10681574136628,0), (108236435,9724517664104,0), (118219500,8497860104128,0), (119292935,13424699774729,1),
  (121844435,9967152556604,0), (123322500,7406003087878,1), (124395935,6509605338479,1), (126096935,13546017220979,0), (132050435,10149128725979,0), (139482000,8619177550378,0),
  (142256435,10331104895354,1), (143734500,3038575022878,1), (147359435,3416010459104,1), (150761435,3476669182229,0), (158415935,7116192569729,1), (159043500,13775169016003,1),
  (172651500,1522106944753,1), (174352500,10499597967253,0), (185631935,7601462354729,1), (186259500,3281209915378,1), (192213000,6678098410378,1), (192435935,7722779800979,1),
  (195837935,7783438524104,1), (196465500,1097495882878,0)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (25221897075375, 44658854563, [
  (2604335,14559928462559,1), (13320635,22202927576309,0), (29087100,11727528928438,1), (32148900,2337558588688,1), (42407735,17726313809684,1), (47000435,21001884858434,0),
  (54654935,1239272864309,1), (82668600,23956327510438,0), (83742035,21984556173059,0), (88792200,5176386830938,1), (106705535,13140514341434,1), (119410200,12164271734938,0),
  (120941100,7469286565063,1), (124002900,23301213300688,1), (125076335,1020901461059,1), (129669035,4296472509809,1), (137781000,6268243847188,1), (148039835,17398756704809,0),
  (151559100,14457171469063,0), (161817935,2003572775684,0), (169929900,8561143581313,1), (177126935,12922142938184,0), (180188735,15105856970684,0), (188300700,2665115693563,0),
  (189831600,23192027599063,0), (195497735,802530057809,1), (206214035,8445529171559,0), (207744935,9537386187809,0), (211264200,7906029371563,0), (226115735,22639670382809,1),
  (228104100,6704986653688,1), (243413100,10198929105688,0), (244486535,10520057502434,0), (248005800,21335870671438,1), (260253000,8997886387813,0), (266376600,15439842783688,1),
  (267450035,1676015670809,1), (275562000,12491828839813,0), (311846135,8117972066684,0), (315365400,16531699799938,0), (316896300,11836714630063,0), (317969735,12485400131684,0),
  (318427200,7141729460188,0), (322562435,15760971180434,0), (336340535,365787251309,1), (337871435,1457644267559,0), (343995035,5825072332559,0), (347514300,18824599534063,0),
  (349045200,14129614364188,0), (353637900,44658854563,1)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (25221897075375, 85906786288, [
  (1530900,20612818691788,1), (1923935,22120431712859,1), (4985735,24304145745359,0), (9578435,2357819718734,1), (17062835,24510385403984,0), (18370800,19411775973913,0),
  (27216000,17507092067788,1), (27779135,6931487442359,1), (27949235,15460103913734,0), (28746900,12812106897913,0), (30840935,9115201474859,0), (31808700,3422136558163,1),
  (35603735,20919388994984,1), (38272500,8820762916288,1), (44055900,16306049349913,0), (47457900,5872748972413,1), (50179500,22748005745788,0), (50519700,21704675708038,1),
  (52050600,17009690538163,0), (55112400,7619720198413,0), (57036335,10983490147109,1), (60098135,13167204179609,1), (61629035,14259061195859,1), (63957600,5715036292288,0),
  (66051635,9006015773234,1), (67019400,21546963027913,1), (67359600,20503632990163,1), (69113435,11189729805734,1), (70081200,12156992688163,0), (70421400,11113662650413,1),
  (75407135,24085774342109,1), (79829735,18832728919484,1), (79999835,2139448315484,1), (82668600,23997575442163,1), (83061635,4323162347984,1), (83859300,20345920310038,1),
  (84199500,19302590272288,0), (87261300,9912619932538,0), (87484235,24292014000734,1), (92076935,2345687974109,1), (98200535,6713116039109,1), (98370635,15241732510484,0),
  (99731435,7804973055359,0), (102230100,14449892422288,1), (105291900,5059922082538,1), (113509535,17631686201609,1), (116008200,22638820044163,1), (119410200,12205519666663,1),
  (120600900,8553864534538,1), (123662700,24385791270163,0), (124225835,52788239984,1), (132050435,14040689792609,1), (134379000,16742792156413,1), (135909900,12047806986538,0),
  (137781000,6309491778913,0), (138174035,18408117857609,1), (139311900,1614506609038,0), (139534835,10971358402484,1), (139704935,19499974873859,0), (140502600,23184748552288,1),
  (143904600,12751448174788,1), (147189335,16430643483734,1), (154843835,21889928564984,0), (162498335,2127316570859,0), (165560135,4311030603359,1), (165730235,12839647074734,0),
  (168058800,14340706720663,1), (169589700,9645721550788,1), (171853835,17207075139734,0), (176053500,15044347908913,1), (176276435,11954029717109,1), (186429600,8444678832913,1),
  (187960500,3749693663038,1), (189491400,24276605568538,0), (192553200,14886635228788,0), (192893400,13843305191038,0), (194647235,25056313912109,0), (194817335,8363033308109,1),
  (196178135,926273852984,1), (202471835,13822318389359,1), (203832635,6385558934234,1), (204800400,2548650945163,1), (208202400,17337247643038,1), (209393100,13685592510913,0),
  (209956235,10752986999234,1), (210924000,8990607341038,0), (211264200,7947277303288,1), (220842635,1702705508984,1), (222203435,19487843129234,0), (225042300,16136204925163,0),
  (226573200,11441219755288,0), (227763900,7789564623163,1), (228327035,23855271194234,0), (235981535,4092659200109,0), (243072900,11283507075163,0), (243413100,10240177037413,0),
  (243806135,18080560752734,1), (244944000,5545191867538,0), (248005800,21377118603163,0), (248228735,12827515330109,1), (251290535,15011229362609,0), (254352335,17194943395109,0),
  (254522435,501662791109,1), (255883235,18286800411359,0), (256851000,19472434697038,0), (257584235,2685376823609,0), (259115135,3777233839859,0), (259912800,10082464357288,1),
  (260253000,9039134319538,1), (262176935,5960947872359,1), (263314800,24871061055163,0), (269661335,2891616482234,0), (280377635,10534615595984,0), (281345400,20018363205163,0),
  (282876300,15323378035288,1), (285140435,22338803116109,0), (291264035,1484334105734,0), (295463700,1942063713913,1), (296654400,23512305657163,0), (298918535,6943619186984,1),
  (300056400,13079005279663,1), (300279335,24728756807234,1), (307933835,4966144813109,1), (315588335,10425429894359,0), (316556100,12921292599538,1), (317289335,20045903381984,1),
  (318650135,12609143926859,0), (321882035,23321474430734,1), (326304635,18068429008109,1), (330334200,21110220221413,0), (332205300,15371905013788,1), (332598335,5742576469109,1),
  (335267100,5981934674038,1), (336798000,1286949504163,0), (337020935,489531046484,1), (340252835,11201861550359,1), (345643200,24604162673413,1), (350235900,10519207163788,1),
  (350969135,18844860664109,0), (353637900,85906786288,1)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (25221897075375, 624556247638, [
  (2944535,4774463248034,0), (7654500,2371527473638,0), (15191735,13509319378034,0), (18370800,19950425435263,0), (22963500,5865469925638,1), (41334300,25191339113263,1),
  (51933335,14491990692659,0), (55112400,8158369659763,1), (56526035,17767561741409,1), (67242335,188663779784,1), (70304135,2372377812284,0), (73483200,2262341772013,0),
  (81020435,10015376926034,1), (110224800,15692183071888,0), (111638435,6630620175659,1), (116231135,9906191224409,1), (128595600,9796155184138,0), (130009235,19732904370659,0),
  (146966400,3900127296388,1), (148380035,7613291490284,0), (152972735,10888862539034,1), (160744500,12089054918263,0), (166750835,20715575685284,1), (174405335,952963691159,0),
  (179115300,6193027030513,0), (194307035,15147104902409,1), (200547900,16128925878388,0), (202078800,11433940708513,0), (212677835,3027492022034,0), (212795100,3790941594763,0),
  (220332335,8486777103284,1), (231048635,16129776217034,1), (232696800,18421825612513,1), (234227700,13726840442638,0), (241764935,23772775330784,1), (248005800,21915768064513,1),
  (254129400,3135827385013,0), (255660300,23662739290513,0), (260135735,11653162450409,0), (286278300,5428727119138,1), (287809200,733741949263,1), (289340100,21260653854763,1),
  (290753735,8268405700034,1), (303118200,4227684401263,1), (327495335,9251077014659,0), (335149835,14710362095909,1), (345866135,22353361209659,0), (353637900,624556247638,1)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (42036495125625, 181202548178, [
  (393035,28171682353504,1), (850500,34089428775053,0), (1871100,41150104146803,0), (2944535,4514780334754,0), (8505000,2971503811928,1), (9525600,10032179183678,0),
  (10599035,17617064529754,1), (14288400,14957667501428,1), (15702035,12339755617879,1), (17180100,20950749346178,1), (23356535,25442039812879,1), (23814000,24808644136928,1),
  (29597400,36794807826428,1), (31011035,38544324007879,1), (32489100,751394545553,0), (38272500,12737558235053,0), (38665535,9610113077254,1), (46320035,22712397272254,0),
  (48871535,41091990379129,1), (64180535,25260063643504,1), (67869900,7314668387678,1), (69283535,19982754731629,0), (69741000,6247074860678,0), (71835035,38362347838504,0),
  (75524400,18233238550178,1), (79489535,9428136907879,1), (84592535,4150827996004,1), (87144035,22530421102879,1), (91854000,5094559121303,0), (94798535,35632705297879,1),
  (99508500,16013129283803,1), (99901535,30355396386004,0), (100359000,7884860385053,0), (101379600,14945535756803,1), (102453035,6698494367254,0), (107556035,1421185455379,0),
  (108013500,18803430547553,1), (110107535,19800778562254,0), (113796900,30789594237053,1), (121451400,41708164399553,1), (122472000,6732344645678,1), (122865035,27625753845379,1),
  (123322500,40640570872553,1), (125416535,3968851826629,0), (130977000,9522645909428,0), (136760400,21508809598928,1), (137781000,28569484970678,0), (138174035,11793827109754,1),
  (138631500,20441216071928,0), (139652100,27501891443678,1), (145435500,39488055133178,0), (148380035,1239209286004,0), (153090000,8370130170053,1), (153940500,241861271303,1),
  (154961100,7302536643053,0), (156034535,14341493481004,1), (161595000,11160431433803,1), (163689035,27443777676004,0), (167378400,23146595123303,1), (168399000,30207270495053,0),
  (168792035,22166468764129,1), (169249500,22079001596303,1), (176904000,32997571758803,0), (178998035,11611850940379,1), (184101035,6334542028504,0), (186652535,24714135135379,1),
  (190341900,13865810485178,0), (191755535,19436826223504,1), (193233600,19858892329928,0), (199410035,32539110418504,1), (201961535,8882208399754,0), (205650900,35702950810178,0),
  (209616035,21984492594754,0), (214326000,11645701218803,1), (214719035,16707183682879,0), (215176500,3517432320053,1), (221980500,22564271381303,0), (222373535,29809467877879,1),
  (228614400,26422166172053,0), (230028035,875256947254,0), (230485500,25354572645053,0), (231506100,32415248016803,1), (232579535,19254850054129,1), (237289500,2364916580678,1),
  (237682535,13977541142254,0), (239160600,1297323053678,1), (243923400,6222811371428,1), (244944000,13283486743178,0), (245337035,27079825337254,1), (245794500,5155217844428,0),
  (246815100,12215893216178,0), (247888535,3422923318504,1), (259232400,28059951696428,1), (260646035,11247898601629,0), (263197535,29627491708504,0), (268300535,24350182796629,0),
  (270852035,693280777879,1), (275562000,14921272267553,1), (275955035,37452466991629,1), (276412500,6793003368803,1), (283609535,8518256061004,1), (284067000,17711573531303,1),
  (285087600,24772248903053,1), (291721500,28630143693803,1), (292742100,35690819065553,1), (293815535,40000133362879,0), (297504900,40616307383303,1), (299376000,39548713856303,1),
  (300396600,4572894102428,1), (306180000,16559057791928,0), (308051100,15491464264928,0), (309124535,24168206627254,1), (313834500,27477627954428,1), (314227535,18890897715379,1),
  (315705600,26410034427428,0), (321882035,31993181910379,1), (322339500,30267929218178,1), (337191035,16161255174754,0), (339742535,34540848281629,1), (343431900,22054738107053,0),
  (344845535,29263539369754,1), (352500035,329328439129,1), (352957500,31905714742553,0), (360154535,13431612634129,1), (361632600,7848465151178,0), (362706035,31811205741004,0),
  (367416000,19834628840678,0), (368266500,11706359941928,1), (370360535,2876994810379,1), (375070500,30753199003178,0), (378015035,15979279005379,1), (385669535,29081563200379,0),
  (390379500,10553844202553,1), (390772535,23804254288504,0), (391230000,2425575303803,1), (393324035,147352269754,1), (398884500,13344145466303,0), (400978535,13249636464754,0),
  (405688500,32390984527553,0), (408633035,26351920659754,0), (413343000,1273059564428,1), (413736035,21074611747879,1), (414193500,35181285791303,0), (416287535,39454204854754,0),
  (421390535,34176895942879,0), (429045035,5242685012254,0), (429502500,14981930990678,1), (431596535,23622278119129,1), (442940400,37886664842678,1), (443961000,2910845088803,0),
  (444354035,31447253402254,0), (446905535,7790351383504,1), (451615500,13829415251303,0), (452008535,2513042471629,0), (452466000,5701146352553,1), (453486600,12761821724303,0),
  (454560035,20892635578504,1), (458249400,17687310042053,0), (459270000,24747985413803,0), (459663035,15615326666629,1), (462214535,33994919773504,1), (466924500,35666555576303,1),
  (468795600,34598962049303,0), (469869035,5060708842879,1), (473558400,39524450367053,1), (475429500,38456856840053,0), (482233500,15467200775678,0), (482626535,12885684126004,1),
  (485178035,31265277232879,0), (488867400,19325095566428,0), (489888000,26385770938178,0), (490281035,25987968321004,0), (492832535,2331066302254,1), (496521900,30243665728928,1),
  (497935535,39090252516004,1), (498393000,29176072201928,1), (499413600,36236747573678,1), (500487035,15433350497254,1), (505197000,6186416137553,0), (505590035,10156041585379,0),
  (508141535,28535634692254,0), (512851500,17104986300053,1), (513244535,23258325780379,0), (513702000,8976717401303,0), (514722600,16037392773053,0), (520899035,36360609975379,0),
  (522377100,26955962935553,0), (523450535,12703707956629,1), (531105035,25805992151629,0), (535815000,7824201661928,0), (536665500,41732427888803,0), (537686100,6756608134928,1),
  (538759535,38908276346629,0), (543469500,18742771824428,0), (545340600,17675178297428,0), (546414035,9974065416004,1), (550103400,22600666615178,1), (551517035,4696756504129,0),
  (551974500,21533073088178,0), (554068535,23076349611004,0), (558778500,40579912149428,1), (559171535,17799040699129,1), (561723035,36178633806004,1), (565412400,2401311814553,1),
  (566826035,30901324894129,0), (574480535,1967113963504,0), (574938000,12252288450053,0), (580721400,24238452139553,1), (582135035,15069398158504,1), (589396500,181202548178,1)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (54970801318125, 653358362281, [
  (5666135,25042843715408,0), (7824600,23276262454531,1), (15872135,34799566027283,0), (23133600,12567664795156,0), (25515000,19452896475406,0), (31181135,21949248836033,1),
  (43545600,16613135022031,0), (84369600,24704075475781,0), (89472600,39458143362031,0), (92417135,25518781389158,0), (97520135,2911741886033,0), (107726135,12668464197908,0),
  (112829135,45032226012908,1), (116231135,29960866344158,1), (122472000,24926179723531,1), (131540135,17110549152908,1), (132678000,54434315496031,0), (166017600,40885956383281,0),
  (174065135,48601758566033,1), (192776135,20680081706033,1), (202982135,30436804017908,0), (206841600,48976896837031,1), (208085135,7829764514783,1), (217047600,23514231291406,1),
  (219429000,30399462971656,0), (250610135,39320973927908,1), (252768600,16851103858906,0), (255150000,23736335539156,0), (260816135,49077696239783,1), (273180600,20896574085781,0),
  (274424135,43763058882908,0), (275562000,27781805766031,0), (311283000,21118678333531,0), (311846135,42890506481033,1), (319107600,43741582425781,0), (321489000,50626814106031,1),
  (327155135,30040189289783,0), (329313600,18278916880156,0), (330557135,14968829621033,0), (349725600,22324387107031,0), (388391135,33609721842908,1), (398034000,52054627127281,0),
  (401999135,28295084486033,0), (405858600,19706729901406,0), (426270600,23752200128281,1), (428652000,30637431808531,1), (451785600,42551738241406,1), (454167000,49436969921656,1),
  (472197600,46597208468281,0), (475142135,34085659516658,0), (498956135,38527744471658,1), (518124600,14471415490156,1), (520506000,21356647170406,1), (536378135,37655192069783,0),
  (551124000,54910253169781,1), (551687135,24804874878533,1), (558948600,22562355943906,0), (560192135,42097277024783,1), (576639000,18738989964781,1), (580604135,6639920330408,0),
  (597051000,22784460191656,0), (625287600,49452834510781,0), (627669000,1367264872906,1), (631634135,452730571658,0), (636737135,32816492386658,1), (640596600,38744236851406,0),
  (671214600,17327041532656,1), (689468135,19093622793533,0), (694571135,51457384608533,1), (699674135,28850345105408,0), (703076135,13778985436658,1), (704214000,2795077894156,1),
  (713282135,23535707748533,0), (719523000,47057281552906,0), (727347600,14709384327031,0), (728591135,10685390557283,0), (740498135,12906433034783,1), (747759600,18754854553906,1),
  (750704135,22663155346658,0), (755807135,56115843533,1), (826686000,27067899255406,1), (834510600,49690803347656,0), (845960135,40431495166658,1), (847661135,32895815332283,0),
  (851063135,17824455663533,1), (866372135,4974138472283,0), (880437600,17565010369531,1), (893588135,49315665076658,0), (900849600,21610480596406,1), (903794135,4101586070408,1),
  (908897135,36465347885408,0), (914000135,13858308382283,0), (942917135,50664155152283,0), (946776600,44455488936406,0), (949158000,51340720616656,0), (965030135,7671118623533,1),
  (967188600,48500959163281,1), (970133135,40034880438533,1), (980339135,49791602750408,1), (1053939600,24466106638906,1), (1056321000,31351338319156,0), (1079454600,43265644752031,0),
  (1080698135,44952903067283,1), (1096007135,32102585876033,1), (1099866600,47311114978906,0), (1118120135,44080350665408,0), (1123223135,21473311162283,0), (1138532135,8622993971033,1),
  (1148175000,22070553681031,1), (1152140135,3308356614158,1), (1155999600,44693457773281,1), (1168587000,26116023907906,1), (1172552135,22821801237908,0), (1178793000,653358362281,1)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (54970801318125, 7559742828031, [
  (1923935,9759956191658,1), (22793400,18490444735156,1), (29139935,54101482796033,0), (32999400,47998580507656,0), (47850935,26179805936033,1), (58056935,35936528247908,1),
  (61236000,19696153508656,1), (86751000,38495691621781,0), (90375935,2700214031033,1), (107163000,42541161848656,1), (119292935,39506060801033,0), (119750400,23963727983281,1),
  (124395935,16899021297908,1), (153090000,10415368870531,0), (172023935,25783191207908,0), (175883400,21346070777656,0), (196295400,25391541004531,0), (211604400,14682943345156,0),
  (221352935,27131681283533,0), (232016400,18728413572031,1), (238362935,6745684257908,0), (253671935,48866168384783,1), (260253000,45396787891156,1), (262634400,52282019571406,1),
  (263877935,3652089378533,0), (267279935,43551531027908,0), (268980935,36015851193533,1), (287691935,8094174333533,0), (306180000,13270994913031,1), (328973400,24201696820156,0),
  (330216935,39585383746658,0), (372519000,40161473479906,0), (382725000,14698807934281,0), (391452935,43154916299783,0), (410163935,15233239439783,1), (410621400,40383577727656,0),
  (411864935,7697559605408,0), (418446000,8035680501781,1), (430575935,34746684063533,0), (435678935,12139644560408,0), (440781935,44503406375408,0), (451445400,48474518181406,0),
  (457791935,24117409349783,0), (461651400,23011852635781,0), (481605935,28559494304783,0), (483306935,21023814470408,0), (502017935,48072938928533,0), (525609000,43017099522406,0),
  (553505400,13731067997656,1), (558150935,19278709666658,0), (563711400,43239203770156,0), (573459935,6428392475408,0), (584123400,47284673997031,0), (588768935,48548876602283,1),
  (605778935,28162879576658,0), (612360000,18982246998031,0), (626190935,47676324200408,0), (627669000,8273649338656,0), (630050400,15158881018906,1), (640256400,44667016791406,1),
  (644901935,19754647340408,1), (670874400,23249821472656,1), (681080400,52757957245156,1), (692529935,28638817250408,1), (694008000,35164127905531,1), (697632935,6031777747283,0),
  (704214000,9701462359906,0), (706137935,23324179893533,0), (716343935,33080902205408,0), (731652935,20230585014158,1), (745038000,17792402813656,1), (757625400,54185770266406,1),
  (762728400,13969036834531,1), (772934400,43477172607031,1), (783140400,18014507061406,1), (787785935,46407157070408,1), (797991935,1193078064158,1), (803094935,33556839879158,1),
  (808197935,10949800376033,0), (811377000,44682881380531,0), (813300935,43313562191033,0), (826686000,33974283721156,0), (839273400,15396849855781,1), (864330935,37126372432283,0),
  (869891400,48950455855156,0), (879639935,24276055241033,1), (895406400,12779192650156,0), (896649935,3890058215408,0), (903231000,35402096742406,1), (922164935,796463336033,0),
  (926024400,46332798649531,1), (927267935,33160225151033,0), (933849000,13984901423656,0), (944055000,43493037196156,0), (946436400,50378268876406,0), (954261000,18030371650531,1),
  (964467000,47538507423031,0), (971951400,14207005671406,1), (973194935,49580074895408,0), (988503935,36729757704158,0), (992363400,18252475898281,0), (997008935,54022159850408,1),
  (1002111935,31415120347283,0), (1003812935,23879440512908,1), (1010394000,15412714444906,0), (1012317935,41171842659158,0), (1027626935,28321525467908,1), (1033187400,26343416352031,1),
  (1058702400,45142954465156,0), (1066527000,12795057239281,1), (1068908400,19680288919531,0), (1078656935,22134335709158,1), (1080357935,14598655874783,0), (1083759935,54498097524158,1),
  (1089320400,23725759146406,1), (1093965935,9284018517908,0), (1099526400,53233894918906,0), (1104171935,19040740829783,1), (1125041400,17062631713906,1), (1126284935,31018505619158,1),
  (1141593935,18168188427908,0), (1160304935,45217312886033,1), (1165865400,25153572167656,0), (1178793000,7559742828031,1)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (79402268570625, 21976930666, [
  (1243535,78898938770588,0), (3402000,41269908655666,0), (4645535,48994188269963,0), (13150535,13933446303713,1), (22113000,29926727431291,1), (23356535,3621463372463,1),
  (27216000,12396356448166,0), (36964535,42806998511213,0), (47628000,21677141086291,1), (49329000,42301106948791,1), (50572535,2590265079338,0), (51030000,62925072811291,1),
  (57834000,66018667690666,0), (67582535,11871049717463,0), (72685535,6715058251838,1), (74844000,34051520603791,1), (79947000,16521149620666,1), (81648000,37145115483166,0),
  (82891535,75805343891213,1), (91396535,40744601924963,0), (94798535,10839851424338,0), (98658000,5177968396291,0), (105462000,8271563275666,0), (107163000,28895529138166,0),
  (108406535,50025386563088,0), (118612535,39713403631838,0), (127117535,4652661665588,1), (130977000,21976930666,1)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (79402268570625, 180592810114, [
  (563135,40156020839702,0), (1020600,74014390597864,0), (2264135,60779986702202,1), (2721600,64733605959739,1), (3965135,2001683994077,1), (5666135,22625649856577,1),
  (7367135,43249615719077,1), (9068135,63873581581577,1), (10769135,5095278873452,0), (11226600,18329682769114,1), (11907000,14617368913864,0), (12247200,12761211986239,0),
  (12470135,25719244735952,0), (12927600,9048898130989,1), (13948200,3480427348114,1), (14628600,79170382063489,0), (15872135,66967176460952,1), (17573135,8188873752827,1),
  (19731600,51328028149114,1), (20975135,49436805477827,1), (22453200,36478772728114,1), (22676135,70060771340327,1), (23133600,32766458872864,1), (24154200,27197988089989,1),
  (24377135,11282468632202,0), (24834600,23485674234739,1), (25855200,17917203451864,1), (26535600,14204889596614,0), (27779135,52530400357202,0), (28236600,4924104958489,1),
  (28917000,1211791103239,1), (31638600,65764804252864,1), (32659200,60196333469989,0), (32882135,35000029374077,0), (34020000,52771705759489,0), (34583135,55623995236577,1),
  (35040600,47203234976614,0), (35721000,43490921121364,1), (36284135,76247961099077,1), (36741600,37922450338489,1), (37422000,34210136483239,1), (37762200,32353979555614,0),
  (37985135,17469658390952,0), (41387135,58717590115952,0), (41844600,10080096424114,0), (44789135,20563253270327,1), (45246600,70920795718489,0), (45927000,67208481863239,0),
  (46490135,41187219132827,0), (46947600,61640011080364,0), (48191135,61811184995327,0), (48648600,52359226442239,1), (49329000,48646912586989,0), (49892135,3032882287202,0),
  (51030000,39366127948864,1), (51593135,23656848149702,1), (52050600,33797657165989,0), (53294135,44280814012202,0), (53751600,24516872527864,1), (54995135,64904779874702,1),
  (55452600,15236087889739,0), (56473200,9667617106864,0), (56696135,6126477166577,1), (57834000,2242989396364,1), (58174200,386832468739,0), (58397135,26750443029077,1),
  (58854600,76076787184114,0), (59535000,72364473328864,0), (59875200,70508316401239,1), (60098135,47374408891577,1), (60555600,66796002545989,0), (61799135,67998374754077,0),
  (62256600,57515217907864,1), (62937000,53802904052614,0), (63500135,9220072045952,1), (63957600,48234433269739,1), (64978200,42665962486864,1), (65201135,29844037908452,1),
  (66679200,33385177848739,0), (66902135,50468003770952,0), (67359600,29672863993489,1), (68380200,24104393210614,1), (68603135,71091969633452,1), (69741000,16679765500114,1),
  (70304135,12313666925327,1), (70761600,11111294717239,1), (71782200,5542823934364,1), (72005135,32937632787827,1), (73483200,75664307866864,1), (73706135,53561598650327,1),
  (74163600,71951994011614,0), (75407135,74185564512827,0), (77108135,15407261804702,1), (77565600,53390424735364,0), (78586200,47821953952489,1), (78809135,36031227667202,1),
  (79266600,44109640097239,1), (80510135,56655193529702,1), (80967600,34828855459114,1), (82211135,77279159392202,0), (82668600,25548070820989,1), (83349000,21835756965739,0),
  (83912135,18500856684077,1), (84369600,16267286182864,1), (85050000,12554972327614,1), (85613135,39124822546577,1), (86070600,6986501544739,0), (87091200,1418030761864,0),
  (87314135,59748788409077,1), (89015135,970485700952,0), (89472600,67827200839114,1), (90716135,21594451563452,0), (91173600,58546416200989,0), (92194200,52977945418114,1),
  (92417135,42218417425952,0), (93555000,45553317707614,0), (94118135,62842383288452,1), (95256000,36272533069489,1), (95819135,4064080580327,1), (96276600,30704062286614,1),
  (96957000,26991748431364,1), (97297200,25135591503739,1), (98658000,17710963793239,0), (98998200,15854806865614,0), (99221135,45312012305327,0), (99678600,12142493010364,0),
  (100699200,6574022227489,1), (100922135,65935978167827,0), (101379600,2861708372239,1), (102400200,76695506159989,0), (102623135,7157675459702,1), (103080600,72983192304739,1),
  (104324135,27781641322202,0), (104781600,63702407666614,1), (105462000,59990093811364,0), (106025135,48405607184702,0), (106482600,54421623028489,0), (107726135,69029573047202,1),
  (108183600,45140838390364,0), (109204200,39572367607489,0), (109427135,10251270339077,0), (109884600,35860053752239,0), (111128135,30875236201577,0), (111585600,26579269114114,0),
  (112266000,22866955258864,0), (112829135,51499202064077,1), (114530135,72123167926577,0), (114987600,8017699837864,0), (116231135,13344865218452,1), (117932135,33968831080952,1),
  (118389600,68858399132239,1), (119070000,65146085276989,0), (119633135,54592796943452,0), (121334135,75216762805952,1), (121791600,50296829855989,0), (122812200,44728359073114,1),
  (123035135,16438460097827,1), (123492600,41016045217864,1), (124736135,37062425960327,1), (125193600,31735260579739,0), (126437135,57686391822827,1), (128138135,78310357685327,0),
  (128595600,13173691303489,0), (129276000,9461377448239,1), (129839135,19532054977202,0), (130296600,3892906665364,0), (130977000,180592810114,1)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (79402268570625, 1916326387666, [
  (222935,45266597402963,0), (3624935,15361846902338,1), (12129935,59703373506713,0), (13830935,5049863971088,0), (28917000,34914671767666,1), (30618000,55538637630166,0),
  (30840935,14330648609213,0), (34020000,17384300784541,0), (35721000,38008266647041,1), (35943935,9174657143588,1), (39345935,58672175213588,1), (54654935,43204200816713,1),
  (56133000,47289051285166,0), (58056935,13299450316088,1), (59535000,9134714439541,1), (61458935,62796968386088,1), (63159935,8143458850463,1), (75066935,22580234954213,0),
  (76545000,56569835923291,1), (81648000,39039464940166,1), (88452000,42133059819541,1), (102282935,21549036661088,1), (103761000,68944215440791,1), (105462000,10165912732666,1),
  (107163000,30789878595166,0), (107385935,16393045195463,1), (113967000,33883473474541,0), (115668000,54507439337041,1), (117591935,6081062264213,1), (120993935,55578580334213,0),
  (129276000,60694629095791,1), (130977000,1916326387666,1)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (79402268570625, 2176035587416, [
  (34020000,17644009984291,0), (59535000,9394423639291,0), (61799135,76057414585088,0), (70304135,40996672618838,0), (81648000,39299174139916,1), (83349000,59923140002416,1),
  (94118135,69870224826338,1), (121334135,68839026533213,1), (129839135,33778284566963,0), (130977000,2176035587416,1)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (79402268570625, 3039186751291, [
  (1701000,23663152613791,0), (6346535,11489124423713,1), (25515000,74191868976916,1), (27216000,15413566268791,0), (30618000,56661497993791,0), (38665535,5301934664963,0),
  (43768535,145943199338,1), (47628000,24694350906916,1), (49329000,45318316769416,0), (54432000,27787945786291,1), (55675535,14582719303088,0), (65881535,4270736371838,1),
  (69283535,53768254441838,0), (74844000,37068730424416,0), (79489535,43456271510588,0), (98200535,77485815183713,0), (101602535,47581064683088,1), (110107535,12520322716838,1),
  (110565000,73160670683791,1), (125874000,20569557734416,1), (128818535,46549866389963,1), (130977000,3039186751291,1)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (79402268570625, 3459304574416, [
  (8047535,49681653798713,0), (21655535,9464920366838,1), (23356535,34213679401838,0), (31861535,78555206006213,0), (42525000,42644839713166,1), (43768535,13589713539338,1),
  (44226000,63268805575666,0), (48871535,8433722073713,0), (49329000,45738434592541,1), (53974535,3277730608088,1), (54432000,28208063609416,1), (67582535,42463265746838,1),
  (68040000,34395253368166,0), (70984535,12558515246213,1), (71442000,75643185093166,0), (72685535,37307274281213,1), (73143000,16864882385041,0), (74844000,37488848247541,1),
  (79947000,19958477264416,0), (81190535,2246532314963,1), (89695535,46588058919338,0), (94798535,41432067453713,0), (96957000,67393598748166,0), (98658000,8615296040041,1),
  (102060000,49863227765041,0), (103761000,70487193627541,1), (116911535,45556860626213,0), (122472000,59144012403166,0), (125416535,10496118659963,1), (125874000,20989675557541,0),
  (127117535,35244877694963,1), (127575000,41613641420041,1), (130519535,5340127194338,0), (130977000,3459304574416,1)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (79402268570625, 5613363231166, [
  (15872135,73651285234463,1), (19274135,43746534733838,0), (20412000,14894147869291,0), (23814000,56142079594291,1), (25515000,76766045456791,1), (37985135,77776078406963,1),
  (43088135,72620086941338,0), (44226000,65422864232416,1), (45927000,6644561524291,0), (46490135,42715336440713,0), (47628000,27268527386791,1), (51593135,37559344975088,1),
  (54995135,7654594474463,0), (60098135,2498603008838,1), (69741000,57173277887416,0), (73143000,19018941041791,0), (73706135,41684138147588,1), (78809135,36528146681963,0),
  (82211135,6623396181338,0), (87314135,1467404715713,0), (95819135,45808931320088,1), (96957000,69547657404916,1), (102060000,52017286421791,0), (103761000,72641252284291,0),
  (105462000,13862949576166,0), (106025135,35496948388838,0), (107163000,34486915438666,1), (111128135,30340956923213,0), (119633135,74682483527588,1), (125874000,23143734214291,0),
  (129276000,64391665939291,1), (130977000,5613363231166,1)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (79402268570625, 6820247159416, [
  (1701000,27444213021916,0), (8047535,77829547948088,0), (16552535,42768805981838,0), (19954535,12864055481213,0), (20412000,16101031797541,0), (22113000,36724997660041,0),
  (23814000,57348963522541,1), (44226000,66629748160666,0), (45927000,7851445452541,0), (47170535,11832857188088,0), (48871535,36581616223088,0), (52273535,6676865722463,1),
  (60778535,51018392326838,1), (70984535,40706409395588,1), (73143000,20225824970041,1), (79947000,23319419849416,0), (81648000,43943385711916,0), (82891535,55143185499338,0),
  (84592535,489675963713,0), (96499535,14926452067463,1), (96957000,70754541333166,0), (103761000,73848136212541,0), (106705535,4614469136213,0), (107163000,35693799366916,0),
  (108864000,56317765229416,1), (111808535,78860746241213,1), (115210535,48955995740588,0), (130977000,6820247159416,1)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (79402268570625, 9478447203916, [
  (30618000,63100758446416,1), (49551935,52141252690463,1), (71664935,56266045862963,1), (83349000,67225551618916,1), (95478935,5737329499838,1), (102060000,55882370394541,1),
  (107385935,20174105603588,1), (109086935,44922864638588,1), (125874000,27008818187041,1), (130977000,9478447203916,1)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (79402268570625, 11632505860666, [
  (2944535,78173280712463,1), (5103000,73504403448166,1), (6346535,48268530211838,1), (6804000,14726100740041,1), (14851535,13207788245588,1), (25057535,2895805314338,1),
  (28917000,44630851240666,0), (47628000,33287670016291,1), (50572535,56518116556838,1), (52731000,15757299033166,0), (57376535,76110884126213,0), (64180535,16301383124963,1),
  (65881535,41050142159963,1), (74844000,45662049533791,1), (86751000,31225273430041,1), (87994535,45174935332463,0), (101602535,4958201900588,0), (102060000,58036429051291,0),
  (105004535,54455719970588,0), (107163000,40506058068166,0), (108864000,61130023930666,1), (123715535,9082995073088,0), (125874000,29162876843791,1), (130977000,11632505860666,1)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (79402268570625, 15237880633666, [
  (563135,92473658213,1), (60098135,72276354176963,0), (61236000,43080234548041,0), (99221135,6279663416963,1), (108864000,64735398703666,0), (130977000,15237880633666,1)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (79402268570625, 21333408321916, [
  (23814000,71862124685041,0), (77788535,48306722741213,1), (113509535,12214782481838,0), (130977000,21333408321916,1)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (79402268570625, 34570939003291, [
  (1701000,55194904865791,1), (18933935,12611984787338,0), (27438935,56953511391713,1), (47628000,56226103158916,1), (49329000,76850069021416,1), (86973935,49735123339838,0),
  (90375935,19830372839213,0), (130977000,34570939003291,1)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (126109485376875, 11085875737, [
  (6804000,38286740167612,1), (7144200,84338842764112,0), (14458500,65583165573862,1), (22623300,35848259497987,1), (22963500,81900362094487,0), (30618000,109196787500737,1),
  (37422000,21362956415737,1), (37762200,67415059012237,0), (40366535,77081426510966,1), (45076500,48659381821987,1), (63330035,49239072596591,1), (86293535,21396718682216,0),
  (91396535,57246024049091,1), (92927435,80611764196841,1), (107163000,3832585432612,0), (115890935,52769410282466,0), (137440800,66966184461112,1), (152579700,98532983975362,0),
  (152749800,121559035273612,0), (153090000,41501652493237,1), (153653135,40613402168216,1), (167888700,27016349410987,1), (175203000,8260672220737,0), (178147535,36136788401591,0),
  (183250535,71986093768466,0), (184781435,95351833916216,0), (199580135,111038179716341,1), (201111035,8294434487216,0), (206214035,44143739854091,1), (222543635,83195825801966,1),
  (229177535,16301385939716,0), (247038035,78719212035341,1), (252258300,98084109424237,0), (259912800,125380534830487,0), (267057000,83598806341987,1), (267397200,3541423561612,1),
  (267907500,72619577456362,0), (275104535,86726163487841,0), (276635435,110091903635591,1), (290360700,85430699780362,0), (291434135,125778249435716,0), (292965035,23034504206591,0),
  (298068035,58883809573466,0), (298185300,9643691107987,1), (305839800,36940116514237,1), (313324200,41210490622237,1), (321031535,31041455659091,1), (322562435,54407195806841,1),
  (345525935,26564841892466,1), (361855535,65616927840341,0), (382725000,103737502419487,1), (389869200,61955773930987,1), (398034000,32220867855112,0), (413002800,40761616071112,0),
  (414416435,69147265526216,1), (420147000,125089372959487,1), (420657300,68058041477362,0), (428141700,72328415585362,1), (429215135,84833611326341,0), (430746035,108199351474091,0),
  (437379935,41304911611841,0), (443110500,80869163801362,0), (451105200,28108206427237,1), (476673035,52514643645341,1), (504739535,60521595097841,0), (506270435,83887335245591,0),
  (512851500,63338792818237,0), (519995700,21557064329737,1), (520165800,44583115627987,1), (520506000,90635218224487,0), (521069135,99573681045716,1), (527650200,48853489735987,0),
  (527703035,32679241183466,1), (534964500,30097812545737,1), (535815000,19118583660112,0), (550613700,4633280577862,1), (550666535,4836887269091,0), (550783800,27659331876112,0),
  (552197435,28202627416841,0), (557928000,111987088764487,0), (565582500,13174028793862,0), (566996135,43888973216966,0), (573630035,103104018731591,1), (589959635,16046619302591,0),
  (591490535,39412359450341,1), (614454035,11570005535966,0), (619557035,47419310902841,0), (635886635,86471396850716,0), (642520535,19576956988466,1), (665941500,104829359435737,0),
  (667014935,15100343221841,0), (680400000,44291953756987,0), (680910300,113370107651737,1), (695709000,98884804569487,1), (703363500,71744598862,1), (704214000,115202001090112,1),
  (711411035,62159380622216,1), (718672500,54664595411362,1), (726327000,81961020817612,0), (727740635,101211466570091,1), (758868935,29840412941216,1), (773667635,45526758741341,0),
  (775198535,68892498889091,1), (780301535,104741804255966,1), (795727800,18378547237987,1), (796631135,17684404826966,1), (798162035,41050144974716,0), (803722500,91727075240737,1),
  (819594635,115951536289466,1), (821125535,13207791060341,0), (827759435,72422836574966,0), (834340500,74803291488862,1), (841995000,102099716895112,1), (844089035,111474922522841,1),
  (848799000,14265885810112,0), (849139200,60317988406612,1), (849192035,21214742512841,1), (849309300,83344039704862,0), (856453500,41562311216362,0), (865521635,60266828460716,0),
  (872155535,119481873975341,0), (873686435,16738128746216,1), (895119035,91639520060966,0), (912979535,27947860779716,1), (918082535,63797166146591,0), (918540000,122845000203862,0),
  (919613435,87162906294341,0), (933338700,108359697121612,0), (941046035,35954812232216,1), (941163300,32572688449237,0), (956812500,7108156481362,1), (958906535,98372638327841,1),
  (964009535,8112458317841,1), (964467000,34404581887612,1), (965540435,31478198465591,1), (971271000,72680236179487,1), (978925500,99976661585737,0), (987090300,70241755509862,1),
  (988503935,3635844551216,0), (1001889000,55756452427612,0), (1003302635,19322190351341,1), (1032900035,50694881951591,1), (1057394435,46218268184966,0), (1071119700,95257412926612,1),
  (1071630000,38226081444487,0), (1079284500,65522506850737,1), (1086428700,23740778362237,1), (1095156635,34062260070716,0), (1096687535,57428000218466,1), (1117046700,6816994610362,0),
  (1119651035,29585646304091,0), (1132015500,15357742826362,1), (1142614535,1743292389716,1), (1147717535,37592597756591,1), (1164047135,76644683704466,0), (1165578035,100010423852216,0),
  (1186447500,69344006407612,1), (1201756500,123936857220112,0), (1208560500,36103026135112,0), (1208900700,82155128731612,0), (1216608035,80175021390341,1), (1216725300,6368120059237,0),
  (1239571535,52332667475966,0), (1240029000,8200013497612,0), (1241102435,75698407623716,0), (1247173200,92527770385987,0), (1247683500,35496438903862,0), (1257432035,114750493571591,1),
  (1262652300,44037187119862,1), (1280395535,86908139657216,0), (1287029435,20013699794966,0), (1308462035,94915091109716,1), (1326322535,31223431828466,1), (1361650500,77593592752612,0),
  (1362501000,66614363866987,1), (1369305000,104890018158862,1), (1369645200,24832635378487,0), (1377469800,75155112082987,1), (1378883435,34753769514341,1), (1392268500,60669809000737,0),
  (1392608700,106721911597237,0), (1395213035,73805855462216,1), (1400316035,109655160829091,1), (1401846935,6911415599966,1), (1418176535,45963501547841,1), (1446243035,53970453000341,0),
  (1462572635,93022538948216,0), (1469664000,70435863423862,1), (1484122500,9898457745112,0), (1484973000,125028714236362,0), (1485536135,65180185033841,1), (1487067035,88545925181591,1),
  (1492287300,106273037046112,0), (1492627500,26215654265737,0), (1499431500,64491308557612,1), (1500282000,53512079671987,0), (1507086000,91787733963862,1), (1507936500,80808505078237,0),
  (1515250800,62052827887987,0), (1522395000,20271099399487,1), (1532994035,32861217352841,1), (1538097035,68710522719716,0), (1554426635,107762608667591,0), (1555957535,5018863438466,1),
  (1578921035,103285994900966,0), (1584024035,13025814890966,0), (1599790500,30037153822612,1), (1615099500,84630004635112,1), (1624848035,47601287072216,0), (1630068300,93170752851112,0),
  (1631481935,106816332586841,1), (1644867000,78685449768862,1), (1645207200,124737552365362,1), (1645717500,67706220883237,0), (1646280635,122502678386966,0), (1647811535,19758933157841,0),
  (1652861700,25924492394737,1), (1653031800,48950543692987,1), (1653372000,95002646289487,0), (1661026500,122299071695737,0), (1667830500,34465240610737,1), (1670775035,118026064620341,0),
  (1675878035,27765884610341,0), (1683139500,89058091423237,0), (1692207635,66817970558216,0), (1721805035,98190662158466,0), (1729917000,115747929598237,1), (1738134635,11133262729466,1),
  (1760024700,29745991951612,0), (1760194800,52772043249862,1), (1761098135,109400394191966,0), (1768189500,11085875737,1)
])

set_option maxRecDepth 4096 in
private def orb45 : Orbit := (126109485376875, 40677358654, [
  (3572100,102202098845779,1), (6123600,103111979692654,1), (11109335,46281498503297,0), (19274135,38565708921797,1), (23526635,87092687421797,1), (24036935,118137821917172,1),
  (29087100,111300907314529,1), (49499100,118579954089529,1), (52050600,119489834936404,0), (69453635,106746113714297,1), (72462600,659396334529,0), (75014100,1569277181404,1),
  (114817500,40985315468029,0), (118389600,17037251578279,0), (120941100,17947132425154,1), (141353100,25226179200154,0), (143904600,26136060047029,0), (147476700,2187996157279,0),
  (157055135,97525987799297,1), (161817935,50988615417797,1), (164316600,33415106822029,0), (166868100,34324987668904,0), (169472435,12227691340922,1), (170440200,10376923779154,0),
  (187280100,41604034443904,1), (212795100,50702842912654,1), (216367200,26754779022904,1), (217780835,8612431442672,0), (218291135,39657565938047,0), (225945635,896641861172,0),
  (235758600,58891770534529,1), (262294200,43132634266654,0), (279134100,74359744931404,0), (302097600,82548672553279,0), (308221200,59510489510404,0), (309634835,47919284027672,0),
  (310145135,78964418523047,1), (314397635,1381911646172,1), (314907935,32427046141547,1), (321489000,114685664064904,1), (327612600,91647481022029,1), (345525935,3492835210922,1),
  (348024600,98926527797029,1), (367416000,4954033931779,0), (379035635,108444557961797,0), (383288135,30862051084922,1), (386690135,69683633884922,0), (390379500,13142961553654,0),
  (390942635,118210612384922,1), (391452935,23146261503422,0), (393951600,115304383040779,0), (398597135,79449688308047,0), (406251635,40688764231172,1), (413343000,21331889175529,1),
  (416915100,123493310662654,0), (465393600,14671561376404,1), (470379335,116706276051422,0), (470889635,21641925169922,1), (475142135,70168903669922,0), (478544135,108990486469922,0),
  (483306935,62453114088422,0), (490961435,23692190011547,0), (511320600,31049416620154,0), (516306335,10250216967047,1), (534284100,39238344242029,0), (536378135,12300481808672,1),
  (539269835,20076930113297,1), (539780135,51122064608672,0), (544032635,99649043108672,1), (544542935,4584692227172,0), (547434635,12361140531797,0), (551124000,70465454906779,0),
  (552197435,91933253527172,1), (559341635,22127194954922,0), (566996135,109475756254922,0), (574087500,78654382528654,1), (577659600,54706318638904,0), (580211100,55616199485779,1),
  (592851335,969432328922,1), (600623100,62895246260779,0), (605268635,41780621247422,1), (606746700,39857063217904,0), (608160335,49557069552047,0), (616325135,41841279970547,1),
  (620014500,95032237772404,1), (621087935,121413392965922,1), (623469335,98144706775172,1), (631634135,90428917193672,1), (642978000,103221165394279,0), (649101600,80182982351404,0),
  (677050835,79037208990797,0), (677561135,110082343486172,0), (681813635,32499836609297,1), (688905000,119599020638029,0), (692477100,95650956748279,0), (695028600,96560837595154,0),
  (697122635,81087473832422,1), (700014335,88863922137047,0), (704777135,42326549755547,0), (708179135,81148132555547,0), (712431635,3565625678672,1), (744527700,88990628949154,1),
  (753595835,69756424352672,1), (763919100,121127620460779,1), (766013135,110567613271172,0), (768904835,118344061575797,0), (769415135,23279710694297,0), (780759000,26245245748654,1),
  (784331100,2297181858904,0), (789486935,25329975535922,0), (796631135,81633402340547,0), (797141435,112678536835922,1), (807294600,10486109480779,0), (809846100,11395990327654,0),
  (826686000,42623100992404,0), (837795335,21714715637672,1), (850212635,62525904556172,0), (853221600,26863964724529,1), (859345200,3825781681654,1), (861269135,62586563279297,1),
  (866031935,16049190897797,1), (868923635,23825639202422,1), (873686435,103397752197797,1), (876185100,35052892346404,1), (878736600,35962773193279,0), (905272200,20203636925404,1),
  (919103135,92006043994922,0), (930159635,92066702718047,0), (947627100,60529556058904,0), (951199200,36581492169154,1), (957885935,55356043482797,1), (998539835,90501707661422,0),
  (999050135,121546842156797,1), (1010957135,5203411203047,0), (1011467435,36248545698422,1), (1013966100,84186458077654,1), (1016517600,85096338924529,1), (1018611635,92551972503047,1),
  (1020089700,61148275034779,0), (1022013635,5264069926172,0), (1034430935,46075258844672,0), (1052121335,71394209877047,0), (1059893100,100564313321404,1), (1062444600,101474194168279,1),
  (1066016700,77526130278529,0), (1067940635,24917496218672,0), (1075084835,81220923023297,0), (1079847635,34683550641797,1), (1082856600,108753240943279,0), (1090904135,34744209364922,1),
  (1102248000,14780747078029,0), (1103321435,75555398283422,0), (1105820100,116942168565154,0), (1108371600,117852049412029,0), (1110975935,36794474206547,1), (1131335100,126040977033904,0),
  (1134907200,102092913144154,1), (1136320835,23352501162047,1), (1151747100,7210538432029,1), (1159794635,64224348803672,1), (1167449135,25463424726797,1), (1171701635,73990403226797,0),
  (1179356135,35229479149922,0), (1200225600,24498274522654,1), (1220637600,31777321297654,0), (1225283135,54882905442422,0), (1226761200,8739138254779,0), (1240029000,63914312809279,0),
  (1243601100,39966248919529,1), (1246152600,40876129766404,0), (1248246635,64709618588672,1), (1262992500,72103240431154,0), (1272688200,25116993498529,1), (1285956000,80292168053029,0),
  (1289410835,4790931885797,0), (1295651700,33305921120404,1), (1297065335,92139493185797,1), (1305230135,84423703604297,0), (1308919500,88481095674904,1), (1309992935,37886331222797,0),
  (1331883000,96670023296779,0), (1332956435,47713044369047,0), (1338006600,73631840253904,0), (1373610335,82858708547672,0), (1386027635,123669897466172,0), (1404345600,97288742272654,1),
  (1406897100,98198623119529,0), (1408991135,7387125235547,1), (1410469200,74250559229779,0), (1424810435,87019896954047,0), (1429860600,106387550741404,0), (1433432700,82439486851654,1),
  (1446700500,11505176029279,1), (1452824100,114576478363279,0), (1462572635,114389112828047,1), (1465974635,27101210251172,0), (1469664000,19694103651154,0), (1470227135,75628188751172,1),
  (1473629135,114449771551172,1), (1475787600,122765405985154,0), (1481283635,75688847474297,1), (1485536135,124215825974297,1), (1492627500,27883031273029,1), (1493700935,116500036392797,0),
  (1519163100,12123895005154,0), (1531463135,17759766889922,0), (1546772135,66347404113047,1), (1548250200,123384124961029,1), (1550174135,105168986913047,0), (1562081135,114935041336172,0),
  (1567641600,29411631095779,1), (1594177200,13652494827904,1), (1603755635,86061489128672,0), (1607445000,68827669382404,1), (1610899835,16255430556422,0), (1611017100,44879605492654,1),
  (1613568600,45789486339529,1), (1618554335,103603991856422,0), (1634373635,57127278198047,1), (1654445435,59177543039672,0), (1656944100,61257460736404,0), (1659495600,62167341583279,1),
  (1663067700,38219277693529,0), (1679907600,69446388358279,0), (1684553135,125307682990547,0), (1708994700,54597132937279,1), (1722262500,109772307491779,1), (1748798100,94013171223904,1),
  (1754921700,70974988181029,1), (1756335335,36454785357047,1), (1764500135,28738995775547,1), (1768189500,40677358654,0)
])

set_option maxRecDepth 4096 in
private def orb46 : Orbit := (126109485376875, 128023020017, [
  (8505000,15110727631892,0), (30618000,79287656698142,1), (38665535,61173418707256,1), (39123000,94270361310017,0), (45927000,55812730848767,0), (49329000,36583915618142,0),
  (54432000,70795435460642,0), (56526035,109579079761006,0), (66339000,66549324841892,1), (67752635,96767957437006,1), (76545000,8862879150017,1), (79947000,115743549296267,0),
  (95256000,92268623446892,0), (113679635,113145812680756,0), (122472000,64547586978767,0), (125416535,8036377249756,1), (125874000,45318771748142,0), (130519535,93929129194756,0),
  (141183000,21843845898767,1), (158193000,51809255122517,1), (171343535,24414232493506,1), (176446535,110306984438506,1), (182570135,11603110169506,1), (183708000,96757368958142,1),
  (188811000,4859403423767,1), (199410035,118495912060381,1), (204120000,107493962951267,1), (211146935,13386476629381,0), (217270535,40792087737256,0), (228497135,27980965413256,1),
  (238140000,41315296021892,1), (240234035,48981015359131,0), (253449000,17840370172517,0), (268300535,16953209549131,0), (274424135,44358820657006,0), (275562000,82017299238767,0),
  (278964000,62788484008142,1), (291264035,25142137171006,1), (299376000,73525078001267,0), (301927500,90630837922517,0), (309124535,73547798224756,1), (321489000,11592521690642,1),
  (337191035,41519992414756,1), (347854500,20206060374392,1), (348927935,62520042360631,1), (352107000,90752155368767,1), (355051535,89925653468506,1), (360154535,49708920036631,0),
  (360612000,105734859980642,0), (371891435,70708969982506,1), (387828000,78013823512517,1), (394854935,78897897604381,1), (406081535,66086775280381,1), (417818435,87086825226256,1),
  (429045035,74275702902256,1), (435168635,101681314010131,1), (439708500,5465990655017,1), (440781935,95275752848131,1), (446905535,122681363956006,0), (452008535,82464630524131,0),
  (452466000,90994790261267,1), (458132135,109870241632006,1), (467775000,67519864411892,0), (474972035,90653558146006,1), (479682000,63273753793142,0), (489888000,5587308101267,1),
  (504059135,138611498881,1), (515796035,21138661444756,0), (525609000,118958461621892,1), (538759535,29327589066631,1), (549986135,16516466742631,1), (555599435,10110905580631,1),
  (561723035,37516516688506,0), (562180500,69885554613767,1), (566826035,123409268633506,1), (571536000,48533684073767,1), (574938000,29304868843142,1), (577489500,46410628764392,1),
  (578562935,18299833202506,0), (584686535,45705444310381,0), (589789535,5488710878506,1), (590247000,5829942993767,0), (592798500,22935702915017,1), (595913135,32894321986381,1),
  (597051000,93481797909392,0), (601526435,26488760824381,0), (617463000,104218391902517,1), (620865000,84989576671892,0), (632772000,80743466053142,1), (635716535,21866566122256,1),
  (651483000,38039724973142,0), (669343500,31670559045017,0), (673596000,102216654039392,1), (676540535,78461154797881,0), (681643535,38244421366006,1), (682101000,117199358651267,1),
  (704607035,46433348987881,1), (716343935,67433398933756,0), (722467535,94839010041631,0), (728028000,46774581103142,0), (739935000,42528470484392,0), (765450000,87476584320017,0),
  (768394535,111216865285381,1), (789264000,78984363082517,1), (803722500,91844012385017,0), (804573000,55509437233142,0), (822433500,49140271305017,1), (831161435,108378037043131,1),
  (834340500,44894160686267,1), (865351535,103755842341006,0), (877088435,124755892286881,1), (883212035,26052018017881,1), (883669500,81350053284392,1), (888315035,111944769962881,1),
  (893025000,59998182744392,0), (894438635,13240895693881,1), (898978500,57875127435017,0), (906175535,34240945639756,1), (926194500,30154090966892,0), (929139035,42429873261631,0),
  (938952000,115682890573142,0), (942354000,96454075342517,1), (944905500,113559835263767,1), (952102535,50618800883506,0), (956812500,109313724645017,1), (972972000,49504223643767,1),
  (980169035,18590995073506,1), (987430500,62363872946267,0), (990832500,43135057715642,0), (991905935,39591045019381,0), (998029535,66996656127256,0), (1018899000,105188931472517,0),
  (1020993035,75185583749131,0), (1030806000,100942820853767,0), (1032219635,62374461425131,1), (1043956535,83374511371006,1), (1046115000,77467895004392,0), (1049517000,58239079773767,1),
  (1072023035,51346705561006,0), (1079284500,47623803226892,1), (1082686500,28394987996267,0), (1089883535,99752366614756,0), (1094986535,59535633182881,1), (1109902500,673951528142,0),
  (1110753000,90448861753142,1), (1112847035,107941294236631,0), (1122660000,86202751134392,0), (1125211500,103308511055642,0), (1140913535,75913488426631,0), (1147037135,103319099534506,1),
  (1155829500,56358659356892,1), (1163877035,84102416048506,0), (1168587000,15777973586267,0), (1171989000,122658643732517,0), (1174540500,13654918276892,0), (1192964135,119696954778256,1),
  (1198577435,113291393616256,0), (1201756500,112043367185642,1), (1202607000,75708792033767,1), (1204701035,14587519347256,0), (1217065500,88568441336267,0), (1233225000,28758940335017,0),
  (1235776500,45864700256267,0), (1238891135,9965324645131,1), (1244504435,3559763483131,1), (1251085500,22389774406892,0), (1260441000,1037903866892,1), (1267467935,11748691105006,0),
  (1275750000,103672463394392,1), (1278301500,120778223315642,1), (1290431435,19937618726881,1), (1293610500,97303297466267,1), (1301658035,7126496402881,1), (1307781635,34532107510756,0),
  (1332733500,65336150379392,0), (1340388000,116653430143142,0), (1342482035,63721085078506,0), (1347585035,23504351646631,0), (1352295000,112407319524392,0), (1353708635,50909962754506,1),
  (1355697000,93178504293767,0), (1370548535,31693279268506,1), (1378660500,121020858208142,1), (1382913000,65457467825642,0), (1388409035,80098940322256,1), (1393512035,39882206890381,1),
  (1411372535,88287867944131,1), (1422599135,75476745620131,0), (1428212435,69071184458131,1), (1431391500,12138450198767,0), (1439439035,56260062134131,0), (1446700500,114773009726267,1),
  (1451175935,77260112080006,1), (1455205500,3646228961267,0), (1457299535,104665723187881,0), (1465411500,72069268646267,0), (1497102935,93637967323756,0), (1501132500,59330936790017,0),
  (1508329535,80826844999756,1), (1514453135,108232456107631,0), (1516441500,35856010940642,0), (1520066435,101826894945631,1), (1523245500,123507865856267,0), (1526190035,3123020676631,0),
  (1531293035,89015772621631,1), (1531750500,12381085091267,1), (1541956500,80804124776267,0), (1560380135,124610311351381,1), (1565993435,118204750189381,0), (1569172500,53083088308142,0),
  (1572117035,19500875920381,0), (1577677500,68065792920017,1), (1581930000,12502402537517,0), (1583343635,6689753596381,1), (1597239000,115136962065017,1), (1630408500,85292870287517,0),
  (1633810500,66064055056892,0), (1641007535,44067658786006,0), (1654222500,76800649050017,1), (1657847435,24850975300006,0), (1684840500,29850797351267,1), (1686934535,60445514029756,0),
  (1689093000,100396892345642,0), (1692037535,20228780597881,0), (1698161135,47634391705756,1), (1703774435,41228830543756,1), (1715458500,109010431029392,1), (1721124635,55823319327631,1),
  (1722262500,70552800568142,0), (1752880500,23602948869392,0), (1755825035,85012296895381,1), (1768189500,128023020017,1)
])

set_option maxRecDepth 4096 in
private def orb47 : Orbit := (2143861251406875, 1, [
  (55675535,1572226458715868,0), (69963935,1372998948484118,1), (70984535,746236625922743,0), (99901535,853481248407743,1), (101602535,1238118211743368,0), (115890935,1038890701511618,0),
  (116231135,1544590344460118,0), (147529535,904009964770868,1), (176446535,1011254587255868,1), (207744935,370674207566618,0), (237682535,1995017758897118,1), (299939135,208157356570118,0),
  (300619535,1219556642467118,1), (361175135,1191920528211368,0), (391452935,1178102471083493,0), (391793135,1683802114031993,0), (392473535,551340148522118,1), (421390535,658584771007118,0),
  (423091535,1043221734342743,0), (453709535,1535103320163368,0), (482626535,1642347942648368,1), (543862535,482249862882743,0), (545563535,866886826218368,0), (636396935,825432654834743,1),
  (667014935,1317314240655368,0), (697632935,1809195826475993,1), (698653535,1182433503914618,1), (727570535,1289678126399618,0), (759209135,1154797389658868,0), (759889535,22335424148993,1),
  (788806535,129580046633993,0), (819424535,621461632454618,1), (821125535,1006098595790243,1), (850722935,2124742504172243,1), (880660535,1605224804095868,1), (942917135,1962225653175743,1),
  (943597535,829763687665868,1), (972514535,937008310150868,1), (1003132535,1428889895971493,1), (1004833535,1813526859307118,0), (1034771135,1294009159230743,1), (1035451535,161547193720868,0),
  (1125604535,1252554987847118,1), (1126625135,625792665285743,0), (1156222535,1744436573667743,0), (1156902935,611974608157868,0), (1218479135,2101437422747618,0), (1249097135,449457757161368,0),
  (1279374935,435639700033493,1), (1309992935,927521285854118,1), (1401846935,259304791909118,1), (1402867535,1776403720754618,1), (1431784535,1883648343239618,0), (1433485535,124424055168368,0),
  (1462402535,231668677653368,0), (1463423135,1748767606498868,1), (1493700935,1734949549370993,0), (1525339535,1600068812630243,1), (1615492535,547215355349618,0), (1647811535,1423733904505868,0),
  (1677408935,398516561480993,1), (1707346535,2022860112811493,1), (1769603135,235999710484493,1), (1829818535,1846525204687118,1), (1831519535,87300916615868,0), (1861116935,1205944824997868,0),
  (1861457135,1711644467946368,1), (1862137535,579182502436493,1), (1983588935,1029609916873493,1), (2013526535,510092216797118,1), (2014206935,1521491502694118,0), (2045165135,375211480056368,0),
  (2074762535,1493855388438368,0), (2075783135,867093065876993,1), (2076463535,1878492351773993,1), (2105380535,1985736974258993,0), (2107081535,226512686187743,1), (2166616535,825638894493368,0),
  (2168317535,1210275857828993,0), (2197234535,1317520480313993,1), (2228873135,1182639743573243,0), (2229553535,50177778063368,1), (2258470535,157422400548368,1), (2290789535,1033940949704618,1),
  (2320727135,514423249628243,0), (2350324535,1633067158010243,0), (2382643535,365724455759618,1), (2442858935,1976249949962243,0), (2472796535,1456732249885868,1), (2504435135,1321851513145118,0),
  (2505115535,189389547635243,1), (2535053135,1813733098965743,1), (2535733535,681271133455868,0), (2595948935,147935376251618,0), (2656504535,120299261995868,0), (2688143135,2129279776661993,1),
  (2748358535,1595944019457743,1), (2749379135,969181696896368,0), (2779656935,955363639768493,1), (2809594535,435845939692118,0), (2811295535,820482903027743,0), (2872531535,1804246074668993,0),
  (2964385535,1136029580723993,0), (3025621535,2119792752365243,1), (3085156535,575057709263993,0), (3147072935,426358915395368,0), (3147413135,932058558343868,0), (3148093535,1943457844240868,1),
  (3178031135,1423940144164493,0), (3208308935,1410122087036618,0), (3238926935,1902003672857243,1), (3270565535,1767122936116493,1), (3299482535,1874367558601493,1), (3300162935,741905593091618,0),
  (3330780935,1233787178912243,1), (3331801535,607024856350868,0), (3361739135,87507156274493,0), (3393037535,1590788027992118,0), (3452572535,46052984890868,1), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb48 : Orbit := (2143861251406875, 19791458586701, [
  (7484400,616442790988826,0), (16552535,805489809646468,1), (23696735,1333875815043718,1), (24036935,1461125684415343,1), (30958200,636241798216826,1), (84932735,656378536460593,1),
  (122812200,2111886555678701,1), (139364735,1721606373258718,1), (183708000,827219722103576,1), (185291735,1749448727173093,0), (190852200,1299302300696201,0), (191192400,1423871054505701,1),
  (245284200,1935551647554326,0), (246527735,1071951448589968,0), (252088200,139204220930576,0), (306180000,650884813979201,1), (336798000,1142766399799826,0), (343942200,1614848978392451,0),
  (345525935,1656022161815968,0), (368659535,1733568273458968,0), (384308735,1155478510333093,0), (405178200,454750898626826,1), (406421735,851275013861218,0), (428992200,599118659664326,0),
  (430235735,1183320864247468,0), (482063400,737092991284451,1), (506780735,1944345204573718,1), (520846200,2074763417126201,0), (527650200,278415990502451,1), (552367535,1844937689116468,1),
  (582082200,914665337360576,1), (598294535,1872780043030843,0), (629252735,589350647407468,1), (636056735,990486783433093,0), (636396935,1117736652804718,1), (650122200,102081082378076,0),
  (665771400,1544521254801326,0), (675179735,617193001321843,1), (697292735,312989504849968,1), (711358200,1085844254019326,1), (727007400,384423175035701,0), (757625400,876304760856326,1),
  (765450000,1597524847067951,0), (772594200,2069607425660576,0), (835073735,396516566593093,1), (857644200,1053877106932451,1), (881340935,551608789879093,0), (918540000,1913071524764201,1),
  (919783535,2067676520431468,0), (942576935,2017972762702843,1), (965710535,2095518874345843,0), (971611200,2051045856384326,1), (981019535,1390179241848343,0), (986920200,1225056023591201,1),
  (1003472735,1213225614748093,1), (1017538200,1716937609411826,0), (1027286735,1545271465134343,0), (1042595735,839931832636843,0), (1057904735,134592200139343,0), (1063465200,1382829362439326,0),
  (1071970200,209325704863076,1), (1080357935,2101499824445968,1), (1088182535,740524317179593,1), (1102248000,576638536874201,0), (1103831735,162434554053718,1), (1119140735,1600956172963093,0),
  (1125041400,347300036483201,1), (1126284935,2129342178360343,1), (1141253735,1296752676491218,0), (1149418535,63027038596468,1), (1187180735,1324595030405593,1), (1202829935,746505267279718,1),
  (1210994735,1656640880791843,0), (1216555200,1698376040135576,0), (1225060200,524872382559326,0), (1264065935,69007988696593,1), (1287199535,146554100339593,1), (1308409200,1030159546190576,1),
  (1308749400,1154728300000076,0), (1309992935,96850342610968,0), (1339027200,1522041132011201,1), (1369645200,2013922717831826,0), (1386537935,857874682937218,1), (1400603400,486511806055076,0),
  (1408768200,1332300646076201,0), (1432124735,758467167479968,1), (1447773935,180377404354093,0), (1461499200,1345706223886826,0), (1469664000,47633812501076,0), (1470907535,257923515997093,0),
  (1485313200,1490073984924326,0), (1492457400,1962156563516951,0), (1508669735,1519491507806218,0), (1517174735,413015739283093,1), (1530900000,1031396984142326,0), (1532483735,1851537358192468,1),
  (1546549200,329975905158701,0), (1561518000,1523278569962951,1), (1584311400,1293940069571951,1), (1593719735,1174040079609343,1), (1614589200,1661252901583076,1), (1614929400,1785821655392576,1),
  (1622754000,363180490197326,1), (1653372000,855062076017951,1), (1661759735,897678937051843,0), (1675825200,501154821817451,0), (1677408935,319589173925968,1), (1700882735,524385154940593,1),
  (1716191735,1962906773849968,1), (1730257200,1137404168675576,1), (1737061200,1484917993458701,1), (1762118735,1990749127764343,1), (1784231735,1686545631292468,1), (1791493200,2121167340316826,0),
  (1799540735,981205998794968,0), (1823354735,1313251849181218,1), (1829255400,941270253323201,1), (1838323535,480662347312093,1), (1838663735,607912216683718,1), (1852729200,961069260551201,0),
  (1859533200,1308583085334326,1), (1884250535,508504701226468,1), (1899559535,1947026320135843,1), (1920769200,148485005568701,0), (1922012735,1770072693035593,0), (1928934000,994273845589826,0),
  (1951387200,640366591389326,1), (1961135735,1396778910924343,1), (1974861000,660165598617326,0), (1983248735,1092575414452468,0), (1998897935,514485651326593,1), (2007062735,1424621264838718,0),
  (2036437200,1768497524068076,1), (2044824935,542328005240968,0), (2066715000,2135810356079201,1), (2090751935,570170359155343,0), (2097673200,608399444302451,1), (2105720735,1881442108693093,0),
  (2128291200,1100281030123076,0), (2135435400,1572363608715701,0), (2144843735,1508148326581843,0), (2151647735,1909284462607468,1), (2166956735,1203944830109968,0), (2189527200,2084044201764326,1),
  (2205739535,703401178627093,1), (2227289400,904147114770701,1), (2250423000,799377368189201,0), (2251666535,731243532541468,1), (2274119735,554289905441218,0), (2274459935,681539774812843,0),
  (2281381200,1415827707819326,0), (2289428735,1992811524350593,1), (2289768935,2120061393722218,0), (2311999200,1907709293639951,0), (2313242735,180996123329968,1), (2318803200,111361867016201,1),
  (2328211535,1492267872867718,0), (2349421200,603243452836826,1), (2351004935,1442564115139093,0), (2389787735,942020463656218,1), (2396591735,1343156599681843,1), (2410997400,1711575378287576,0),
  (2434471200,1731374385515576,0), (2435374535,842612948198968,1), (2435714735,969862817570593,1), (2441275200,2078888210298701,1), (2441615400,59595712701326,0), (2451023735,264523185073093,0),
  (2465089200,79394719929326,1), (2473136735,2104180940008093,0), (2495367000,446707551940451,0), (2525985000,938589137761076,0), (2556603000,1430470723581701,0), (2558186735,1758729511811218,1),
  (2563747200,1902553302174326,0), (2594705400,375142390397576,1), (2619082535,953982363856468,1), (2641875935,904278606127843,0), (2686559400,1850787147859451,1), (2709693000,1746017401277951,1),
  (2718080735,1538053077082468,0), (2740651200,218606489501201,1), (2747455200,566120314284326,0), (2764007735,1565895430996843,1), (2771269200,710488075321826,1), (2778073200,1058001900104951,1),
  (2802790535,1065351779513968,1), (2803130735,1192601648885593,0), (2864026535,387854500930843,1), (2870267400,514354159969451,1), (2886479735,210900873830593,0), (2900885400,1006235745790076,0),
  (2924359200,1026034753018076,1), (2925602735,1981468343126218,1), (2947715735,1677264846654343,1), (2986838735,1303971064543093,1), (2992399200,213450498035576,0), (3002147735,598631432045593,0),
  (3015873000,233249505263576,0), (3016213200,357818259073076,1), (3023017200,705332083856201,0), (3053975400,1321782423486326,1), (3070187735,322270289488093,1), (3084253200,1689095255497451,0),
  (3085496735,1760791908397468,0), (3115211400,161684343720701,0), (3124279535,1260248256914593,0), (3124619735,1387498126286218,1), (3131763935,1915884131683468,1), (3138345000,56914597139201,0),
  (3138685200,181483350948701,1), (3145489200,528997175731826,0), (3168963000,548796182959826,1), (3185515535,582750978331468,1), (3192999935,1238386853100343,1), (3206725200,1512760347373076,0),
  (3208308935,533047220602843,1), (3253895735,433639705145593,1), (3254235935,560889574517218,1), (3260817000,2024440940421701,1), (3269204735,1872161324054968,0), (3292678535,2076957305069593,1),
  (3298579200,844543853428076,0), (3308327735,1498867541943718,1), (3315131735,1900003677969343,0), (3322393200,988911614465576,1), (3352671000,1356224446476701,0), (3383629200,1972674786106826,0),
  (3391676735,517166766888718,0), (3414247200,320695120520576,0), (3421051200,668208945303701,1), (3430799735,143872984777468,1), (3451669200,1160090531124326,0), (3475483200,1304458292161826,0),
  (3506101200,1796339877982451,1), (3513245400,124561205168201,0), (3514488935,1433283330500968,0), (3536379000,19791458586701,1)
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

private def orbList_22 : List Orbit := [orb44, orb45]
private lemma orbList_22_ok : ∀ o ∈ orbList_22, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_23 : List Orbit := [orb46, orb47]
private lemma orbList_23_ok : ∀ o ∈ orbList_23, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_24 : List Orbit := [orb48]
private lemma orbList_24_ok : ∀ o ∈ orbList_24, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24))))))))))))))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (forall_append orbList_12_ok (forall_append orbList_13_ok (forall_append orbList_14_ok (forall_append orbList_15_ok (forall_append orbList_16_ok (forall_append orbList_17_ok (forall_append orbList_18_ok (forall_append orbList_19_ok (forall_append orbList_20_ok (forall_append orbList_21_ok (forall_append orbList_22_ok (forall_append orbList_23_ok (orbList_24_ok))))))))))))))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [17183, 35768, 35873, 45533, 54458, 64118, 73358, 92573, 92783, 111473, 120818, 120923, 121133, 130058, 130583, 140033, 148958, 167858, 168383, 196418, 205868, 215318] [
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,52,41),(32,94,3),(6,64,126),(28,5,20),(44,6,12),(26,15,43),(10,72,22),(11,32,52),(13,86,96),(15,60,72),(45,63,75),(46,175,185),(22,45,70),(23,5,31),(30,72,81),(40,23,9),(48,52,57),(47,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,28,57),(32,130,109),(6,19,137),(28,105,140),(44,63,82),(25,19,37),(9,19,46),(8,5,34),(13,100,19),(15,104,17),(45,179,190),(46,40,54),(21,10,42),(24,1,30),(30,97,113),(33,19,16),(48,129,136),(47,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,26,73),(32,41,22),(6,178,95),(28,208,36),(44,169,179),(27,0,16),(7,25,5),(5,44,24),(16,30,46),(14,82,7),(45,223,3),(46,9,23),(18,15,3),(19,8,30),(29,101,113),(37,15,13),(48,26,32),(47,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,13,49),(32,104,128),(6,116,60),(28,199,38),(44,220,9),(26,67,124),(10,64,48),(11,73,45),(13,41,62),(15,102,23),(45,90,111),(46,183,204),(22,73,54),(23,70,55),(30,108,1),(40,8,12),(48,60,73),(47,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,5,8),(32,73,138),(6,130,110),(28,98,154),(44,224,13),(26,34,107),(12,30,18),(4,23,17),(16,40,75),(14,27,52),(45,95,122),(46,105,127),(17,58,51),(20,34,25),(29,8,29),(31,22,4),(48,91,105),(47,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,69,65),(32,140,60),(6,61,73),(28,91,157),(44,46,71),(25,38,16),(9,15,18),(8,25,28),(13,54,92),(15,41,77),(45,193,220),(46,44,72),(21,31,35),(24,44,45),(30,7,27),(33,31,18),(48,135,150),(47,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,56,65),(32,23,165),(6,159,5),(28,88,168),(44,140,163),(26,16,116),(12,40,53),(4,20,33),(16,13,48),(14,20,55),(45,109,140),(46,109,139),(17,49,1),(20,4,17),(29,100,13),(36,13,6),(48,97,113),(47,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,25,8),(32,55,110),(6,69,176),(28,170,70),(44,138,171),(27,36,26),(7,21,42),(5,40,21),(16,37,88),(14,60,15),(45,24,57),(46,20,62),(18,6,31),(19,44,19),(29,46,76),(37,8,19),(48,37,51),(47,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,23,34),(32,57,112),(6,191,97),(28,166,66),(44,113,153),(26,105,81),(10,16,49),(11,29,71),(13,61,14),(15,31,85),(45,125,163),(46,194,231),(22,13,55),(23,35,69),(30,117,19),(38,8,18),(48,74,94),(47,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,2,65),(32,11,143),(6,103,68),(28,158,80),(44,45,91),(27,30,31),(7,29,24),(5,38,28),(16,8,72),(14,51,17),(45,32,87),(46,25,71),(18,1,41),(19,22,16),(29,25,60),(41,0,4),(48,41,63),(47,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,68,1),(32,156,154),(6,156,153),(28,55,196),(44,8,59),(25,21,28),(9,4,3),(8,21,20),(13,60,26),(15,14,88),(45,227,42),(46,57,108),(21,12,11),(24,32,31),(30,56,104),(33,23,22),(48,147,178),(47,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,67,15),(32,64,63),(6,120,119),(28,149,89),(44,118,165),(27,4,9),(7,11,10),(5,15,14),(16,92,57),(14,3,63),(45,35,98),(46,27,84),(18,17,16),(19,32,31),(29,72,104),(37,22,21),(48,42,70),(47,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,64,41),(32,67,66),(6,37,36),(28,147,83),(44,96,149),(26,7,25),(10,6,5),(11,66,65),(13,20,85),(15,73,37),(45,137,188),(46,198,16),(22,39,38),(23,26,25),(30,17,54),(38,21,20),(48,78,108),(47,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,55,1),(32,40,78),(6,49,79),(28,53,206),(44,99,154),(26,118,4),(12,34,41),(4,18,25),(16,22,93),(14,91,62),(45,143,201),(46,119,178),(17,31,41),(20,53,61),(29,45,84),(36,5,14),(48,110,142),(47,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,50,73),(32,134,5),(6,51,82),(28,143,92),(44,167,222),(26,72,104),(10,56,61),(11,27,36),(13,0,74),(15,10,92),(45,144,202),(46,201,21),(22,0,10),(23,46,56),(30,63,118),(40,14,19),(48,81,112),(47,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,36,20),(32,19,98),(6,67,134),(28,137,95),(44,5,64),(26,137,40),(10,33,50),(11,61,12),(13,91,63),(15,63,40),(45,154,210),(46,206,29),(22,30,56),(23,66,12),(30,123,41),(35,20,11),(48,82,116),(47,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,28,57),(32,163,109),(6,81,175),(28,41,9),(44,10,73),(26,109,13),(12,51,20),(4,14,46),(16,90,77),(14,86,66),(45,159,219),(46,125,191),(17,26,52),(20,26,57),(29,24,70),(42,1,3),(48,114,149),(47,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,4,34),(32,111,141),(6,117,66),(28,29,18),(44,152,223),(26,90,23),(12,6,54),(4,12,60),(16,59,49),(14,78,69),(45,169,4),(46,128,205),(17,17,3),(20,62,47),(29,2,56),(31,9,14),(48,120,161),(47,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,78,27),(32,28,51),(6,118,70),(28,123,112),(44,219,60),(26,47,123),(10,25,7),(11,22,7),(13,44,35),(15,0,97),(45,170,5),(46,212,47),(22,60,40),(23,57,40),(30,24,79),(35,8,13),(48,88,132),(47,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,37,73),(32,122,96),(6,80,133),(28,15,26),(44,116,191),(25,3,39),(9,16,29),(8,14,30),(13,43,50),(15,93,99),(45,40,131),(46,74,157),(21,41,1),(24,46,10),(30,96,37),(39,9,7),(48,171,209),(47,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,24,20),(32,12,25),(6,98,177),(28,10,30),(44,181,41),(25,24,18),(9,47,20),(8,46,12),(13,23,39),(15,35,50),(45,44,141),(46,78,165),(21,14,37),(24,12,33),(30,23,92),(33,0,3),(48,172,215),(47,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,13,49),(32,65,128),(6,116,24),(28,3,38),(44,22,120),(25,48,46),(9,34,5),(8,13,49),(13,9,28),(15,84,103),(45,54,155),(46,83,171),(21,39,13),(24,26,6),(30,71,25),(43,4,7),(48,173,219),(47,0,26),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [215633, 224558, 234323, 234533, 243458, 252908, 253433, 262568, 271808, 291023, 291233, 300158, 309608, 310133, 319373, 319583, 347408, 347723, 356858, 357068, 376073, 385523] [
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,10,15),(32,160,43),(6,194,107),(28,100,132),(44,112,201),(26,82,79),(10,42,8),(11,50,23),(13,65,87),(15,33,53),(45,200,53),(46,219,80),(22,3,41),(23,14,60),(30,30,107),(40,18,5),(48,101,155),(47,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,3,49),(32,132,46),(6,12,147),(28,0,48),(44,119,206),(26,48,59),(12,64,42),(4,9,54),(16,73,94),(14,57,81),(45,205,60),(46,140,3),(17,61,43),(20,45,27),(29,57,12),(31,5,21),(48,133,184),(47,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,64,41),(32,105,66),(6,106,76),(28,93,146),(44,44,143),(27,22,29),(7,4,43),(5,11,5),(16,10,39),(14,54,85),(45,119,218),(46,51,150),(18,38,33),(19,14,6),(29,63,23),(37,9,2),(48,67,122),(47,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,62,73),(32,107,70),(6,26,3),(28,90,144),(44,20,124),(26,68,89),(10,60,51),(11,49,40),(13,36,64),(15,24,56),(45,211,74),(46,221,94),(22,68,58),(23,61,49),(30,12,86),(38,9,4),(48,106,165),(47,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,53,27),(32,76,80),(6,40,43),(28,201,61),(44,23,133),(26,37,66),(12,19,21),(4,5,8),(16,38,78),(14,48,84),(45,216,88),(46,144,18),(17,53,54),(20,18,19),(29,40,108),(36,28,29),(48,137,191),(47,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,38,57),(32,142,13),(6,52,88),(28,194,65),(44,98,202),(26,96,2),(12,59,2),(4,38,50),(16,25,64),(14,94,37),(45,221,100),(46,148,22),(17,19,28),(20,37,49),(29,82,50),(31,16,25),(48,139,195),(47,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,33,49),(32,50,100),(6,54,91),(28,76,152),(44,164,42),(26,53,100),(10,10,23),(11,46,68),(13,2,45),(15,15,59),(45,222,101),(46,227,103),(22,61,72),(23,29,41),(30,115,70),(35,14,18),(48,111,174),(47,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,23,34),(32,27,112),(6,191,55),(28,185,66),(44,150,27),(25,8,30),(9,43,6),(8,43,7),(13,34,79),(15,8,58),(45,89,204),(46,92,202),(21,45,15),(24,47,15),(30,80,46),(33,24,11),(48,180,4),(47,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,14,34),(32,86,36),(6,83,183),(28,182,75),(44,7,125),(26,83,9),(12,15,44),(4,36,3),(16,0,41),(14,87,38),(45,228,120),(46,151,34),(17,9,44),(20,12,39),(29,62,37),(36,7,1),(48,144,203),(47,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,63,57),(32,123,159),(6,2,157),(28,59,186),(44,4,135),(27,8,43),(7,44,31),(5,8,45),(16,20,82),(14,35,90),(45,157,36),(46,65,188),(18,18,11),(19,0,34),(29,0,93),(37,3,10),(48,79,148),(47,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,61,8),(32,126,161),(6,121,77),(28,54,181),(44,214,110),(26,24,122),(10,52,37),(11,44,31),(13,46,1),(15,2,65),(45,12,138),(46,1,124),(22,42,26),(23,38,28),(30,62,40),(38,5,10),(48,121,188),(47,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,52,41),(32,94,3),(6,135,126),(28,162,94),(44,221,121),(26,131,97),(12,10,3),(4,0,62),(16,45,15),(14,31,89),(45,14,150),(46,158,53),(17,33,29),(20,0,63),(29,89,69),(36,23,2),(48,151,218),(47,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,37,73),(32,158,96),(6,146,169),(28,153,99),(44,62,186),(26,55,33),(12,49,55),(4,34,42),(16,34,4),(14,74,43),(45,21,161),(46,161,60),(17,63,4),(20,20,28),(29,22,6),(31,10,3),(48,154,225),(47,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,32,65),(32,71,18),(6,148,172),(28,43,193),(44,134,28),(26,10,129),(10,71,9),(11,42,51),(13,15,88),(15,98,70),(45,22,162),(46,4,136),(22,33,43),(23,3,17),(30,44,28),(35,9,2),(48,124,194),(47,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,22,65),(32,135,115),(6,45,99),(28,40,205),(44,218,127),(27,25,21),(7,39,6),(5,27,41),(16,79,47),(14,71,46),(45,173,67),(46,69,208),(18,40,5),(19,40,7),(29,32,16),(37,16,14),(48,84,164),(47,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,19,15),(32,137,117),(6,164,21),(28,37,200),(44,198,103),(26,73,64),(10,47,62),(11,10,30),(13,102,75),(15,45,13),(45,26,171),(46,7,142),(22,69,11),(23,30,50),(30,95,78),(38,15,13),(48,127,196),(47,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,66,27),(32,47,157),(6,15,155),(28,133,118),(44,115,29),(26,27,52),(12,29,4),(4,31,15),(16,76,65),(14,59,50),(45,43,199),(46,170,90),(17,48,30),(20,33,13),(29,97,92),(42,0,2),(48,163,3),(47,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,62,73),(32,145,70),(6,90,38),(28,25,11),(44,199,122),(27,44,3),(7,37,26),(5,6,35),(16,30,21),(14,13,7),(45,189,106),(46,76,225),(18,7,43),(19,29,21),(29,55,51),(37,30,17),(48,92,177),(47,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,51,57),(32,113,83),(6,28,8),(28,130,122),(44,180,104),(26,91,128),(12,0,56),(4,61,56),(16,56,51),(14,9,6),(45,51,209),(46,172,95),(17,10,5),(20,51,40),(29,30,26),(36,15,8),(48,169,6),(47,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,48,8),(32,114,85),(6,145,128),(28,125,119),(44,166,88),(25,35,1),(9,14,7),(8,38,27),(13,84,80),(15,78,74),(45,151,62),(46,107,28),(21,22,17),(24,43,40),(30,94,90),(43,5,3),(48,199,35),(47,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,21,1),(32,152,29),(6,140,180),(28,13,22),(44,178,111),(27,12,32),(7,32,45),(5,25,31),(16,85,89),(14,49,56),(45,208,132),(46,87,10),(18,19,34),(19,26,35),(29,81,86),(37,11,20),(48,99,187),(47,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,9,27),(32,35,133),(6,151,27),(28,8,27),(44,19,184),(27,33,10),(7,20,33),(5,4,20),(16,71,83),(14,95,12),(45,212,147),(46,89,14),(18,45,12),(19,42,13),(29,17,21),(34,0,4),(48,102,189),(47,0,48),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [394868, 404318, 432668, 432983, 441908, 442433, 451358, 451673, 461018, 470783, 498608, 508583, 517718, 526958, 546173, 564758, 565283, 574418, 574523, 574733, 612218, 621458] [
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,77,41),(32,15,147),(6,14,114),(28,109,138),(44,217,155),(25,25,7),(9,44,22),(8,33,9),(13,22,42),(15,62,79),(45,174,112),(46,113,52),(21,8,38),(24,3,28),(30,48,57),(39,6,3),(48,210,47),(47,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,62,73),(32,69,70),(6,26,158),(28,103,144),(44,58,228),(25,49,33),(9,28,8),(8,8,44),(13,5,31),(15,4,29),(45,181,123),(46,117,58),(21,34,18),(24,17,49),(30,105,121),(33,25,26),(48,213,50),(47,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,21,1),(32,79,29),(6,71,100),(28,86,161),(44,40,225),(25,12,11),(9,25,30),(8,29,40),(13,60,101),(15,48,88),(45,197,152),(46,123,79),(21,46,3),(24,11,18),(30,10,31),(33,5,30),(48,220,68),(47,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,18,41),(32,4,119),(6,149,181),(28,184,52),(44,131,85),(26,130,127),(10,32,38),(11,3,11),(13,20,56),(15,101,37),(45,104,52),(46,31,218),(22,17,27),(23,65,72),(30,85,116),(38,6,27),(48,156,10),(47,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,11,1),(32,144,131),(6,165,25),(28,84,172),(44,137,89),(26,98,110),(12,50,5),(4,24,45),(16,22,66),(14,25,62),(45,113,58),(46,190,143),(17,12,32),(20,24,41),(29,105,19),(36,24,21),(48,182,34),(47,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,6,73),(32,52,44),(6,167,29),(28,176,58),(44,196,156),(26,54,63),(10,1,26),(11,35,56),(13,0,47),(15,46,92),(45,114,59),(46,33,222),(22,52,2),(23,11,36),(30,16,39),(40,0,22),(48,158,14),(47,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,78,27),(32,28,51),(6,182,70),(28,77,180),(44,200,161),(26,18,42),(12,32,57),(4,57,21),(16,6,52),(14,68,21),(45,118,71),(46,192,149),(17,42,6),(20,42,8),(29,44,68),(31,12,15),(48,185,39),(47,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,75,73),(32,116,149),(6,59,150),(28,174,68),(44,57,16),(27,40,46),(7,41,12),(5,22,43),(16,62,9),(14,24,67),(45,18,215),(46,101,56),(18,4,20),(19,46,18),(29,112,31),(41,5,1),(48,117,222),(47,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,61,8),(32,89,161),(6,121,39),(28,69,181),(44,18,215),(25,32,44),(9,23,48),(8,6,36),(13,17,69),(15,90,39),(45,214,182),(46,129,98),(21,19,44),(24,5,35),(30,33,66),(33,20,2),(48,227,80),(47,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,43,1),(32,61,8),(6,18,166),(28,155,73),(44,175,151),(26,108,5),(10,66,53),(11,1,48),(13,57,16),(15,87,44),(45,129,99),(46,39,8),(22,4,62),(23,73,63),(30,42,77),(40,10,3),(48,166,25),(47,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,10,15),(32,160,43),(6,57,107),(28,51,209),(44,95,77),(26,57,136),(12,43,58),(4,22,35),(16,31,5),(14,4,75),(45,149,128),(46,203,182),(17,55,7),(20,9,22),(29,49,91),(36,17,27),(48,193,55),(47,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,71,34),(32,139,58),(6,75,152),(28,135,97),(44,0,216),(26,74,28),(10,40,63),(11,70,21),(13,97,76),(15,71,51),(45,156,134),(46,49,32),(22,65,14),(23,13,45),(30,4,47),(35,3,17),(48,175,38),(47,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,60,20),(32,108,72),(6,16,122),(28,34,7),(44,213,203),(25,17,6),(9,13,38),(8,4,26),(13,23,8),(15,66,50),(45,13,6),(46,141,130),(21,47,27),(24,42,19),(30,93,22),(33,13,7),(48,0,107),(47,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,47,20),(32,2,6),(6,109,46),(28,31,17),(44,81,65),(26,111,80),(12,38,23),(4,51,30),(16,86,80),(14,40,32),(45,165,160),(46,210,199),(17,14,57),(20,65,43),(29,78,11),(36,30,33),(48,200,71),(47,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,18,41),(32,31,119),(6,20,22),(28,120,121),(44,78,79),(27,14,15),(7,13,14),(5,16,17),(16,10,11),(14,83,85),(45,82,83),(46,115,116),(18,21,22),(19,36,37),(29,15,73),(37,23,6),(48,140,20),(47,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,76,57),(32,59,54),(6,168,31),(28,16,32),(44,136,142),(26,76,103),(12,14,33),(4,49,1),(16,25,35),(14,29,37),(45,186,196),(46,216,224),(17,65,21),(20,11,30),(29,38,99),(31,0,27),(48,211,86),(47,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,70,49),(32,155,153),(6,170,34),(28,108,126),(44,194,204),(26,36,62),(10,34,55),(11,64,13),(13,2,18),(15,49,59),(45,187,198),(46,61,68),(22,34,64),(23,67,21),(30,53,6),(35,0,21),(48,183,58),(47,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,59,34),(32,127,162),(6,108,4),(28,6,35),(44,177,187),(25,4,15),(9,1,31),(8,1,17),(13,34,52),(15,42,58),(45,48,61),(46,155,168),(21,36,5),(24,27,2),(30,29,100),(33,6,14),(48,9,134),(47,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,58,49),(32,38,75),(6,63,161),(28,107,134),(44,54,66),(27,34,45),(7,9,34),(5,36,13),(16,67,84),(14,26,39),(45,102,116),(46,121,135),(18,42,13),(19,27,10),(29,42,103),(37,4,12),(48,146,30),(47,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,55,1),(32,40,78),(6,185,79),(28,102,131),(44,37,50),(26,95,135),(10,3,39),(11,26,59),(13,94,3),(15,95,5),(45,194,207),(46,63,73),(22,71,29),(23,18,52),(30,111,52),(38,7,12),(48,186,65),(47,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,6,73),(32,21,44),(6,167,186),(28,192,58),(44,2,30),(25,40,22),(9,37,39),(8,48,3),(13,73,10),(15,26,64),(45,76,110),(46,163,193),(21,26,28),(24,36,41),(30,110,64),(43,0,2),(48,16,153),(47,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,75,73),(32,81,149),(6,59,115),(28,190,68),(44,94,129),(26,38,132),(12,1,24),(4,47,58),(16,34,81),(14,8,43),(45,224,19),(46,229,26),(17,45,59),(20,60,10),(29,87,54),(31,23,6),(48,226,115),(47,0,70),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [621668, 631223, 640358, 640673, 640883, 649808, 650333, 668708, 669233, 678158, 687923, 688133, 697058, 707033, 716273, 725408, 735383, 753968, 763208, 772973, 773183, 782423] [
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,72,20),(32,82,150),(6,184,32),(28,187,64),(44,76,106),(25,13,2),(9,17,32),(8,16,32),(13,58,103),(15,76,9),(45,85,121),(46,166,197),(21,43,6),(24,0,14),(30,32,3),(39,0,2),(48,17,159),(47,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,56,65),(32,53,165),(6,159,42),(28,72,168),(44,17,55),(27,17,7),(7,7,27),(5,32,10),(16,79,23),(14,5,46),(45,139,177),(46,134,174),(18,23,46),(19,20,38),(29,95,65),(37,31,18),(48,162,49),(47,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,45,49),(32,30,7),(6,92,10),(28,179,78),(44,3,47),(26,19,3),(12,28,60),(4,43,13),(16,3,53),(14,92,45),(45,1,37),(46,230,38),(17,37,8),(20,31,1),(29,67,41),(36,18,10),(48,228,125),(47,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,42,15),(32,118,92),(6,174,85),(28,67,175),(44,93,139),(27,41,35),(7,36,15),(5,12,34),(16,58,12),(14,44,2),(45,145,184),(46,137,180),(18,0,24),(19,28,15),(29,28,110),(34,5,3),(48,167,53),(47,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,39,41),(32,120,93),(6,94,13),(28,63,169),(44,75,114),(26,119,101),(10,44,11),(11,53,25),(13,86,37),(15,12,72),(45,2,38),(46,77,112),(22,6,44),(23,20,64),(30,91,61),(40,20,16),(48,197,96),(47,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,31,1),(32,91,103),(6,111,50),(28,171,85),(44,80,123),(26,87,78),(12,65,45),(4,10,55),(16,87,42),(14,41,1),(45,8,47),(46,0,43),(17,0,46),(20,50,32),(29,111,90),(31,7,8),(48,230,130),(47,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,26,73),(32,10,22),(6,113,53),(28,57,178),(44,146,185),(26,44,39),(10,19,65),(11,19,2),(13,68,24),(15,67,18),(45,9,49),(46,82,120),(22,36,15),(23,42,22),(30,20,122),(35,4,6),(48,201,100),(47,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,7,57),(32,37,136),(6,141,144),(28,159,96),(44,212,38),(26,70,88),(12,22,25),(4,7,11),(16,56,26),(14,36,6),(45,16,68),(46,2,55),(17,56,60),(20,21,23),(29,94,80),(36,32,12),(48,234,138),(47,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,3,49),(32,132,46),(6,142,147),(28,45,189),(44,53,107),(26,26,46),(10,36,41),(11,18,20),(13,41,4),(15,57,23),(45,17,69),(46,88,133),(22,28,31),(23,7,10),(30,2,106),(40,7,17),(48,204,109),(47,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,74,8),(32,99,56),(6,154,193),(28,150,101),(44,56,117),(26,133,21),(12,61,7),(4,41,52),(16,40,18),(14,80,52),(45,25,84),(46,5,64),(17,22,34),(20,38,54),(29,27,10),(31,17,11),(48,235,143),(47,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,55,1),(32,74,78),(6,49,124),(28,39,206),(44,210,48),(27,5,18),(7,3,16),(5,29,3),(16,85,60),(14,77,56),(45,176,230),(46,147,214),(18,9,26),(19,11,23),(29,36,20),(37,24,26),(48,176,77),(47,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,53,27),(32,76,80),(6,173,43),(28,33,203),(44,190,24),(26,12,58),(10,58,12),(11,15,38),(13,7,89),(15,52,27),(45,31,97),(46,91,146),(22,20,46),(23,53,1),(30,101,84),(38,22,23),(48,212,119),(47,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,44,65),(32,45,90),(6,187,84),(28,141,114),(44,197,31),(26,121,35),(12,16,46),(4,37,4),(16,13,1),(14,72,55),(45,33,107),(46,11,75),(17,15,47),(20,14,44),(29,7,107),(36,9,20),(48,5,152),(47,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,25,8),(32,26,110),(6,9,139),(28,23,4),(44,108,173),(26,138,65),(10,4,57),(11,14,63),(13,78,66),(15,43,30),(45,41,117),(46,96,160),(22,12,66),(23,24,68),(30,75,69),(35,1,12),(48,216,128),(47,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,17,8),(32,84,34),(6,101,58),(28,21,14),(44,193,39),(27,19,47),(7,46,35),(5,9,46),(16,37,32),(14,22,15),(45,192,28),(46,153,228),(18,25,14),(19,2,39),(29,61,58),(37,5,29),(48,179,90),(47,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,6,73),(32,52,44),(6,33,29),(28,127,124),(44,176,25),(26,30,120),(12,13,8),(4,2,65),(16,70,68),(14,16,14),(45,55,133),(46,15,97),(17,39,35),(20,6,3),(29,35,34),(36,25,22),(48,7,170),(47,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,67,15),(32,32,63),(6,47,74),(28,12,19),(44,90,170),(26,49,8),(10,0,14),(11,43,55),(13,33,38),(15,83,89),(45,56,148),(46,100,177),(22,37,47),(23,9,23),(30,109,114),(35,10,15),(48,223,141),(47,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,40,27),(32,62,9),(6,6,86),(28,111,136),(44,147,231),(25,31,26),(9,21,40),(8,11,35),(13,48,59),(15,19,36),(45,172,23),(46,196,50),(21,4,29),(24,4,24),(30,8,15),(43,1,6),(48,43,217),(47,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,30,27),(32,129,106),(6,96,17),(28,110,145),(44,1,97),(26,0,139),(12,47,26),(4,63,39),(16,6,27),(14,0,21),(45,80,178),(46,24,114),(17,23,62),(20,15,55),(29,102,3),(31,24,20),(48,13,181),(47,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,16,20),(32,102,125),(6,192,143),(28,204,42),(44,162,26),(27,6,11),(7,38,28),(5,7,37),(16,43,74),(14,93,23),(45,226,91),(46,167,30),(18,10,47),(19,33,25),(29,109,14),(37,0,1),(48,190,118),(47,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,13,49),(32,104,128),(6,116,60),(28,199,38),(44,145,9),(26,17,32),(10,46,28),(11,41,28),(13,72,98),(15,69,94),(45,90,185),(46,104,204),(22,22,5),(23,27,2),(30,60,76),(38,0,3),(48,231,160),(47,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,3,49),(32,164,46),(6,12,188),(28,197,48),(44,230,101),(27,27,39),(7,23,18),(5,26,23),(16,33,61),(14,42,70),(45,229,103),(46,169,35),(18,32,27),(19,3,47),(29,48,64),(34,6,9),(48,192,123),(47,0,92),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [782633, 801218, 819908, 829673, 848258, 848573, 857918, 867158, 867683, 886583, 914933, 933833, 952208, 971318, 971423, 971633, 980873, 990218, 999668, 1009433, 1018358, 1018568] [
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,0,1),(32,166,49),(6,132,112),(28,191,44),(44,208,86),(26,84,112),(10,20,15),(11,8,4),(13,57,90),(15,7,44),(45,96,195),(46,106,211),(22,57,49),(23,47,37),(30,119,13),(40,21,6),(48,233,168),(47,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,54,15),(32,24,1),(6,78,125),(28,82,164),(44,36,148),(25,41,9),(9,33,41),(8,37,47),(13,70,11),(15,54,96),(45,203,73),(46,207,86),(21,20,30),(24,25,37),(30,14,34),(33,15,10),(48,48,237),(47,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,29,41),(32,148,20),(6,189,93),(28,74,183),(44,195,87),(26,99,31),(12,37,9),(4,59,29),(16,17,69),(14,76,30),(45,124,231),(46,36,152),(17,2,36),(20,64,35),(29,47,79),(31,18,26),(48,24,205),(47,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,14,34),(32,121,36),(6,83,23),(28,165,75),(44,130,14),(27,42,20),(7,30,19),(5,1,30),(16,54,14),(14,73,33),(45,27,158),(46,179,67),(18,44,28),(19,24,12),(29,53,85),(37,25,7),(48,202,145),(47,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,70,49),(32,155,153),(6,35,34),(28,60,202),(44,174,83),(26,6,117),(12,36,35),(4,28,27),(16,73,36),(14,18,81),(45,136,30),(46,42,173),(17,25,24),(20,58,56),(29,75,106),(31,2,1),(48,28,221),(47,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,67,15),(32,64,63),(6,120,119),(28,149,89),(44,34,165),(27,37,24),(7,0,47),(5,0,47),(16,28,91),(14,64,34),(45,35,175),(46,184,84),(18,37,36),(19,5,4),(29,33,71),(41,3,2),(48,206,157),(47,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,53,27),(32,42,80),(6,173,7),(28,50,203),(44,229,141),(25,29,20),(9,26,35),(8,31,41),(13,81,53),(15,32,1),(45,0,135),(46,217,111),(21,49,7),(24,13,20),(30,67,120),(33,8,17),(48,64,19),(47,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,40,27),(32,101,9),(6,65,131),(28,47,1),(44,92,226),(26,134,126),(12,52,11),(4,26,48),(16,38,19),(14,10,84),(45,153,45),(46,46,186),(17,16,38),(20,29,46),(29,52,98),(36,26,4),(48,31,229),(47,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,36,20),(32,19,98),(6,67,134),(28,137,95),(44,158,64),(26,92,85),(10,2,29),(11,37,58),(13,21,99),(15,28,3),(45,154,46),(46,122,29),(22,59,7),(23,16,39),(30,74,5),(40,2,13),(48,11,198),(47,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,11,1),(32,144,131),(6,102,25),(28,128,106),(44,70,209),(26,75,94),(10,27,67),(11,33,9),(13,94,77),(15,20,5),(45,164,66),(46,126,41),(22,48,18),(23,62,33),(30,51,112),(38,16,14),(48,15,208),(47,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,48,8),(32,151,85),(6,145,163),(28,117,119),(44,51,205),(26,125,41),(10,21,30),(11,0,5),(13,46,49),(15,61,65),(45,183,105),(46,132,59),(22,1,8),(23,51,58),(30,83,26),(38,1,19),(48,18,224),(47,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,22,65),(32,97,115),(6,179,56),(28,104,129),(44,188,132),(26,114,51),(10,43,68),(11,72,24),(13,15,27),(15,55,70),(45,191,127),(46,138,70),(22,67,19),(23,19,48),(30,59,11),(35,5,7),(48,22,232),(47,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,3,49),(32,132,46),(6,12,147),(28,0,48),(44,35,206),(26,1,106),(12,39,27),(4,53,32),(16,3,29),(14,28,45),(45,205,146),(46,66,3),(17,18,64),(20,2,48),(29,18,88),(36,0,16),(48,46,23),(47,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,51,57),(32,77,83),(6,160,162),(28,195,56),(44,160,109),(25,0,42),(9,9,10),(8,23,24),(13,100,32),(15,91,17),(45,72,20),(46,6,189),(21,21,23),(24,38,39),(30,58,21),(33,27,29),(48,89,62),(47,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,50,73),(32,0,5),(6,123,127),(28,87,151),(44,33,211),(27,28,23),(7,17,22),(5,18,19),(16,30,63),(14,65,7),(45,126,64),(46,213,156),(18,29,30),(19,41,43),(29,74,39),(37,27,28),(48,236,207),(47,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,47,20),(32,2,6),(6,41,46),(28,81,148),(44,15,192),(26,86,71),(10,13,17),(11,67,69),(13,55,93),(15,38,75),(45,217,166),(46,145,99),(22,50,51),(23,32,34),(30,18,103),(38,24,26),(48,29,8),(47,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,36,20),(32,48,98),(6,138,171),(28,79,160),(44,105,61),(27,2,1),(7,2,8),(5,39,2),(16,16,50),(14,19,53),(45,130,79),(46,215,164),(18,2,8),(19,9,17),(29,5,83),(34,2,7),(48,1,214),(47,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,23,34),(32,27,112),(6,191,55),(28,185,66),(44,72,27),(25,43,47),(9,27,42),(8,22,42),(13,67,13),(15,81,22),(45,89,39),(46,12,202),(21,16,32),(24,16,34),(30,38,9),(39,1,5),(48,95,72),(47,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,12,65),(32,87,39),(6,11,105),(28,177,71),(44,144,102),(25,14,23),(9,2,36),(8,2,19),(13,54,104),(15,25,77),(45,94,50),(46,13,209),(21,40,9),(24,29,8),(30,89,55),(33,9,1),(48,98,76),(47,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,76,57),(32,59,54),(6,104,31),(28,62,173),(44,67,32),(26,60,93),(10,54,31),(11,62,34),(13,95,51),(15,21,80),(45,7,206),(46,154,118),(22,32,9),(23,44,15),(30,98,68),(40,4,1),(48,36,21),(47,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,67,15),(32,32,63),(6,120,74),(28,167,89),(44,74,43),(26,20,69),(12,12,62),(4,16,64),(16,2,55),(14,47,11),(45,11,213),(46,85,48),(17,27,11),(20,5,59),(29,4,96),(31,13,19),(48,61,45),(47,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,64,41),(32,33,66),(6,37,1),(28,163,83),(44,52,21),(25,10,27),(9,24,11),(8,0,39),(13,22,82),(15,16,79),(45,108,70),(46,17,220),(21,33,24),(24,9,48),(30,65,43),(39,4,8),(48,103,83),(47,0,114),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [1028018, 1028333, 1037573, 1047233, 1065608, 1113068, 1113383, 1122308, 1122833] [
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,50,73),(32,95,5),(6,51,44),(28,156,92),(44,128,100),(25,34,5),(9,0,49),(8,18,15),(13,5,71),(15,68,29),(45,115,86),(46,19,226),(21,0,48),(24,23,21),(30,0,99),(33,21,4),(48,104,87),(47,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,46,34),(32,16,88),(6,136,129),(28,49,188),(44,207,182),(26,45,102),(10,73,69),(11,60,54),(13,61,29),(15,11,85),(45,15,225),(46,159,131),(22,24,21),(23,8,4),(30,73,50),(38,17,2),(48,40,27),(47,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,35,34),(32,68,17),(6,30,48),(28,46,198),(44,69,49),(27,38,13),(7,40,1),(5,33,42),(16,24,95),(14,88,61),(45,167,142),(46,223,200),(18,35,39),(19,45,1),(29,59,43),(34,1,8),(48,12,2),(47,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,19,15),(32,137,117),(6,164,21),(28,37,200),(44,126,103),(26,29,113),(10,24,45),(11,57,6),(13,33,6),(15,6,89),(45,26,10),(46,162,142),(22,16,35),(23,54,71),(30,49,35),(35,19,16),(48,44,33),(47,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,0,1),(32,166,49),(6,0,112),(28,139,116),(44,189,183),(26,61,22),(12,31,63),(4,44,19),(16,22,7),(14,79,62),(45,34,29),(46,93,81),(17,40,13),(20,36,7),(29,9,1),(36,19,31),(48,75,69),(47,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,10,15),(32,124,43),(6,194,62),(28,115,132),(44,68,84),(25,36,45),(9,45,12),(8,45,10),(13,70,83),(15,86,96),(45,168,180),(46,37,45),(21,2,25),(24,7,22),(30,82,88),(33,28,12),(48,126,131),(47,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,7,57),(32,37,136),(6,72,144),(28,2,24),(44,157,168),(26,50,77),(10,59,18),(11,16,39),(13,25,40),(15,34,47),(45,65,81),(46,176,187),(22,25,53),(23,59,6),(30,36,45),(38,25,11),(48,54,59),(47,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,79,15),(32,14,146),(6,87,190),(28,113,142),(44,159,172),(26,14,56),(12,17,48),(4,40,6),(16,31,44),(14,58,75),(45,77,92),(46,102,110),(17,20,50),(20,16,52),(29,66,77),(36,11,3),(48,85,93),(47,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,74,8),(32,99,56),(6,89,193),(28,207,28),(44,227,11),(26,115,11),(10,35,70),(11,47,17),(13,12,30),(15,82,100),(45,78,93),(46,181,195),(22,63,23),(23,0,43),(30,87,102),(40,15,11),(48,56,66),(47,0,5),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (checkRows_sound orbitTable_ok rowChunk_5)))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 :=
  A249609OrbitProof.all_rows
