import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- 列22の二進長除法で余りの周期を共有し、118行の商のパリティを確かめる (26周期)。 -/
-- Credit: @para1lel (shared-orbit certificate for the sibling step, PR #390873)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fca6ba2ca185e2bc2c5d1bf159ade2ff9100b0fb/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.lean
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
  | r :: rs, ws :: wss => checkRow orbs (3240 * r + 2801 - 90) ws && checkRows orbs rs wss
  | _, _ => false

private theorem checkRows_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 2801)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow_sound horbs h.1
      rwa [show 3240 * r + 2801 - 90 + 90 = 3240 * r + 2801 by omega] at h1
    · exact checkRows_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

set_option maxRecDepth 4096 in
private def orb0 : Orbit := (11, 7, [
  (1,3,1), (10,7,1)
])

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (3556553, 161066, [
  (360,1777681,1), (720,3394296,1), (1080,1454358,1), (1440,3070973,0), (1800,1131035,0), (2160,2747650,1),
  (2520,807712,0), (2711,3268900,0), (2880,2424327,0), (3240,484389,0), (3600,2101004,1), (3960,161066,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 224831216, [
  (4871,1027087093,1), (7560,2974693331,0), (12431,6526811323,0), (15120,5724555446,1), (19991,1943707798,0), (22680,8474417561,0),
  (27551,7443432028,0), (30240,1141451921,0), (35111,2860328503,1), (37800,3891314036,1), (42671,8360052733,1), (45360,6641176151,1),
  (50231,3776949208,0), (52920,9391038266,1), (57791,9276673438,0), (60480,2058072626,1), (65351,4693569913,0), (68040,4807934741,1),
  (72911,110466388,0), (75600,7557796856,1), (80471,5610190618,0), (83160,224831216,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 806083216, [
  (171191,189411291143,0), (341291,265001392268,0), (1021691,208075513643,1), (1191791,283665614768,0), (2551500,80129028841,1), (2892791,320994059768,0),
  (5103000,159451974466,0), (5444291,17700444143,1), (5613300,319031076841,0), (6124691,320060848643,1), (6294791,36364666643,0), (6463800,225709964341,0),
  (7145291,55028889143,0), (8505000,145453807591,1), (8846291,92357334143,1), (9355500,52132695091,1), (10206000,318097865716,0), (10547291,129685779143,1),
  (10716300,118390684966,1), (12248291,167014224143,0), (12417300,291034743091,0), (14799791,223006891643,1), (15309000,117457473841,1), (16330691,184745235518,1),
  (16500791,260335336643,1), (17010000,290101531966,1), (17520300,90394351216,1), (17860500,196780419466,1), (18201791,297663781643,1), (19052291,316328004143,1),
  (19732691,259402125518,0), (20071800,169717296841,0), (22113000,89461140091,1), (22454291,31698611018,1), (22963500,355426310716,0), (23814000,262105198216,0),
  (24835691,12101177393,0), (25005791,87691278518,1), (26365500,341428143841,1), (26706791,125019723518,0), (28066500,154785918841,0), (28237691,86758067393,0),
  (28407791,162348168518,0), (28576800,314365021216,0), (28917000,61464806341,0), (29258291,181012391018,1), (29767500,327429976966,1), (30108791,199676613518,0),
  (30959291,218340836018,1), (31978800,300366854341,0), (33169500,313431810091,0), (34020000,220110697591,1), (35380800,286368687466,1), (36062291,330326171018,0),
  (36231300,193047574966,1), (36742691,273400292393,0), (36912791,348990393518,0), (38272500,112791418216,0), (40314791,64361000393,0), (44567291,157682112893,1),
  (45076500,84795084466,1), (46777500,257439142591,0), (47628000,164118030091,0), (47799191,156748901768,0), (49500191,194077346768,1), (50179500,243440975716,1),
  (52390800,216377853091,1), (52731000,322763921341,0), (53072291,344324337893,1), (54603191,306062681768,0), (55453691,324726904268,1), (55792800,202379686216,1),
  (56133000,308765754466,1), (56474291,59694944768,0), (57834000,122123529466,0), (58005191,21433288643,1), (59025791,115687612268,0), (59706191,58761733643,0),
  (60726791,153016057268,0), (61746300,267704464966,0), (62937000,280769420716,0), (63787500,187448308216,0), (64638000,94127195716,1), (64979291,246337169768,0),
  (65148300,253706298091,1), (65488500,806083216,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 2361435091, [
  (171191,141195383018,0), (1021691,159859605518,1), (1701000,175005493216,0), (2211300,334584595591,0), (2722691,197188050518,1), (2892791,272778151643,1),
  (3402000,347649551341,0), (3743291,291442374143,0), (4252500,254328438841,1), (4593791,310106596643,0), (4762800,54621258091,0), (6124691,271844940518,1),
  (6804000,333651384466,1), (6975191,290509163018,1), (9355500,53688046966,1), (9865800,213267149341,1), (10716300,119946036841,0), (13098791,137462538518,1),
  (13608000,305655050716,1), (13949291,156126761018,1), (14629691,99200882393,0), (15650291,193455206018,1), (16159500,25691713216,1), (16500791,212119428518,1),
  (16669800,185270815591,0), (17860500,198335771341,1), (18031691,173857772393,0), (18882191,192521994893,1), (20071800,171272648716,1), (20583191,229850439893,0),
  (21772800,343916706841,1), (22113000,91016491966,0), (22454291,342768986018,1), (25005791,39475370393,0), (25856291,58139592893,0), (26025300,236597427466,1),
  (27557291,95468037893,1), (27726300,49955202466,1), (28066500,156341270716,0), (29938691,75870604268,1), (30618000,235664216341,1), (30789191,94534826768,1),
  (30959291,170124927893,1), (31809791,188789150393,0), (31978800,301922206216,0), (32660291,207453372893,0), (33169500,314987161966,0), (33679800,115279981216,1),
  (34530300,21958868716,0), (35892191,206520161768,0), (36571500,300988995091,1), (37422000,207667882591,1), (37932300,7960701841,0), (38613791,338102930393,0),
  (39123000,21025657591,0), (39464291,356767152893,1), (39633300,180604759966,1), (40483800,87283647466,1), (41845691,337169719268,1), (42696191,355833941768,1),
  (42866291,72137759768,1), (43716791,90801982268,0), (43885800,73285480591,1), (44397191,33876103643,1), (44567291,109466204768,0), (45927000,352315606966,0),
  (46437300,152608426216,1), (48819791,202787317268,1), (49329000,338317440091,1), (50350691,164525661143,1), (51540300,311254317466,0), (53581500,230998160716,0),
  (53752691,239182551143,0), (54432000,137677048216,0), (54603191,257846773643,0), (55623791,352101097268,1), (55792800,203935038091,0), (56304191,295175218643,1),
  (57493800,17292813091,0), (57834000,123678881341,1), (59706191,10545825518,1), (60556691,29210048018,0), (61236000,109680714466,1), (61577291,123464371643,1),
  (61746300,269259816841,0), (62257691,66538493018,1), (64297800,348582762466,0), (65488500,2361435091,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 3694057138, [
  (340200,262193538763,1), (341291,188960927324,1), (1191791,95639814824,0), (1701000,218332615888,1), (1702091,183361660574,1), (2041200,117545814388,0),
  (2551500,325651895263,1), (3403091,356005718699,1), (5103000,288323450263,0), (5953500,36356446513,0), (6294791,254285706074,0), (7995791,67643481074,1),
  (8505000,358314284638,0), (8506091,155365326824,1), (8846291,333608651699,0), (9355500,106347280888,0), (10546200,112879758763,1), (11057591,234688272449,1),
  (11907000,69018835888,1), (12247200,327518317513,0), (13098791,226289372324,0), (13949291,132968259824,1), (14458500,31690390888,1), (14799791,39647147324,1),
  (17351291,118970092949,1), (19052291,291614151074,1), (19562591,20049713699,1), (19901700,215532982513,1), (19902791,198293038574,1), (20753291,104971926074,0),
  (21262500,171672059638,0), (22453200,178204537513,1), (22964591,6051546824,0), (23303700,285523816888,0), (23814000,134343614638,1), (24155291,90973759199,1),
  (25005791,356938929824,1), (25515000,348982173388,1), (25855200,248195371888,0), (26365500,97015169638,1), (26366591,351339663074,0), (27217091,258018550574,0),
  (28917000,59686724638,0), (29258291,249619650449,1), (29767500,167006004013,0), (31468500,22358279638,1), (34870500,92349114013,1), (35210700,350848595638,1),
  (36062291,221623316699,1), (37763291,34981091699,0), (38613791,300946262324,0), (39123000,269659227763,1), (41165291,20982924824,0), (41674500,232330782763,0),
  (43375500,87683058388,1), (43376591,281348828699,1), (43716791,100305870449,0), (44226000,195002337763,1), (45076500,302321617138,1), (46777500,157673892763,0),
  (46778591,267350661824,1), (47118791,86307703574,0), (47968200,164206370638,0), (48819791,258951761699,0), (49329000,120345447763,1), (49669200,19558646263,1),
  (52731000,190336282138,0), (52732091,332675440574,1), (53071200,89549480638,1), (53581500,297655561513,0), (53922791,58311369824,0), (54773291,324276540449,0),
  (55282500,153007837138,0), (55623791,230955427949,1), (56134091,318677273699,1), (56474291,137634315449,0), (59025791,216957261074,1), (59875200,229531149388,0),
  (61577291,296280206699,1), (62086500,292989505888,1), (62087591,24715769324,1), (62937000,41022502138,0), (62938091,290680939949,0), (64127700,47554980013,1),
  (64979291,282282039824,1), (65488500,3694057138,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 11470816513, [
  (1702091,301568403074,0), (2551500,333428654638,1), (3403091,114926178074,0), (3742200,339961132513,0), (3743291,293169502949,1), (4252500,188780930263,0),
  (6294791,13206165449,1), (7655591,7606898699,1), (7994700,157984963138,0), (8846291,92529111074,0), (9356591,180250956824,1), (10207091,86929844324,0),
  (10546200,120656518138,1), (12248291,78530944199,1), (12757500,184114874638,0), (13098791,344496114824,1), (13609091,72931677449,1), (13948200,190647352513,0),
  (14799791,157853889824,0), (15310091,245575735574,1), (15649200,45999628138,0), (16160591,152254623074,1), (16499700,153318907513,0), (18711000,216777264013,0),
  (19561500,324096543388,1), (19562591,138256456199,0), (20412000,72129539638,0), (21602700,78662017513,0), (21603791,129857556074,1), (22113000,286768098388,0),
  (22114091,217579401824,1), (22453200,185981296888,1), (25005791,115859389199,1), (25515000,356758932763,0), (25855200,255972131263,1), (27217091,16939009949,1),
  (27556200,111324406888,1), (29258291,8540109824,1), (29767500,174782763388,0), (30108791,274505280449,0), (31469591,268906013699,0), (33170591,82263788699,0),
  (33509700,143986796263,0), (33510791,260507113574,1), (34020000,352092877138,0), (34360200,251306075638,1), (36912791,246508946699,1), (37422000,62797428388,1),
  (37423091,334230792449,1), (37762200,321296910013,1), (38272500,170116707763,0), (39463200,176649185638,0), (39974591,54267454949,0), (41165291,139189667324,1),
  (41674500,240107542138,0), (42866291,311833725449,1), (43375500,95459817763,1), (43376591,40269288074,1), (43715700,353959299388,0), (44567291,125191500449,1),
  (45417791,31870387949,0), (45927000,58131372763,0), (45928091,119592233699,1), (47628000,272769931513,1), (47969291,111193333574,0), (49329000,128122207138,1),
  (50520791,190516279199,1), (51031091,278238124949,0), (51370200,241973964388,0), (51881591,184917012449,1), (52220700,349293243763,1), (53581500,305432320888,0),
  (54773291,83196999824,1), (55622700,59997795013,1), (56133000,268103875888,0), (57323700,274636353763,1), (57324791,162519945449,1), (57835091,250241791199,0),
  (58174200,22669350013,0), (59025791,335164003574,0), (59535000,338094710263,1), (60385500,86127706513,1), (61237091,236243624324,1), (61576200,92660184388,0),
  (62938091,49601399324,1), (63278291,227844724199,0), (64127700,55331739388,1), (65488500,11470816513,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (359286283125, 14581520263, [
  (1191791,117414741074,0), (1702091,205136586824,0), (2551500,336539358388,0), (3402000,84572354638,1), (5104091,191138419949,1), (6293700,305743391263,0),
  (7145291,182739519824,1), (8846291,355383577949,1), (9355500,117234744013,1), (10546200,123767221888,0), (11907000,79906299013,0), (12247200,338405780638,1),
  (13609091,335786144324,1), (14458500,42577854013,1), (14799791,61422073574,1), (15309000,149897133388,0), (16499700,156429611263,1), (17860500,112568688388,1),
  (19052291,313389077324,0), (19902791,220067964824,1), (20753291,126746852324,1), (21262500,182559522763,0), (25005791,19427572949,0), (25856291,285392743574,0),
  (26365500,107902632763,1), (26706791,192071631074,0), (27216000,215221912138,0), (28406700,221754390013,0), (29768591,359116422449,0), (30107700,77106665638,1),
  (32319000,140565022138,1), (33169500,247884301513,1), (33509700,147097500013,1), (34360200,254416779388,1), (35721000,210555856513,1), (36061200,109769055013,1),
  (37423091,237798976199,0), (38613791,322721188574,1), (39463200,179759889388,1), (40825091,223800809324,0), (42866291,215401909199,0), (43716791,122080796699,1),
  (44226000,205889800888,1), (44567291,28759684199,1), (45076500,313209080263,1), (47628000,275880635263,0), (47629091,195804475574,0), (48819791,280726687949,1),
  (49330091,9162250574,0), (49670291,187405575449,0), (50179500,238552190263,1), (50520791,94084462949,0), (52732091,354450366824,1), (54773291,346051466699,0),
  (55623791,252730354199,1), (56133000,271214579638,1), (57323700,277747057513,0), (58685591,60488862449,0), (59536091,326454033074,0), (62427791,224734020449,0),
  (62937000,51909965263,0), (65488500,14581520263,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (359286283125, 45911287591, [
  (1191791,322549411643,0), (1701000,218555345716,0), (2892791,591573518,0), (3573191,302951978018,1), (4593791,37920018518,1), (6463800,270815168716,0),
  (6975191,18322584893,0), (7654500,283880124466,0), (8846291,131241131018,1), (10547291,168569576018,0), (11907000,176560845091,0), (12757500,83239732591,0),
  (13098791,224562243518,0), (13608000,349204903216,1), (17860500,241885623841,0), (18711000,148564511341,0), (19561500,55243398841,1), (20753291,33253962893,0),
  (22623300,294145446841,0), (25005791,126575075393,1), (30277800,172828000591,1), (30959291,257224632893,1), (31468500,185892956341,0), (32660291,294553077893,0),
  (33679800,158829833716,0), (34361291,331881522893,0), (35721000,78573676966,1), (36571500,344538847591,1), (36912791,28587907268,0), (37422000,251217735091,0),
  (38443691,349612534268,1), (39294191,8990473643,1), (40314791,103244797268,0), (40483800,130833499966,0), (41674500,143898455716,0), (42184800,303477558091,1),
  (42525000,50577343216,0), (42866291,159237464768,1), (43375500,316542513841,1), (44397191,120975808643,0), (44567291,196565909768,0), (45586800,289479391216,1),
  (46268291,233894354768,1), (47628000,209223234466,1), (48478500,115902121966,1), (48819791,289887022268,1), (51201191,270289588643,0), (51540300,354804169966,0),
  (52221791,5257629143,0), (52390800,261483057466,1), (54603191,344946478643,1), (55282500,87905788216,0), (56304191,22988640518,1), (57154691,41652863018,1),
  (59535000,339872791966,0), (60045300,140165611216,1), (60556691,116309753018,0), (60726791,191899854143,1), (62257691,153638198018,1), (63447300,126167444341,1),
  (64128791,266556744143,1), (65488500,45911287591,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (1058696914275, 11977377119, [
  (45360,121971861719,1), (57791,320059441237,1), (68040,176969104019,0), (113400,286963588619,1), (136080,341960830919,0), (158760,396958073219,0),
  (216551,31323919162,1), (226800,561949800119,0), (249480,616947042419,1), (272160,671944284719,0), (294840,726941527019,1), (317520,781938769319,1),
  (362880,891933253919,0), (375311,801285311362,1), (385560,946930496219,1), (408240,1001927738519,0), (430920,1056924980819,1), (453600,53225308844,0),
  (476280,108222551144,1), (521640,218217035744,0), (534071,512549789287,0), (544320,273214278044,1), (567000,328211520344,0), (589680,383208762644,1),
  (612360,438206004944,1), (635040,493203247244,0), (657720,548200489544,0), (692831,223814267212,1), (703080,658194974144,0), (725760,713192216444,0),
  (771120,823186701044,1), (839160,988178427944,1), (851591,993775659412,0), (861840,1043175670244,1), (884520,39475998269,1), (907200,94473240569,0),
  (929880,149470482869,0), (952560,204467725169,0), (975240,259464967469,0), (997920,314462209769,1), (1010351,705040137337,0), (1020600,369459452069,0),
  (1043280,424456694369,1), (1065960,479453936669,0), (1088640,534451178969,1), (1111320,589448421269,0), (1134000,644445663569,0), (1156680,699442905869,0),
  (1169111,416304615262,0), (1179360,754440148169,1), (1202040,809437390469,0), (1224720,864434632769,1), (1247400,919431875069,1), (1270080,974429117369,1),
  (1292760,1029426359669,0), (1315440,25726687694,1), (1327871,127569093187,1), (1338120,80723929994,1), (1360800,135721172294,0), (1383480,190718414594,1),
  (1406160,245715656894,0), (1474200,410707383794,0), (1486631,897530485387,1), (1496880,465704626094,1), (1519560,520701868394,0), (1542240,575699110694,0),
  (1564920,630696352994,1), (1587600,685693595294,1), (1632960,795688079894,0), (1645391,608794963312,1), (1655640,850685322194,1), (1678320,905682564494,1),
  (1723680,1015677049094,1), (1746360,11977377119,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (1077858849375, 18440030449, [
  (341291,1053302543402,0), (1361891,95827929152,0), (2551500,130425365449,1), (2892791,815333706527,1), (5103000,242410700449,0), (5444291,577364869652,0),
  (7654500,354396035449,0), (10206000,466381370449,1), (11567891,221811431027,0), (12757500,578366705449,1), (13098791,941317208402,0), (14119391,1061701443527,0),
  (15309000,690352040449,1), (15650291,703348371527,1), (16670891,823732606652,0), (17860500,802337375449,0), (18201791,465379534652,0), (19222391,585763769777,0),
  (20412000,914322710449,1), (20753291,227410697777,1), (22963500,1026308045449,1), (23304791,1067300710277,1), (25515000,60434531074,0), (25856291,829331873402,1),
  (26876891,949716108527,1), (28066500,172419866074,0), (29428391,711747271652,0), (30618000,284405201074,0), (30959291,353394199652,0), (33169500,396390536074,1),
  (33510791,115425362777,1), (34531391,235809597902,0), (35721000,508375871074,1), (36062291,955315375277,0), (37082891,1075699610402,1), (38272500,620361206074,1),
  (40824000,732346541074,0), (47288891,123824262902,0), (48478500,1068302546074,1), (48819791,843330040277,0), (53581500,214414366699,0), (53922791,367392366527,0),
  (54943391,487776601652,1), (56133000,326399701699,0), (56474291,129423529652,0), (58684500,438385036699,0), (59025791,969313542152,1), (61236000,550370371699,0),
  (61577291,731344705277,0), (65149391,613760103527,0), (66339000,774341041699,0), (67700891,375791266652,1), (68890500,886326376699,0), (70252391,137822429777,1),
  (71442000,998311711699,0), (71783291,857328207152,0), (72803891,977712442277,0), (73993500,32438197324,0), (74334791,619359370277,0), (76545000,144423532324,1),
  (76886291,381390533402,0), (81648000,368394202324,0), (83009891,25837094777,1), (84199500,480379537324,1), (84540791,745342872152,1), (86751000,592364872324,0),
  (87092291,507374035277,1), (88112891,627758270402,1), (89302500,704350207324,0), (90664391,389789433527,0), (91854000,816335542324,0), (92195291,31436361527,0),
  (94746791,871326374027,1), (97298291,633357537152,1), (98318891,753741772277,1), (99508500,74432697949,0), (100870391,515772935402,0), (102060000,186418032949,1),
  (102401291,157419863402,1), (104611500,298403367949,0), (105973391,39835261652,1), (107163000,410388702949,0), (107504291,759341039027,0), (108524891,879725274152,0),
  (109714500,522374037949,0), (110055791,521372202152,1), (112266000,634359372949,0), (112607291,283403365277,1), (114817500,746344707949,1), (116179391,165818763527,0),
  (117369000,858330042949,0), (118730891,1005708776027,1), (119920500,970315377949,1), (120261791,647355704027,0), (123833891,529771102277,0), (125023500,116427198574,1),
  (125364791,171418030277,1), (126385391,291802265402,0), (127575000,228412533574,0), (127916291,1011308042777,0), (130467791,773339205902,0), (134039891,655754604152,0),
  (135229500,564368538574,0), (136591391,417785767277,1), (137781000,676353873574,1), (138122291,59432695277,1), (139142891,179816930402,0), (140332500,788339208574,1),
  (141694391,1019706942902,1), (142884000,900324543574,0), (145435500,1012309878574,0), (147987000,46436364199,1), (148328291,185416197152,1), (151900391,67831595402,0),
  (153090000,270407034199,1), (154451891,907721607902,0), (155641500,382392369199,0), (155982791,549368535902,0), (158193000,494377704199,1), (158534291,311399699027,1),
  (159554891,431783934152,1), (161085791,73430862152,0), (163296000,718348374199,0), (163637291,913320874652,0), (165847500,830333709199,1), (166188791,675352037777,1),
  (168740291,437383200902,0), (169760891,557767436027,1), (170950500,1054304379199,1), (172312391,319798599152,0), (173502000,88430864824,0), (173843291,1039304376527,1),
  (174863891,81829762277,1), (176053500,200416199824,1), (178605000,312401534824,1), (178946291,563366702777,0), (179966891,683750937902,0), (181156500,424386869824,1),
  (181497791,325397865902,1), (183708000,536372204824,0), (184049291,87429029027,1), (186600791,927319041527,0), (187621391,1047703276652,1), (188811000,760342874824,0),
  (190172891,809734439777,0), (191362500,872328209824,1), (191703791,451381367777,1), (193914000,984313544824,1), (196465500,18440030449,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (3233576548125, 2160811171, [
  (4423691,2154177956858,1), (12078191,852348437483,1), (14288400,3098555323921,1), (17860500,2255865678046,0), (19732691,2784095466233,1), (21773891,65651459108,1),
  (22284191,194434594358,0), (24325391,709567135358,0), (24835691,838350270608,0), (27387191,1482265946858,1), (32148900,2118683642671,0), (35721000,1275993996796,0),
  (37593191,824352103733,0), (39634391,1339484644733,1), (47799191,166438260608,1), (50009400,1138811961421,0), (53581500,296122315546,0), (58005191,2742100965608,1),
  (65659691,1440271446233,1), (67700891,1955403987233,0), (67869900,158940280171,0), (71442000,2549827182421,0), (75865691,782357603108,0), (85730400,2412645147046,1),
  (89302500,1569955501171,1), (91174691,1412275112483,0), (93215891,1927407653483,1), (96277691,2700106464983,0), (103421891,1269493810358,1), (105973391,1913409486608,0),
  (111586691,96447426233,1), (119241191,2028194454983,1), (121282391,2543326995983,1), (121451400,452901784546,0), (125023500,2843788686796,0), (128936891,1241497476608,1),
  (131998691,2014196288108,0), (134550191,2658111964358,1), (139653191,712366768733,1), (142884000,1863917005546,1), (144756191,2000198121233,1), (147307691,2644113797483,0),
  (149859191,54452925608,1), (157172400,1726734970171,0), (159554891,2501332495358,1), (160744500,884045324296,0), (162616691,40454758733,1), (165168191,684370434983,0),
  (167719691,1328286111233,1), (175032900,746863288921,1), (178605000,3137750191171,0), (182518391,1829420485358,0), (183028691,1958203620608,1), (187621391,3117251837858,1),
  (192893400,3000568155796,0), (195275891,1815422318483,1), (196465500,2157878509921,0), (200889191,3232036806233,1), (210753900,2020696474546,1), (213136391,3089255504108,0),
  (214326000,1178006828671,0), (216198191,628377767483,0), (218749691,1272293443733,0), (221301191,1916209119983,0), (223342391,2431341660983,1), (226404191,3204040472483,1),
  (228445391,485596465358,1), (228614400,1040824793296,0), (230996891,1129512141608,0), (232186500,198135147421,1), (236099891,2417343494108,0), (236610191,2546126629358,1),
  (238651391,3061259170358,1), (241713191,600381433733,0), (246474900,60953112046,0), (250047000,2451840014296,0), (254470691,586383266858,0), (262125191,2518130295608,0),
  (264335400,2314657978921,1), (266717891,443601964733,0), (267907500,1471968333046,0), (269779691,1216300776233,0), (274882691,2504132128733,1), (276923891,3019264669733,0),
  (282026891,1073519474108,1), (282195900,1334786297671,0), (284578391,1717435150358,1), (285768000,492096651796,1), (287640191,2490133961858,0), (289681391,3005266502858,0),
  (294784391,1059521307233,1), (300056400,354914616421,1), (300397691,2476135794983,0), (302438891,2991268335983,1), (305500691,530390599358,1), (310603691,1818221951858,1),
  (315706691,3106053304358,1), (317747891,387609297233,1), (317916900,2608619483296,0), (320299391,1031524973483,0), (328464191,3092055137483,0), (330505391,373611130358,0),
  (333567191,1146309941858,0), (335608391,1661442482858,0), (335777400,1628747802046,1), (339349500,786058156171,1), (343262891,359612963483,0), (345814391,1003528639733,1),
  (348876191,1776227451233,0), (353637900,648876120796,1), (353979191,3064058803733,0), (359082191,1118313608108,0), (361633691,1762229284358,1), (371498400,2902580987671,0),
  (375070500,2059891341796,0), (382045691,446401598108,0), (389358900,1922709306421,1), (392931000,1080019660546,1), (394803191,432403431233,0), (396844391,947535972233,1),
  (397354691,1076319107483,1), (399906191,1720234783733,0), (407219400,942837625171,0), (410791500,100147979296,0), (412663691,1706236616858,0), (417766691,2994067969358,0),
  (425079900,3196542492046,1), (427462391,2207370990983,1), (428652000,2353852846171,1), (430524191,2980069802483,0), (433075691,390408930608,1), (435627191,1034324606858,0),
  (442771391,2837288500358,0), (442940400,2216670810796,1), (445322891,247627628483,1), (446512500,1373981164921,0), (448384691,1020326439983,1), (452977391,2179374657233,1),
  (460800900,1236799129546,1), (463183391,1521460814108,0), (464373000,394109483671,0), (466245191,2294159625608,1), (468286391,2809292166608,1), (471348191,348414429983,1),
  (476451191,1636245782483,0), (478661400,256927448296,0), (482233500,2647814350546,1), (496352891,191634960983,1), (496521900,2510632315171,1), (498904391,835550637233,0),
  (500094000,1667942669296,1), (501966191,1608249448733,1), (509110391,177636794108,0), (514382400,1530760633921,0), (514723691,1594251281858,1), (517954500,688070988046,1),
  (519826691,2882082634358,0), (524929691,936337438733,0), (530032691,2224168791233,0), (532242900,550888952671,1), (534625391,149640460358,1), (537687191,922339271858,0),
  (540238691,1566254948108,1), (542790191,2210170624358,1), (547893191,264425428733,0), (550103400,2804593819546,1), (553675500,1961904173671,0), (557588891,2711304998483,0),
  (562691891,765559802858,1), (563202191,894342938108,0), (567963900,1824722138296,1), (570346391,2697306831608,1), (571536000,982032492421,1), (583614191,2812091799983,1),
  (585655391,93647792858,0), (589396500,2160811171,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (3233576548125, 72741463279, [
  (4933991,1886513467742,1), (5103000,1010618643904,1), (6123600,551478770404,1), (7654500,3096345508279,1), (15650291,651875149367,1), (22794491,1984500635867,0),
  (22963500,2676400502029,0), (28066500,380701134529,1), (31638600,2007288125404,0), (33510791,749862317492,1), (35721000,170728631404,1), (36741600,2945165306029,0),
  (40654991,2082487803992,0), (40824000,1108605812029,1), (41844600,649465938529,0), (43375500,3194332676404,1), (51371291,847849485617,1), (58515491,2180474972117,0),
  (58684500,2774387670154,1), (59705100,2315247796654,1), (69231791,945836653742,1), (76375991,2278462140242,0), (76545000,1206592980154,1), (87092291,1043823821867,1),
  (94236491,2376449308367,0), (95426100,2413234964779,1), (96957000,1724525154529,0), (97977600,1265385281029,0), (99508500,576675470779,0), (103080600,2203262461654,0),
  (104952791,1141810989992,1), (107163000,366702967654,1), (112096991,2474436476492,0), (115838100,2931167139154,0), (117369000,2242457328904,1), (135229500,674662638904,0),
  (140673791,1337785326242,1), (141353100,1153399946029,1), (142884000,464690135779,1), (147817991,2670410812742,0), (150538500,254717632654,1), (151559100,3029154307279,1),
  (153090000,2340444497029,1), (158534291,1435772494367,0), (160744500,2130471993904,0), (169419600,1461359617279,1), (170950500,772649807029,1), (176394791,1533759662492,1),
  (181156500,2648404168279,0), (184728600,1041414611029,0), (186259500,352704800779,0), (188811000,2438431665154,1), (194255291,1631746830617,1), (197486100,1769319288529,1),
  (201399491,2964372317117,1), (201568500,3166336342654,1), (204120000,2018486658904,0), (205140600,1559346785404,0), (212115791,1729733998742,1), (219259991,3062359485242,0),
  (220449600,1139401779154,0), (229635000,240719465779,0), (229976291,1827721166867,0), (233207100,1867306456654,1), (234738000,1178596646404,1), (237120491,3160346653367,0),
  (239841000,2116473827029,0), (247836791,1925708334992,0), (254980991,24757273367,1), (255150000,1696528820779,1), (258722100,89539263529,0), (263825100,1027416444154,0),
  (265697291,2023695503117,1), (272841491,122744441492,1), (273010500,128734130779,0), (274031100,2903170805404,0), (275562000,2214460995154,0), (278113500,1066611311404,1),
  (283216500,2004488492029,1), (283557791,2121682671242,1), (288319500,2942365672654,1), (290701991,220731609617,1), (291891600,1335376115404,0), (293422500,646666305154,1),
  (301418291,2219669839367,1), (303628500,2522420666404,1), (304649100,2063280792904,1), (308562491,318718777742,1), (308731500,226721298904,1), (312303600,1853308289779,1),
  (313834500,1164598479529,0), (319278791,2317657007492,0), (321489000,954625976404,0), (329143500,744653473279,1), (331695000,2830380337654,0), (336798000,534680970154,1),
  (337139291,2415644175617,0), (340370100,2161267961029,1), (344283491,514693113992,0), (347004000,2410435331404,1), (353127600,2889172638529,1), (354999791,2513631343742,0),
  (355679100,1741322954779,0), (357210000,1052613144529,1), (358230600,593473271029,0), (362143991,612680282117,1), (362313000,1990490325154,1), (364864500,842640641404,0),
  (365885100,383500767904,1), (367416000,2928367505779,0), (380004491,710667450242,0), (381194100,3197132309779,1), (383745600,2049282626029,1), (385276500,1360572815779,1),
  (390379500,2298449996404,0), (390720791,2709605679992,1), (393951600,691460439154,0), (397864991,808654618367,1), (398034000,2088477493279,0), (406709100,1419365116654,0),
  (408581291,2807592848117,1), (409260600,271515432904,1), (410791500,2816382170779,0), (411812100,2357242297279,1), (415725491,906641786492,1), (419466600,2147269794154,1),
  (426441791,2905580016242,1), (433585991,1004628954617,1), (433755000,2186464661404,0), (436306500,1038614977654,0), (438858000,3124341842029,1), (444302291,3003567184367,0),
  (449064000,1766519655154,1), (451446491,1102616122742,1), (454167000,2704396835779,1), (456718500,1556547152029,1), (462162791,3101554352492,1), (462842100,2035284459154,1),
  (465393600,887434775404,1), (469306991,1200603290867,0), (469476000,2284451829529,0), (470496600,1825311956029,1), (472027500,1136602145779,1), (474579000,3222329010154,1),
  (482233500,3012356507029,0), (487167491,1298590458992,0), (487336500,716657139529,0), (488357100,257517266029,1), (492439500,1654534320154,1), (497883791,63952140617,0),
  (502645500,296712133279,1), (505027991,1396577627117,1), (506217600,1923299124154,0), (510300000,86739630154,1), (515744291,161939308742,0), (518975100,2651203801654,1),
  (522888491,1494564795242,1), (523057500,814644307654,0), (524078100,355504434154,0), (525609000,2900371172029,0), (531732600,145531931029,0), (533604791,259926476867,0),
  (535815000,1542548985154,1), (540918000,2480426165779,0), (541938600,2021286292279,1), (546021000,184726798279,0), (551465291,357913644992,1), (558609491,1690539131492,1),
  (559799100,453491602279,0), (567453600,243519099154,1), (569325791,455900813117,0), (571536000,1640536153279,0), (572556600,1181396279779,0), (576469991,1788526299617,1),
  (587186291,553887981242,0), (589396500,72741463279,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (14012165041875, 26699010278, [
  (3402000,13735570436528,1), (5103000,6577841107778,1), (5444291,1929283907794,0), (5953500,2998976443403,1), (6294791,776768168419,0), (7315391,13405914323044,1),
  (7995791,12483901731544,0), (8505000,6274547492153,1), (9696791,10178870252794,1), (9866891,9948367104919,1), (10206000,13128983205278,1), (11397791,7873838774044,1),
  (12757500,2392389212153,1), (13949291,4416291555919,1), (15309000,5667960260903,1), (17010000,12522395974028,0), (19902791,10360846422169,1), (20072891,10130343274294,0),
  (20753291,9208330682794,1), (21603791,8055814943419,0), (23474891,5520280316794,1), (23814000,11915808742778,1), (25175891,3215248838044,1), (25515000,4758079414028,1),
  (26365500,1179214749653,0), (26706791,1140720507169,0), (27216000,11612515127153,0), (27557291,14000369809669,0), (27727391,13769866661794,1), (28917000,4454785798403,0),
  (29258291,11695338330919,0), (31468500,7730356847153,1), (31979891,8007287964919,1), (32319000,4151492182778,0), (32660291,7085275373419,0), (33169500,572627518403,0),
  (33510791,5932759634044,1), (34870500,7427063231528,1), (37763291,170180937169,1), (38613791,13029830239669,1), (39123000,3544904951528,1), (39634391,11646811352419,0),
  (41165291,9572283021544,1), (43886891,5884232655544,1), (45587891,3579201176794,1), (45927000,2938317720278,0), (46268291,2657188585294,1), (46777500,13371618097778,1),
  (47288891,1274169698044,1), (48478500,6213888769028,0), (48989891,12981303261169,1), (49329000,2635024104653,1), (49670291,12059290669669,0), (50179500,13068324482153,1),
  (50520791,10906774930294,1), (52731000,2331730489028,1), (53581500,12765030866528,0), (55623791,3991680494044,1), (57324791,1686649015294,0), (58684500,5304007922153,1),
  (59195891,13163279430544,1), (60385500,12158443635278,0), (61236000,8579578970903,1), (61577291,9936235360294,0), (63278291,7631203881544,1), (64128791,6478688142169,1),
  (64638000,8276285355278,1), (64979291,5326172402794,0), (68040000,7972991739653,1), (68381291,716109445294,1), (69231791,13575758747794,0), (70252391,12192739860544,1),
  (70591500,11248562788403,1), (72292500,4090833459653,1), (73654391,7582676903044,1), (73993500,10945269172778,0), (74334791,6660664311544,1), (74844000,7366404508403,1),
  (76545000,208675179653,0), (77395500,10641975557153,1), (77736791,2050601354044,0), (78757391,667582466794,1), (79607891,13527231769294,0), (80288291,12605219177794,1),
  (80797500,10338681941528,1), (81138791,11452703438419,0), (84710891,6612137333044,1), (86751000,13310959374653,1), (87092291,3385093262794,0), (91344791,11634679607794,0),
  (91514891,11404176459919,1), (92195291,10482163868419,0), (92704500,2271071765903,1), (94746791,7024616650294,0), (95256000,5546642814653,0), (95597291,5872100910919,0),
  (96617891,4489082023669,1), (96957000,12401078527778,0), (97468391,3336566284294,0), (97807500,8822213863403,0), (98148791,2414553692794,0), (98999291,1262037953419,0),
  (99169391,1031534805544,1), (99849791,109522214044,0), (100359000,12097784912153,1), (100700291,12969171516544,0), (103421891,9281121150544,0), (103761000,11794491296528,1),
  (104611500,8215626632153,1), (108013500,7912333016528,0), (109205291,1444014122794,1), (109714500,754603687778,1), (110565000,11187904065278,0), (111076391,12920644538044,0),
  (112607291,10846116207169,1), (113116500,451310072153,1), (113967000,10884610449653,0), (114478391,8310581580544,0), (114817500,7305745785278,0), (115158791,7388568989044,1),
  (116518500,148016456528,1), (117029891,4853034362419,0), (117369000,10581316834028,0), (118219500,7002452169653,0), (118730891,2548002883669,0), (119920500,13856887882778,0),
  (120771000,10278023218403,0), (121112291,13333123855294,0), (121282391,13102620707419,0), (121621500,6699158554028,1), (121962791,12180608115919,0), (123833891,9645073489294,1),
  (124173000,9974729602778,1), (125874000,2817000274028,1), (127065791,5265513679669,1), (127235891,5035010531794,1), (127575000,9671435987153,0), (128425500,6092571322778,1),
  (128936891,2729979053044,0), (130126500,12947007035903,1), (130637891,424947574294,0), (130977000,9368142371528,0), (131827500,5789277707153,1), (132678000,2210413042778,0),
  (133019291,11210068545919,1), (133189391,10979565398044,1), (133528500,12643713420278,0), (134890391,8674533919294,1), (136421291,6600005588419,0), (137781000,8761555140278,0),
  (138292391,4064470961794,1), (138631500,5182690475903,0), (139482000,1603825811528,1), (139823291,1989942630919,1), (140332500,12037126189028,1), (143734500,11733832573403,0),
  (144926291,9087013236544,0), (145096391,8856510088669,0), (145435500,4576103244653,0), (145776791,7934497497169,1), (146286000,997238580278,0), (147987000,7851674293403,1),
  (148328291,4476950279044,0), (148837500,4272809629028,0), (150538500,11127245342153,0), (150879791,1019403060919,0), (152580791,12726536624044,0), (153431291,11574020884669,1),
  (153940500,10823951726528,1), (155641500,3666222397778,1), (156492000,87357733403,0), (156833291,6963957927169,0), (157342500,10520658110903,1), (158534291,4658926448419,1),
  (159554891,3275907561169,0), (159894000,13796229159653,1), (162956891,12678009645544,1), (163296000,13492935544028,0), (163637291,11755997054044,1), (164487791,10603481314669,0),
  (165847500,2756341550903,0), (166188791,8298449835919,0), (166358891,8067946688044,1), (166698000,13189641928403,1), (167548500,9610777264028,0), (168059891,5762915209294,1),
  (169590791,3688386878419,1), (170441291,2535871139044,1), (170611391,2305367991169,1), (170950500,9307483648403,0), (171801000,5728618984028,0), (172312391,336512419,0),
  (173502000,12583054697153,0), (174352500,9004190032778,0), (174693791,10785457484044,0), (175203000,5425325368403,1), (176053500,1846460704028,1), (176394791,8480426005294,0),
  (177415391,7097407118044,0), (177754500,8700896417153,0), (178605000,5122031752778,1), (180647291,2717847308419,0), (180817391,2487344160544,1), (181156500,8397602801528,1),
  (181497791,1565331569044,1), (184899791,10967433653419,0), (185409000,4515444521528,0), (185920391,9584414766169,1), (187110000,11369880234653,0), (187960500,7791015570278,1),
  (188471891,6126867548044,0), (189152291,5204854956544,0), (189661500,633286241528,0), (190002791,4052339217169,1), (191362500,7487721954653,1), (192724391,364288851169,1),
  (194255291,12301925562169,1), (195615000,3605563674653,1), (196465500,26699010278,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (14012165041875, 350427950269, [
  (511391,8417524383512,0), (1701000,12057561513394,0), (2212391,9812675015387,1), (3572100,9522026886769,0), (4252500,8600014295269,1), (4422600,8369511147394,0),
  (4763891,4899318442262,0), (6974100,4911963929269,1), (8165891,7689619706012,1), (8505000,2837435598394,1), (9016391,1381112501012,1), (9525600,1454416711144,1),
  (9866891,9084770337887,1), (10717391,2776263132887,1), (11226600,13161550274269,0), (12077100,12009034534894,0), (12418391,4171413764762,0), (14969891,13270222233512,1),
  (15479100,7398971577394,1), (15820391,6961715028512,0), (16159500,6476958985894,1), (17180100,5093940098644,0), (17521391,8356865660387,0), (20412000,714380289019,1),
  (20923391,11147166924137,1), (21773891,4838659719137,0), (22113000,12421513852144,1), (22283100,12191010704269,0), (23133600,11038494964894,0), (23814000,10116482373394,0),
  (24325391,13937468187887,1), (24834600,8733463486144,0), (25175891,7628960982887,0), (25515000,7811450894644,1), (26876891,9024111614762,0), (27727391,2715604409762,1),
  (28236600,4123400528644,0), (29087100,2970884789269,0), (31129391,5505905673512,1), (33339600,11220471134269,0), (33680891,592549100387,0), (35040600,8915439655519,1),
  (35721000,7993427064019,0), (38783891,4778000996012,1), (39293100,3152860958644,0), (39634391,12481658832887,1), (40143600,2000345219269,1), (40484891,6173151627887,0),
  (42185891,7568302259762,0), (43545600,11402447303644,1), (43886891,8963452891637,0), (44737391,2654945686637,1), (46438391,4050096318512,0), (46777500,7022887494019,1),
  (47798100,5639868606769,1), (48648600,4487352867394,1), (48989891,13148904787262,0), (50179500,2412824536519,1), (50690891,531890377262,0), (52901100,12736939212394,1),
  (54092891,3322191641012,0), (54943391,11025849477887,0), (55282500,9509895142144,0), (56133000,8357379402769,0), (57494891,6112492904762,0), (60046391,1199136331637,1),
  (60555600,2364297558019,1), (60896891,8902794168512,1), (61236000,1442284966519,0), (61406100,1211781818644,1), (61747391,2594286963512,1), (63107100,12918915381769,1),
  (64808100,10613883903019,1), (65999891,13088246064137,0), (66509100,8308852424269,1), (68040000,6234324093394,1), (68551391,8174889491012,1), (69060600,4851305206144,0),
  (69401891,1866382286012,0), (71102891,3261532917887,0), (73143000,13331394699019,0), (73654391,12360341386637,1), (73993500,12178878959644,1), (74504891,6051834181637,1),
  (75014100,10795860072394,1), (75355391,13755492018512,1), (75694500,9873847480894,0), (75864600,9643344333019,0), (76205891,7446984813512,1), (76715100,8490828593644,0),
  (79607891,10237286077262,1), (79947000,4111268784019,0), (80458391,3928778872262,1), (81818100,1575734157394,0), (82159391,5323929504137,1), (82668600,423218418019,1),
  (83860391,6719080136012,1), (84369600,12130351981144,1), (87262391,9509381399762,0), (87601500,7750792171519,0), (87771600,7520289023644,0), (88622100,6367773284269,1),
  (90664391,12299682663512,0), (91003500,3140729214019,0), (92874600,605194587394,1), (93215891,7386326090387,0), (93555000,13695347037769,1), (93725100,13464843889894,1),
  (94066391,1077818885387,0), (95256000,11390315559019,1), (96276600,10007296671769,1), (97807500,7932768340894,0), (99169391,5263270781012,0), (100019891,12966928617887,0),
  (100359000,4475221122769,0), (101379600,3092202235519,0), (102571391,8053572044762,0), (103761000,13877323207144,0), (104781600,12494304319894,0), (105122891,3140215471637,0),
  (105462000,11572291728394,0), (105632100,11341788580519,1), (107163000,9267260249644,0), (108524891,5930516735387,0), (109714500,5809713031519,0), (110735100,4426694144269,1),
  (111076391,1017160162262,0), (111415500,3504681552769,0), (112436100,2121662665519,1), (114478391,3807461426012,0), (114817500,12906783637144,1), (116179391,5202612057887,0),
  (116688600,10371249010519,1), (117029891,12906269894762,1), (117880391,6597762689762,1), (118389600,8066217531769,0), (119240100,6913701792394,1), (119581391,7992913321637,0),
  (120090600,5761186053019,1), (121621500,3686657722144,0), (122132891,3079556748512,1), (122983391,10783214585387,0), (123492600,1151123095519,0), (124343100,14010772398019,1),
  (125534891,5869858012262,1), (129446100,7095677961769,0), (129787391,2351652071012,1), (132338891,11450460539762,0), (132848100,2485615004269,0), (133189391,5141953334762,1),
  (134039891,12845611171637,0), (135399600,13040232828019,1), (136080000,12118220236519,1), (136250100,11887717088644,0), (137441891,1623747393512,0), (138292391,9327405230387,1),
  (139482000,7508157279019,1), (142203600,3820106913019,1), (142884000,2898094321519,0), (143395391,13512857126012,0), (144245891,7204349921012,1), (144585000,593062842769,1),
  (145946891,8599500552887,0), (146456100,12069693258019,0), (146797391,2290993347887,1), (147136500,11147680666519,1), (147306600,10917177518644,1), (147647891,9994651184762,1),
  (148837500,8842649187769,0), (149348891,11389801816637,0), (149858100,7459630300519,0), (150199391,5081294611637,1), (150708600,6307114561144,0), (151049891,12784952448512,1),
  (151900391,6476445243512,1), (152750891,167938038512,0), (153260100,2849567343019,1), (153940500,1927554751519,0), (154110600,1697051603644,1), (154961100,544535864269,1),
  (155811600,13404185166769,1), (156152891,2958239302262,1), (157342500,11329656835894,0), (160405391,13452198402887,0), (162445500,4414562399644,0), (164316600,1879027773019,0),
  (164657891,9933992461637,0), (164997000,957015181519,0), (167209391,5020635888512,0), (167718600,11281129857394,1), (168059891,12724293725387,0), (168910391,6415786520387,0),
  (169249500,9206601526519,0), (169760891,107279315387,1), (170270100,7823582639269,1), (171461891,1502429947262,0), (173162891,2897580579137,0), (174013391,10601238416012,1),
  (175714391,11996389047887,0), (176223600,13768137505519,1), (176564891,5687881842887,1), (177074100,12615621766144,0), (178265891,7083032474762,0), (180306000,8236061956519,1),
  (180817391,2169675901637,1), (181667891,9873333738512,0), (182177100,5700527329894,1), (182857500,4778514738394,0), (186770891,46620592262,1), (188130600,11645082196144,1),
  (188471891,1441771224137,0), (191023391,10540579692887,0), (191532600,7035019238644,0), (191873891,4232072487887,0), (193063500,4960490907769,1), (193574891,5627223119762,1),
  (194425391,13330880956637,1), (194934600,2424956281144,0), (196465500,350427950269,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 115403025424, [
  (2382491,7303680515702,1), (10716300,19987200721174,1), (13098791,21825378831827,0), (15309000,10488044679799,1), (19222391,19314107694452,1), (22963500,3063416969299,0),
  (23815091,11125180072577,1), (26876891,22480493041577,1), (34531391,424981313327,1), (36741600,25009742995924,0), (44396100,17585115285424,1), (45247691,14946679629452,0),
  (47457900,19659643616299,1), (55112400,12235015905799,0), (55963991,4246480870202,0), (59025791,15601793839202,1), (60556691,21279450323702,1), (64297800,18458600898424,0),
  (75014100,13108501518799,1), (85730400,7758402139174,1), (86581991,16912022258702,0), (87261300,21406614842299,0), (91174691,8723094636827,1), (92705591,14400751121327,0),
  (94236491,20078407605827,0), (96446700,2408302759549,1), (99508500,4482831090424,0), (101039400,18131043793549,0), (101890991,23244792952952,1), (107163000,22280100455299,0),
  (108014591,20733521815577,0), (109545491,1189281224702,0), (111755700,12780944413924,0), (118730891,10033323056327,1), (119410200,5356316703424,0), (123323591,1844395434452,0),
  (124854491,7522051918952,0), (126385391,13199708403452,0), (134039891,16366093750577,0), (150028200,879702936799,1), (150879791,3154623853952,1), (155472491,20187593307452,1),
  (163126991,23353978654577,1), (165337200,11252344591174,0), (173843291,12653779895327,0), (179966891,10142508757952,0), (183028691,21497821726952,0), (183708000,23699514576424,1),
  (185238900,12125830204174,0), (198337691,2608695345827,1), (200547900,22498471858549,1), (205140600,12999315817174,1), (205992191,5775080692952,0), (215177591,14619122524577,0),
  (219770291,6430194902702,0), (225042300,13872801430174,1), (227424791,9596580249827,1), (229635000,4373645388799,1), (236610191,18440622081452,0), (247326491,7740423322202,0),
  (248005800,16820815374049,0), (249536700,5247131001799,0), (253450091,5229152184827,1), (257191200,23044400366674,0), (260253000,25118928697549,0), (261783900,13545244325299,1),
  (264845700,15619772656174,1), (268759091,11561922879077,1), (276413591,14728308226202,1), (278623800,12344201607424,1), (279475391,861724119827,0), (280154700,770517235174,1),
  (281006291,6539380604327,0), (281685600,14418729938299,1), (289340100,6994102227799,0), (292401900,9068630558674,1), (293932800,22716843261799,0), (296994600,24791371592674,0),
  (302438891,10360880161202,0), (312303600,9942116171674,1), (313155191,24882578477327,1), (316216991,11015994370952,0), (319278791,22371307339952,0), (321489000,16165701164299,0),
  (326081700,6666545122924,0), (329143500,8741073453799,1), (332205300,10815601784674,0), (333736200,24463814487799,0), (334587791,3482180958827,0), (342921600,5465502405049,1),
  (345983400,7540030735924,1), (348365891,4137295168577,0), (351427691,15492608137577,0), (353637900,115403025424,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (25221897075375, 377448709324, [
  (2382491,14313402560027,0), (4592700,16100189743324,1), (6123600,4526505371074,1), (7654500,18174718074199,0), (10716300,20249246405074,0), (11567891,23157444391652,0),
  (12247200,8675562032824,1), (14629691,9290860285277,1), (17691491,20646173254277,0), (18370800,12824618694574,1), (26025300,5399990984074,1), (33000491,1757046873152,1),
  (34531391,7434703357652,1), (38272500,13698104307574,0), (39803400,2124419935324,0), (42185891,10601088704777,0), (43716791,16278745189277,0), (44396100,17847160969324,1),
  (45927000,6273476597074,1), (46778591,2412161082902,0), (47457900,19921689300199,1), (52902191,25122787020902,0), (58174200,14571589920574,1), (59025791,22611515883527,1),
  (59705100,2997905548324,0), (63618491,14422588261652,0), (65149391,20100244746152,0), (68890500,9221490540949,0), (69742091,11911317124277,1), (70421400,22869703244074,1),
  (74334791,3722389502402,1), (79606800,3871391161324,1), (81137700,17519603864449,0), (82668600,5945919492199,0), (85051091,18244087818527,1), (90323100,23743188857074,0),
  (91174691,15732816681152,0), (95767391,7543889059277,0), (97298291,13221545543777,1), (101039400,18393089477449,0), (102570300,6819405105199,1), (104101200,20467617808324,1),
  (108693900,10968461766949,0), (109545491,8199003269027,1), (114817500,15117518428699,0), (117879300,17192046759574,0), (120261791,22720701585152,0), (122472000,7692890718199,0),
  (124002900,21341103421324,1), (129447191,6342846341402,1), (130978091,12020502825902,0), (134039891,23375815794902,0), (136250100,4417319669449,1), (138632591,15186888173027,0),
  (139311900,6491848000324,0), (141694391,1320304066652,1), (143904600,22214589034324,0), (145435500,10640904662074,1), (150028200,1141748620699,1), (150879791,10164345898277,1),
  (152410691,15842002382777,1), (155472491,1975418276402,1), (156151800,5290805282449,1), (160744500,21013546316449,1), (165337200,11514390275074,1), (166188791,16497116592527,0),
  (166868100,25162602978199,0), (171460800,15663446936824,1), (181497791,22829887286777,1), (182177100,10313347557199,1), (184559591,8963303180402,0), (187621391,20318616149402,0),
  (192893400,4963248177574,0), (193744991,17807345012027,0), (195275891,23485001496527,0), (197486100,20685989211574,1), (199017000,9112304839324,1), (202930391,1429489768277,1),
  (206671500,1687677128824,0), (207523091,18462459221777,1), (208202400,15335889831949,1), (209733300,3762205459699,1), (211264200,17410418162824,1), (213646691,15951188084402,1),
  (216708491,2084603978027,0), (219770291,13439916947027,1), (224362991,5250989325152,0), (225042300,14134847114074,0), (225893891,10928645809652,0), (227424791,16606302294152,0),
  (231165900,18283903775824,1), (235079291,19772687641277,1), (235758600,8784747734449,1), (236610191,228447050402,0), (239671991,11583760019402,0), (240351300,24507488768449,0),
  (241882200,12933804396199,1), (245795591,9072488882027,1), (246474900,3434648354824,0), (247326491,14750145366527,1), (248857391,20427801851027,1), (251067600,19157389388824,1),
  (262635491,21082916060777,1), (270289991,24249301407902,0), (270969300,20030875001824,1), (272500200,8457190629574,1), (274031100,22105403332699,1), (274882691,16060373786027,0),
  (275562000,10531718960449,1), (277944491,2193789679652,0), (278623800,12606247291324,0), (288660791,16715487995777,1), (290191691,22393144480277,1), (291722591,2848903889402,0),
  (294784391,14204216858402,0), (296994600,25053417276574,0), (300056400,1906048532074,0), (300907991,11692945721027,1), (301587300,15554261235199,1), (304649100,17628789566074,0),
  (307031591,9181674583652,1), (307710900,19703317896949,0), (310093391,20536987552652,0), (310772700,21777846227824,1), (311624291,992746961777,0), (316216991,18025716415277,0),
  (320809691,9836788793402,1), (323871491,21192101762402,1), (326933291,7325517656027,1), (329143500,9003119137699,0), (333056891,4814246518652,1), (333736200,24725860171699,1),
  (335267100,13152175799449,0), (336118691,16169559487652,0), (336798000,1578491427199,0), (338328900,15226704130324,0), (339180491,2302975381277,1), (342242291,13658288350277,1),
  (342921600,5727548088949,1), (343773191,19335944834777,1), (345304091,25013601319277,0), (353637900,377448709324,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (42036495125625, 260816088548, [
  (7654500,18822385364798,1), (9185400,14127400194923,1), (20753291,27432331741504,1), (22963500,13909028791673,1), (24494400,9214043621798,1), (28407791,40534615936504,1),
  (30618000,32470598067923,1), (36062291,11600405005879,0), (43716791,24702689200879,0), (47457900,22862256324923,0), (51371291,37804973395879,1), (53581500,4082315645423,1),
  (61236000,22643884921673,1), (62766900,17948899751798,0), (66680291,21973046660254,1), (68890500,41205454197923,0), (74334791,35075330855254,1), (81989291,6141119924629,0),
  (89643791,19243404119629,1), (93384900,8122186605548,0), (97298291,32345688314629,1), (99508500,31378741051673,0), (101039400,26683755881798,1), (104952791,3411477384004,1),
  (107163000,7903815202298,1), (114817500,26465384478548,0), (120261791,29616045774004,1), (127916291,681834843379,1), (130126500,21552027905423,1), (131657400,16857042735548,0),
  (135570791,13784119038379,1), (137781000,40113597181673,1), (143225291,26886403233379,0), (150879791,39988687428379,0), (153090000,35200240608548,0), (154620900,30505255438673,1),
  (158534291,11054476497754,0), (166188791,24156760692754,1), (169929900,25591898865548,0), (173843291,37259044887754,0), (181497791,8324833957129,0), (183708000,25373527462298,1),
  (185238900,20678542292423,1), (189152291,21427118152129,1), (196806791,34529402347129,0), (200547900,15765185719298,1), (206671500,39021740165423,0), (208202400,34326754995548,1),
  (212115791,18697475611504,0), (214326000,15546814316048,0), (219770291,31799759806504,1), (221980500,34108383592298,0), (223511400,29413398422423,1), (227424791,2865548875879,0),
  (235079291,15967833070879,1), (237289500,29195027019173,0), (238820400,24500041849298,0), (242733791,29070117265879,1), (244944000,5720101169798,0), (250388291,135906335254,0),
  (254129400,19586685276173,0), (258042791,13238190530254,0), (260253000,806744596673,1), (261783900,38148254552423,1), (265697291,26340474725254,1), (267907500,19368313872923,1),
  (273351791,39442758920254,1), (275562000,37929883149173,1), (277092900,33234897979298,0), (290871000,33016526576048,0), (296315291,36713116379629,1), (303969791,7778905449004,0),
  (307710900,23408184833048,1), (311624291,20881189644004,0), (313834500,4628244153548,1), (315365400,41969754109298,0), (321489000,23189813429798,1), (329143500,41751382706048,0),
  (330674400,37056397536173,1), (334587791,18151547103379,1), (338328900,13581471686798,0), (342242291,31253831298379,0), (344452500,36838026132923,1), (349896791,2319620367754,1),
  (357551291,15421904562754,1), (365205791,28524188757754,1), (367416000,8449743710423,0), (368946900,3754758540548,0), (372860291,41626472952754,1), (375070500,27011312986673,1),
  (380514791,12692262022129,1), (382725000,3536387137298,0), (384255900,40877897093048,0), (388169291,25794546217129,0), (390379500,22097956413548,0), (395823791,38896830412129,1),
  (398034000,40659525689798,0), (403478291,9962619481504,1), (411132791,23064903676504,0), (414873900,31051183946798,1), (420997500,12271243267298,1), (422528400,7576258097423,0),
  (426441791,7232976940879,0), (428652000,30832812543548,0), (436306500,7357886694173,0), (441750791,33437545330879,1), (443961000,25919455970423,1), (445491900,21224470800548,1),
  (451615500,2444530121048,0), (453146400,39786040076798,0), (457059791,17605618595254,1), (464714291,30707902790254,0), (468455400,34872683503673,1), (472368791,1773691859629,0),
  (474579000,16092742824173,0), (476109900,11397757654298,0), (480023291,14875976054629,0), (482233500,34654312100423,0), (489888000,11179386251048,0), (491418900,6484401081173,0),
  (495332291,41080544444629,1), (497542500,29740955527298,1), (499073400,25045970357423,1), (502986791,12146333514004,0), (506727900,1571044508048,0), (510641291,25248617709004,0),
  (512851500,24827598954173,1), (518295791,38350901904004,1), (522036900,38694183060548,0), (525950291,9416690973379,0), (528160500,19914242381048,0), (529691400,15219257211173,0),
  (533604791,22518975168379,1), (543469500,15000885807923,1), (545000400,10305900638048,0), (548913791,6687048432754,1), (551124000,33562455084173,1), (552654900,28867469914298,0),
  (556568291,19789332627754,0), (558778500,10087529234798,1), (560309400,5392544064923,1), (564222791,32891616822754,0), (571877291,3957405892129,1), (575618400,479187491798,1),
  (579531791,17059690087129,1), (581742000,23735741937923,0), (583272900,19040756768048,1), (587186291,30161974282129,0), (589396500,260816088548,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (54970801318125, 625781859796, [
  (1020600,33560668883296,0), (3913391,23393756239358,1), (16329600,32846762372671,1), (21432600,32608793535796,1), (24325391,52901892011858,1), (31638600,32132855862046,0),
  (36741600,31894887025171,1), (44737391,27439226466233,0), (60046391,49570328295608,1), (67359600,30467074003921,0), (71442000,52265019461671,0), (80458391,24107662749983,0),
  (87771600,29515198656421,1), (90664391,38861730636233,0), (91854000,51313144114171,0), (105973391,6022031147483,1), (107163000,50599237603546,0), (108183600,28563323308921,1),
  (116179391,20776099033733,1), (123492600,27849416798296,1), (126385391,35530166919983,1), (136591391,50284234806233,1), (137781000,49171424582296,1), (151900391,17444535317483,0),
  (158193000,48219549234796,0), (159213600,26183634940171,1), (167209391,39575637146858,0), (169419600,25707697266421,1), (172312391,46952671089983,1), (173502000,47505642724171,0),
  (177415391,54329705033108,1), (179625600,25231759592671,1), (182518391,6735937658108,1), (184728600,24993790755796,0), (193914000,46553767376671,0), (194934600,24517853082046,0),
  (197827391,28867039487483,1), (199017000,46315798539796,0), (205140600,24041915408296,1), (215346600,23565977734546,1), (218239391,3404373941858,1), (228445391,18158441828108,1),
  (238651391,32912509714358,1), (243754391,40289543657483,1), (244944000,44174079007921,0), (245964600,22138164713296,1), (251067600,21900195876421,0), (259063391,7449844168733,0),
  (276582600,20710351692046,0), (279475391,36957979941233,0), (281685600,20472382855171,1), (284578391,44335013884358,0), (286788600,20234414018296,1), (291891600,19996445181421,1),
  (294784391,4118280452483,0), (302097600,19520507507671,1), (312303600,19044569833921,1), (320299391,41003450168108,1), (321489000,40604546454796,1), (325402391,48380484111233,0),
  (330505391,786716736233,0), (340711391,15540784622483,0), (345814391,22917818565608,1), (347004000,39414702270421,1), (348024600,17378787975796,0), (352107000,39176733433546,0),
  (353127600,17140819138921,1), (356020391,37671886451858,0), (358230600,16902850302046,0), (372519000,38224858086046,1), (377622000,37986889249171,1), (386638391,26963288792483,0),
  (387828000,37510951575421,1), (388848600,15475037280796,0), (393951600,15237068443921,0), (401947391,49094390621858,0), (412153391,8877657189983,0), (413343000,36321107391046,0),
  (427462391,31008759019358,0), (428652000,35607200880421,0), (437668391,45762826905608,0), (447874391,5546093473733,1), (452977391,12923127416858,1), (454167000,34417356696046,1),
  (455187600,12381442401421,1), (459270000,34179387859171,1), (480702600,11191598217046,1), (488698391,9591563700608,0), (490908600,10715660543296,1), (493801391,16968597643733,0),
  (496011600,10477691706421,0), (498904391,24345631586858,0), (500094000,32275637164171,0), (509110391,39099699473108,0), (516423600,9525816358921,1), (519316391,53853767359358,0),
  (520506000,31323761816671,1), (534625391,21014067870608,0), (535815000,30609855306046,0), (536835600,8573941011421,1), (539728391,28391101813733,0), (544831391,35768135756858,1),
  (549934391,43145169699983,0), (552144600,7860034500796,1), (555037391,50522203643108,0), (556227000,29657979958546,1), (557247600,7622065663921,0), (560140391,2928436268108,0),
  (567453600,7146127990171,1), (570346391,17682504154358,1), (572556600,6908159153296,0), (580552391,32436572040608,1), (590758391,47190639926858,0), (591948000,27992198100421,0),
  (598071600,5718314968921,0), (600964391,6973906494983,0), (608277600,5242377295171,0), (613380600,5004408458296,0), (616273391,29105008324358,1), (622566000,26564385079171,1),
  (623586600,4528470784546,1), (631582391,51236110153733,1), (633792600,4052533110796,0), (646891391,18396410664983,0), (659307600,2862688926421,1), (664410600,2624720089546,1),
  (667303391,47904546437483,0), (668493000,24422665547296,1), (672406391,310779062483,1), (674616600,2148782415796,1), (694008000,23232821362921,1), (697921391,37195948778108,0),
  (703024391,44572982721233,0), (705234600,720969394546,1), (738745391,41241419004983,1), (748951391,1024685573108,1), (754054391,8401719516233,0), (759157391,15778753459358,1),
  (769363391,30532821345608,1), (770553000,19663288809796,0), (774466391,37909855288733,0), (776676600,52360206996421,1), (780759000,19187351136046,0), (784672391,52663923174983,1),
  (815290391,41955325515608,1), (817500600,50456456301421,0), (820393391,49332359458733,1), (822603600,50218487464546,0), (825496391,1738592083733,1), (827706600,49980518627671,1),
  (830599391,9115626026858,1), (837912600,49504580953921,1), (841995000,16331725093546,0), (845908391,31246727856233,1), (857304000,15617818582921,0), (858324600,48552705606421,0),
  (861217391,53377829685608,0), (866320391,5784062310608,1), (873633600,47838799095796,1), (876526391,20538130196858,1), (877716000,14665943235421,0), (881629391,27915164139983,0),
  (883839600,47362861422046,0), (886732391,35292198083108,0), (887922000,14190005561671,1), (902041391,2452498594358,0), (908334000,13238130214171,0), (917350391,24583600423733,1),
  (929766600,45221141890171,0), (937762391,54091736196233,0), (945075600,44507235379546,1), (947968391,13875002764358,1), (955281600,44031297705796,1), (963277391,36006104593733,1),
  (964467000,10620473008546,1), (968380391,43383138536858,0), (973483391,50760172479983,1), (978586391,3166405104983,0), (983689391,10543439048108,1), (989982000,9430628824171,0),
  (991002600,42365515847671,1), (993895391,25297506934358,1), (995085000,9192659987296,0), (996105600,42127547010796,0), (1001208600,41889578173921,1), (1019410391,7211875331858,0),
  (1020600000,8002815802921,0), (1026723600,40699733989546,1), (1030806000,7526878129171,1), (1031826600,40461765152671,1), (1034719391,29342977161233,1), (1036929600,40223796315796,1),
  (1051218000,6575002781671,0), (1055131391,3880311615608,1), (1056321000,6337033944796,1), (1060234391,11257345558733,1), (1071630000,5623127434171,0), (1080646391,40765481331233,0),
  (1085749391,48142515274358,0), (1087959600,37844107947046,0), (1092042000,4671252086671,1), (1093062600,37606139110171,1), (1101058391,15302815785608,1), (1106161391,22679849728733,0),
  (1116367391,37433917614983,1), (1123680600,36178326088921,1), (1126573391,52187985501233,0), (1127763000,3005470228546,1), (1131676391,4594218126233,0), (1133886600,35702388415171,0),
  (1143072000,2291563717921,0), (1144092600,35226450741421,1), (1146985391,26725319955608,0), (1149195600,34988481904546,0), (1152088391,34102353898733,1), (1163484000,1339688370421,0),
  (1167397391,1262654409983,0), (1177603391,16016722296233,1), (1178793000,625781859796,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (79402268570625, 368639911174, [
  (2212391,10425530607077,1), (3402000,3462234790549,1), (3913391,2175944262077,1), (4422600,12330540111424,1), (5103000,44710166515549,1), (5614391,73328626487702,0),
  (6123600,53578471836424,0), (6804000,6555829669924,0), (7315391,65079040142702,1), (7824600,15424134990799,0), (8505000,47803761394924,1), (9016391,56829453797702,1),
  (10717391,48579867452702,0), (12418391,40330281107702,0), (14119391,32080694762702,1), (14628600,21611324749549,1), (15309000,53990951153674,1), (15820391,23831108417702,1),
  (16329600,62859256474549,0), (17521391,15581522072702,1), (18030600,24704919628924,0), (18711000,57084546033049,0), (19222391,7331935727702,0), (19731600,65952851353924,0),
  (20412000,18930209187424,1), (20923391,78484617953327,0), (22624391,70235031608327,0), (24834600,30892109387674,1), (26026391,53735858918327,0), (26535600,72140041112674,1),
  (27216000,25117398946174,0), (27727391,45486272573327,0), (28236600,33985704267049,1), (28917000,66365330671174,0), (29937600,75233635992049,0), (31129391,28987099883327,0),
  (31638600,37079299146424,1), (32830391,20737513538327,0), (34531391,12487927193327,0), (35040600,40172894025799,1), (36741600,2018557180174,1), (37933391,75391023073952,1),
  (39123000,75646115309299,1), (39634391,67141436728952,0), (40824000,37491778463674,0), (41335391,58891850383952,1), (41844600,46360083784549,0), (42525000,78739710188674,1),
  (43036391,50642264038952,1), (43545600,8205746938924,0), (44226000,40585373343049,1), (44737391,42392677693952,1), (46438391,34143091348952,1), (46947600,11299341818299,1),
  (49840391,17643918658952,0), (51030000,46772563101799,0), (52050600,55640868422674,0), (52731000,8618226256174,0), (53242391,1144745968952,1), (53751600,17486531577049,0),
  (54432000,49866157981174,0), (54943391,72297428194577,0), (55452600,58734463302049,1), (56133000,11711821135549,0), (58345391,55798255504577,0), (58854600,61828058181424,1),
  (59535000,14805416014924,1), (60555600,23673721335799,0), (61747391,39299082814577,0), (62937000,17899010894299,1), (63448391,31049496469577,1), (63957600,26767316215174,0),
  (65149391,22799910124577,1), (67359600,29860911094549,0), (68040000,62240537498674,1), (68551391,6300737434577,1), (70252391,77453419660202,1), (70761600,32954505973924,1),
  (71953391,69203833315202,1), (73654391,60954246970202,1), (74844000,68427727257424,1), (75355391,52704660625202,0), (75864600,77296032578299,1), (76545000,30273390411799,1),
  (77056391,44455074280202,1), (77565600,39141695732674,1), (78246000,71521322136799,1), (78757391,36205487935202,0), (79947000,33366985291174,1), (80458391,27955901590202,1),
  (82159391,19706315245202,1), (82668600,4080953766424,0), (83860391,11456728900202,1), (85561391,3207142555202,1), (86070600,7174548645799,0), (86751000,39554175049924,0),
  (87262391,74359824780827,0), (87771600,48422480370799,1), (88452000,1399838204299,1), (88963391,66110238435827,0), (89472600,10268143525174,1), (90153000,42647769929299,1),
  (91173600,51516075250174,1), (91854000,4493433083674,0), (94066391,41361479400827,1), (94575600,54609670129549,1), (95256000,7587027963049,0), (95767391,33111893055827,1),
  (96276600,16455333283924,1), (97468391,24862306710827,0), (97977600,57703265008924,0), (98658000,10680622842424,0), (99169391,16612720365827,0), (99678600,19548928163299,1),
  (100359000,51928554567424,0), (100870391,8363134020827,1), (101379600,60796859888299,1), (102060000,13774217721799,0), (102571391,113547675827,0), (104272391,71266229901452,0),
  (105973391,63016643556452,0), (106482600,25736117922049,1), (109375391,46517470866452,0), (110565000,61209339205549,0), (111076391,38267884521452,0), (111585600,70077644526424,0),
  (112266000,23055002359924,0), (113286600,31923307680799,0), (114478391,21768711831452,0), (114987600,73171239405799,0), (116179391,13519125486452,1), (117880391,5269539141452,1),
  (118389600,76264834285174,1), (119070000,29242192118674,0), (120090600,38110497439549,0), (121282391,68172635022077,0), (122472000,32335786998049,0), (122983391,59923048677077,1),
  (123492600,41204092318924,0), (124173000,73583718723049,0), (124684391,51673462332077,1), (125193600,3049755473299,1), (126385391,43423875987077,1), (126894600,44297687198299,0),
  (127575000,76677313602424,1), (128086391,35174289642077,1), (129787391,26924703297077,0), (130296600,47391282077674,1), (130977000,368639911174,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 506178554272, [
  (2382491,24356952257606,0), (12247200,76281055482022,0), (15309000,32170032025522,1), (25345991,65301590366981,1), (30618000,63833885496772,0), (34531391,56457548535356,0),
  (58174200,45163130518897,0), (71272991,21081381208856,0), (103421891,53181977486606,0), (104101200,14045205555772,0), (122472000,1598035570522,1), (126385391,94126615595981,0),
  (142373700,93204839233897,0), (160744500,80757669248647,0), (165337200,14591134063897,0), (172312391,49906406437856,1), (172991700,30423060799522,1), (176053500,112421522719897,0),
  (183708000,2143964078647,0), (186090491,99695086378856,0), (188300700,62086914270772,0), (195275891,90851044547231,1), (195955200,77918841006397,1), (209053991,14530239111356,1),
  (211264200,109582694477647,0), (218918700,125414621213272,1), (226573200,15137062572022,1), (232017491,55474877220731,1), (249536700,62632842778897,1), (264845700,94296696250147,1),
  (272500200,110128622985772,1), (287129891,2410626230981,0), (287809200,15682991080147,0), (300907991,52199306171981,1), (306180000,3235821094897,0), (310093391,43355264340356,1),
  (321489000,34899674566147,1), (346834991,7979097013856,0), (349045200,16228919588272,0), (352107000,98227381508647,1), (356020391,125244540559106,0), (369798491,48923735123231,1),
  (372008700,63724699795147,0), (387317700,95388553266397,1), (392761991,89868373232606,0), (415725491,4703525965106,1), (424910891,121968969510356,1), (433244700,64270628303272,1),
  (440899200,80102555038897,0), (443961000,35991531582397,1), (447874391,36804122242856,0), (459270000,67655385053647,1), (461652491,86592802183856,1), (466924500,83487311789272,0),
  (470837891,77748760352231,0), (484615991,1427954916356,0), (486826200,48984630075772,1), (493801391,118693398461606,0), (497542500,20705533354897,1), (509789700,96480410282647,1),
  (516764891,33528551194106,0), (530542991,83317231135106,1), (548062200,49530558583897,0), (553506491,124261869244481,1), (574087500,52915315334272,0), (585655391,30252980145356,0),
  (593989200,18412633620772,0), (608618891,71197618254731,0), (609298200,50076487092022,0), (612360000,5965463635522,1), (622396991,120986298195731,1), (627669000,37629317106772,1),
  (647570700,3126635393272,0), (654545891,26977409096606,0), (668323991,76766089037606,0), (670534200,50622415600147,1), (673596000,6511392143647,0), (691287491,117710727146981,0),
  (708806700,3672563901397,1), (714250991,32545879879481,1), (746399891,64646476157231,0), (747079200,82832197579522,1), (765450000,70385027594272,1), (769363391,105591114266606,1),
  (783141491,29270308830731,0), (785351700,35882345880772,0), (788413500,117880807801147,1), (806104991,70214946940106,1), (808315200,83378126087647,1), (815290391,61370905108481,1),
  (829068491,111159585049481,1), (834340500,86762882838022,0), (838253891,102315543217856,0), (841995000,102594809573647,0), (852031991,25994737781981,1), (869551200,83924054595772,1),
  (874995491,66939375891356,0), (892514700,5310349425772,0), (895576500,87308811346147,0), (930107891,13875124901606,0), (930787200,84469983103897,1), (933849000,40358959647397,0),
  (943885991,63663804842606,0), (946096200,116133836575147,0), (949158000,72022813118647,0), (976034891,95764401120356,1), (976714200,53352058140772,1), (987430500,25072961419897,1),
  (989812991,19443595684481,1), (992023200,85015911612022,0), (995085000,40904888155522,0), (999677700,100847838347647,1), (1002739500,56736814891147,0), (1012776491,60388233793856,0),
  (1035739991,101332871903231,1), (1053259200,85561840120147,1), (1058703491,16168024635731,1), (1067888891,7323982804106,0), (1068568200,117225693591397,1), (1083877200,22780061685772,1),
  (1086939000,104778523606147,0), (1090852391,48268620913481,1), (1094593500,120610450341772,0), (1102248000,10332891700522,1), (1104630491,98057300854481,0), (1106840700,70275841892647,1),
  (1113815891,89213259022856,0), (1129804200,117771622099522,0), (1136779391,4048411755356,1), (1148175000,105324452114272,0), (1150557491,53837091696356,0), (1159742891,44993049864731,0),
  (1160422200,54989843665147,0), (1173520991,94781729805731,0), (1175731200,86653697136397,0), (1191040200,118317550607647,0), (1219447991,50561520647606,1), (1229312700,71367698908897,0),
  (1236967200,87199625644522,1), (1244621700,103031552380147,0), (1247683500,58920528923647,1), (1251596891,82662116925356,0), (1265374991,6341311489481,0), (1270647000,106416309130522,0),
  (1288338491,47285949598856,0), (1298203200,87745554152647,1), (1316574000,75298384167397,0), (1320487391,79386545876606,1), (1321166700,9131848982647,0), (1324228500,91130310903022,0),
  (1334265491,3065740440731,0), (1336475700,40795702453897,0), (1351784700,72459555925147,1), (1357228991,44010378550106,0), (1374748200,119955336132022,0), (1377810000,75844312675522,1),
  (1389377891,76110974827856,1), (1397711700,41341630962022,1), (1405366200,57173557697647,0), (1408428000,13062534241147,1), (1412341391,117055612937231,1), (1416082500,28894460976772,1),
  (1423737000,44726387712397,0), (1426119491,40734807501356,1), (1428329700,104669337904522,1), (1431391500,60558314448022,1), (1446700500,92222167919272,1), (1458268391,72835403779106,1),
  (1458947700,41887559470147,0), (1472046491,122624083720106,1), (1477318500,29440389484897,1), (1481231891,113780041888481,0), (1484973000,45272316220522,1), (1495009991,37459236452606,1),
  (1497220200,121047193148272,1), (1504874700,10769634507022,0), (1517973491,78403874561981,0), (1540936991,119348512671356,0), (1550801700,105761194920772,1), (1558456200,121593121656397,0),
  (1566110700,11315563015147,1), (1569172500,93314024935522,1), (1573085891,25339623572231,0), (1586863991,75128303513231,0), (1589074200,58811343222022,1), (1596049391,66284261681606,0),
  (1612037700,106307123428897,1), (1619012891,107228899790981,1), (1632790991,30908094355106,0), (1638063000,109691880179272,0), (1641976391,22064052523481,0), (1657964700,75189198465772,1),
  (1673273700,106853051937022,1), (1678717991,112797370573856,0), (1696237200,28239346767022,0), (1699299000,110237808687397,0), (1701681491,27632523306356,0), (1710866891,18788481474731,1),
  (1719200700,75735126973897,0), (1733830391,59733119584106,0), (1734509700,107398980445147,1), (1747608491,109521799525106,1), (1749818700,12953348539522,0), (1768189500,506178554272,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 731245758994, [
  (5444291,77199567245312,0), (13778100,49209697280494,0), (36062291,2407361632187,0), (59705100,42658555182994,1), (66680291,53724641395937,1), (71272991,23589387747437,1),
  (74334791,3499218648437,1), (82668600,39382984134244,1), (89643791,29157858530312,1), (91854000,113738446940869,0), (101890991,74906667511187,0), (114817500,110462875892119,0),
  (132508991,114461898062,0), (137781000,107187304843369,0), (140163491,75998524527437,0), (143225291,55908355428437,0), (166188791,31341572562812,0), (173843291,107225635192187,1),
  (174522600,26280699939244,1), (178435991,77090381543687,1), (181497791,57000212444687,0), (206671500,97360591697119,1), (209053991,2298175930562,1), (220449600,19729557841744,1),
  (229635000,94085020648369,0), (239671991,53615455694312,0), (243413100,16453986792994,1), (275562000,87533878550869,0), (289340100,9902844695494,1), (293253491,80365952592437,0),
  (298525500,84258307502119,1), (303969791,10050360745937,0), (319278791,35709000627812,0), (321489000,80982736453369,0), (326933291,111593063257187,0), (334587791,61367640509687,1),
  (335267100,3351702597994,1), (339180491,31232386861187,1), (362143991,6665603995562,1), (369798491,82549666624937,0), (380514791,12234074778437,1), (381194100,122910045877369,0),
  (388169291,88118137407812,1), (390379500,71156023307119,0), (404157600,119634474828619,1), (413343000,67880452258369,0), (423379991,109300163523062,0), (436306500,64604881209619,0),
  (450084600,113083332731119,1), (464714291,90301851440312,0), (480023291,115960491322187,1), (482233500,58053739112119,1), (496011600,106532190633619,1), (499924991,111483877555562,0),
  (502986791,91393708456562,0), (522888491,86917094689937,1), (528160500,51502597014619,0), (530542991,36691671942437,1), (541259291,92485565472812,0), (541938600,99981048536119,0),
  (564222791,67918782607187,0), (571877291,17693359859687,1), (574087500,44951454917119,1), (597051000,41675883868369,1), (610829100,90154335389869,1), (614742491,114759448604312,1),
  (620014500,38400312819619,0), (622396991,64534025856812,0), (625458791,44443856757812,1), (630051491,14308603109312,0), (642978000,35124741770869,1), (660669491,65625882873062,0),
  (663731291,45535713774062,0), (683632991,41059100007437,0), (702003791,46627570790312,1), (702683100,77052051194869,1), (711868500,25298028624619,1), (717312791,72286210672187,1),
  (725646600,73776480146119,1), (734832000,22022457575869,1), (737214491,67809596905562,1), (755585291,73378067688437,0), (757795500,18746886527119,1), (775486991,68901453921812,1),
  (780759000,15471315478369,0), (786203291,124695347452187,1), (801512291,24244501957187,0), (803722500,12195744429619,0), (809166791,100128564586562,0), (816821291,49903141839062,0),
  (817500600,60674195951119,1), (821413991,19767888190562,1), (824475791,125787204468437,0), (839784791,25336358973437,1), (844377491,121310590701812,1), (863427600,54123053853619,1),
  (872613000,2369031283369,1), (878057291,26428215989687,1), (893366291,52086855871562,1), (895576500,125202945611494,1), (897958991,21951602223062,1), (918540000,121927374562744,0),
  (932318100,44296340707369,1), (941503500,118651803513994,0), (946947791,78837352769687,0), (951540491,48702099121187,0), (964467000,115376232465244,0), (969911291,54270569904062,1),
  (977565791,4045147156562,0), (978245100,37745198609869,1), (982158491,100019378884937,1), (985220291,79929209785937,1), (1005121991,75452596019312,1), (1024172100,31194056512369,1),
  (1031147291,30795644054687,0), (1033357500,105549519318994,0), (1043394491,76544453035562,1), (1046456291,56454283936562,0), (1047135600,27918485463619,0), (1054110791,6228861189062,0),
  (1066357991,51977670169937,1), (1077074291,107771563700312,1), (1079284500,98998377221494,0), (1092383291,7320718205312,1), (1093062600,21367343366119,1), (1102248000,95722806172744,0),
  (1116026100,18091772317369,1), (1123001291,58637997969062,1), (1125211500,92447235123994,0), (1130655791,8412575221562,1), (1138310291,84296637850937,0), (1138989600,14816201268619,1),
  (1145964791,34071215103437,0), (1184237291,35163072119687,0), (1184916600,8265059171119,0), (1191891791,111047134749062,0), (1194102000,82620521977744,0), (1196484491,80911881100562,1),
  (1199546291,60821712001562,1), (1207200791,10596289254062,0), (1207880100,4989488122369,0), (1214855291,86480351883437,0), (1227102491,6119675487437,0), (1237818791,61913569017812,0),
  (1240029000,76069379880244,0), (1253127791,87572208899687,0), (1253807100,124547831401744,0), (1257720491,57436955251187,0), (1262992500,72793808831494,1), (1265374991,7211532503687,1),
  (1268436791,113230848781562,1), (1276770600,121272260352994,0), (1285956000,69518237782744,0), (1291400291,88664065915937,0), (1299054791,38438643168437,0), (1299734100,117996689304244,1),
  (1306709291,114322705797812,0), (1326610991,109846092031187,1), (1331883000,62967095685244,0), (1345661100,111445547206744,1), (1352636291,65189140066562,1), (1354846500,59691524636494,1),
  (1360290791,14963717319062,1), (1364883491,110937949047437,1), (1368624600,108169976157994,0), (1380192491,10487103552437,1), (1398563291,16055574335312,1), (1400773500,53140382538994,0),
  (1413872291,41714214217187,0), (1414551600,101618834060494,0), (1418464991,11578960568687,0), (1423737000,49864811490244,1), (1433773991,37237600450562,0), (1437515100,98343263011744,0),
  (1444490291,93031493980937,0), (1446700500,46589240441494,0), (1452144791,42806071233437,1), (1464391991,88554880214312,0), (1482762791,94123350997187,1), (1505726291,69556568131562,1),
  (1506405600,88516549865494,0), (1513380791,19331145384062,0), (1515591000,36762527295244,1), (1529369100,85240978816744,1), (1540936991,90738594246812,0), (1586863991,41605028515562,1),
  (1607445000,23660243100244,1), (1621223100,72138694621744,1), (1625136491,42696885531812,1), (1648099991,18130102666187,0), (1653372000,17109101002744,0), (1667150100,65587552524244,0),
  (1676335500,13833529953994,0), (1678717991,69447382429937,1), (1689434291,125241275960312,0), (1697088791,75015853212812,1), (1720052291,50449070347187,1), (1722262500,7282387856494,1),
  (1735361291,76107710229062,1), (1739953991,45972456580562,0), (1745226000,4006816807744,0), (1755262991,71631096462437,0), (1759004100,52485268329244,1), (1768189500,731245758994,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (126109485376875, 866552093117, [
  (5444291,124937897952541,1), (7654500,6325837174367,1), (15309000,11785122255617,0), (22963500,17244407336867,1), (42185891,94475087199166,0), (61236000,44540832743117,1),
  (74334791,115111184806291,0), (88112891,87923945101666,0), (97298291,111835613757541,1), (99508500,71837258149367,1), (111076391,84648374052916,1), (114817500,82755828311867,0),
  (122472000,88215113393117,0), (130126500,93674398474367,1), (143225291,105284471660041,1), (145435500,104592968636867,0), (157003391,78097231955416,0), (160744500,115511538799367,0),
  (166188791,102008900611291,0), (183708000,5779908666242,0), (189152291,98733329562541,0), (191362500,11239193747492,1), (199017000,16698478828742,1), (202930391,71546089857916,1),
  (221980500,33076334072492,1), (237289500,43994904234992,0), (248857391,64994947760416,1), (258042791,88906616416291,0), (260253000,60372759478742,0), (267907500,65832044559992,0),
  (271820891,61719376711666,1), (275562000,71291329641242,0), (281006291,85631045367541,1), (283216500,76750614722492,0), (303969791,82355474318791,0), (317747891,55168234614166,1),
  (349896791,75804332221291,0), (359761500,5233980158117,1), (363674891,48617092516666,0), (382725000,21611835401867,0), (390379500,27071120483117,1), (395823791,69253190123791,1),
  (409601891,42065950419166,0), (428652000,54367545889367,1), (436306500,59826830970617,0), (441750791,62702048026291,0), (451615500,70745401133117,0), (464714291,59426476977541,1),
  (478492391,32239237272916,1), (487677791,56150905928791,1), (489888000,98041826539367,0), (510641291,52875334880041,1), (535815000,4688051649992,1), (543469500,10147336731242,0),
  (551124000,15606621812492,0), (558778500,21065906893742,1), (570346391,19136953077916,0), (579531791,43048621733791,1), (581742000,37443762137492,1), (589396500,42903047218742,0),
  (593309891,15861382029166,0), (602495291,39773050685041,1), (604705500,53821617381242,1), (612360000,59280902462492,0), (625458791,36497479636291,1), (635323500,75658757706242,0),
  (642978000,81118042787492,0), (648422291,33221908587541,1), (658287000,92036612949992,0), (665941500,97495898031242,0), (671385791,29946337538791,0), (681250500,108414468193742,1),
  (685163891,2759097834166,0), (696559500,119333038356242,0), (719523000,9601408223117,0), (731090891,122317441113541,0), (740276291,20119624392541,1), (742486500,25979263466867,0),
  (757795500,36897833629367,1), (763239791,16844053343791,0), (765450000,42357118710617,1), (786203291,13568482295041,1), (796068000,64194259035617,1), (799981391,112490727967291,1),
  (803722500,69653544116867,0), (809166791,10292911246291,0), (832130291,7017340197541,0), (834340500,91490684441867,0), (841995000,96949969523117,1), (845908391,105939585869791,1),
  (864958500,113327824766867,1), (872613000,118787109848117,1), (880267500,124246394929367,0), (891835391,99388443772291,1), (901020791,123300112428166,0), (914798891,96112872723541,1),
  (918540000,25433334958742,0), (926194500,30892620039992,1), (946947791,116748970330666,0), (956812500,52729760364992,0), (960725891,89561730626041,0), (969911291,113473399281916,1),
  (972121500,63648330527492,1), (979776000,69107615608742,0), (983689391,86286159577291,0), (987430500,74566900689992,1), (992874791,110197828233166,0), (995085000,80026185771242,0),
  (1002739500,85485470852492,1), (1006652891,83010588528541,1), (1018048500,96404041014992,0), (1025703000,101863326096242,0), (1052579891,76459446431041,0), (1061765291,100371115086916,0),
  (1071630000,8509551206867,0), (1075543391,73183875382291,1), (1079284500,13968836288117,1), (1107692291,93819972989416,0), (1109902500,35805976613117,1), (1117557000,41265261694367,1),
  (1121470391,66632733284791,0), (1130655791,90544401940666,1), (1144433891,63357162236041,1), (1148175000,63102402019367,1), (1153619291,87268830891916,1), (1163484000,74020972181867,0),
  (1167397391,60081591187291,0), (1178793000,84939542344367,1), (1199546291,80717688794416,0), (1213324391,53530449089791,0), (1222509791,77442117745666,0), (1236287891,50254878041041,1),
  (1240029000,2504337617492,1), (1247683500,7963622698742,0), (1268436791,70890975648166,0), (1278301500,29800763023742,0), (1282214891,43703735943541,0), (1291400291,67615404599416,0),
  (1293610500,40719333186242,0), (1301265000,46178618267492,1), (1305178391,40428164894791,0), (1308919500,51637903348742,1), (1314363791,64339833550666,1), (1324228500,62556473511242,0),
  (1347192000,78934328754992,1), (1354846500,84393613836242,1), (1362501000,89852898917492,0), (1374068891,30601451748541,1), (1383254291,54513120404416,0), (1385464500,106230754161242,0),
  (1393119000,111690039242492,0), (1397032391,27325880699791,0), (1454355000,29254834515617,0), (1469664000,40173404678117,0), (1475108291,41410836209416,0), (1477318500,45632689759367,1),
  (1488886391,14223596504791,0), (1500282000,62010545003117,0), (1507936500,67469830084367,1), (1521035291,34859694111916,1), (1534813391,7672454407291,0), (1543998791,31584123063166,1),
  (1553863500,100225540571867,1), (1561518000,105684825653117,1), (1569172500,111144110734367,0), (1576827000,116603395815617,1), (1589925791,25032980965666,0), (1592136000,1412480601242,1),
  (1599790500,6871765682492,1), (1612889291,21757409916916,0), (1615099500,17790335844992,0), (1626667391,120679655589166,1), (1630408500,28708906007492,1), (1635852791,18481838868166,1),
  (1645717500,39627476169992,0), (1649630891,117404084540416,1), (1661026500,50546046332492,1), (1676335500,61464616494992,1), (1683990000,66923901576242,0), (1695557891,110852942442916,1),
  (1706953500,83301756819992,0), (1714608000,88761041901242,1), (1718521391,107577371394166,0), (1727706791,5379554673166,0), (1737571500,105138897144992,0), (1750670291,2103983624416,1),
  (1768189500,866552093117,0)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (238206805711875, 1533808889138, [
  (3061800,147551487195638,0), (3402000,31438559389763,1), (5274191,217975112006824,0), (6294791,11322974064574,0), (6804000,61343309890388,1), (7995791,143316355584574,1),
  (8676191,5548263623074,0), (12078191,31328220951199,1), (13098791,62882888720824,0), (13267800,237265738697513,0), (13779191,163321602471199,0), (14968800,133114711091888,0),
  (15309000,17001783286013,1), (17010000,151057561392263,1), (18201791,220656227568949,0), (19902791,114442803377074,1), (21603791,8229379185199,1), (23814000,210867062393513,1),
  (23985191,2454668743699,0), (30108791,191782675361449,1), (30618000,32469757682888,1), (33679800,178487435989388,0), (37593191,105574498056199,0), (38613791,137129165825824,1),
  (42015791,162909123153949,0), (42184800,134145909385013,1), (48819791,214469037810199,0), (50689800,89804382780638,0), (51030000,211898260686638,1), (52731000,107747233081013,1),
  (52902191,102480903176824,0), (57324791,159815528274574,1), (59535000,167556734082263,0), (62596800,75367606676888,1), (64638000,93310456977263,0), (65829791,105162018738949,0),
  (67530791,237155400258949,1), (69400800,135177107678138,0), (71442000,153119957978513,1), (72633791,156721933395199,1), (74334791,50508509203324,0), (74503800,60930830573138,1),
  (77905800,90835581073763,1), (79437791,208281848051449,1), (81138791,102068423859574,1), (82839791,234061805379574,0), (88623191,15860246554324,1), (90153000,198492682876013,1),
  (91344791,179408295843949,0), (92025191,41640203882449,0), (95256000,124246405771013,0), (97128191,199413542730574,1), (98317800,32057278365638,1), (100359000,50000128666013,0),
  (102060000,184055906772263,1), (102231191,118980075866824,1), (103251791,150534743636449,1), (104952791,44321319444574,0), (105121800,91866779366888,1), (105462000,213960657272888,1),
  (107163000,109809629667263,1), (108354791,70101276772699,1), (110224800,17620502261888,0), (110565000,139714380167888,0), (113457791,227874615620824,1), (113626800,47525252762513,0),
  (113967000,169619130668513,0), (116859791,15447767237074,1), (118560791,147441148757074,0), (118729800,211485781369388,0), (119070000,95372853563513,1), (119241191,9673056795574,1),
  (120430800,107334753763763,1), (120942191,141666438315574,1), (122472000,125277604064138,1), (124173000,21126576458513,1), (125364791,199001063413324,0), (125874000,155182354564763,0),
  (127065791,92787639221449,0), (127746191,193226352971824,1), (130977000,80936077459763,0), (132849191,112792886108074,1), (136080000,6689800354763,1), (137781000,140745578461013,0),
  (138972791,63914087013949,1), (140842800,48556451055638,1), (141183000,170650328961638,1), (142543800,182612229161888,1), (144075791,221687425862074,1), (144244800,78461201556263,1),
  (144756191,83919333900574,0), (146286000,96404051856638,1), (149688000,126308802357263,1), (151560191,135479248556824,0), (152580791,167033916326449,1), (154962191,161259205884949,0),
  (155982791,192813873654574,0), (156151800,64024425452513,1), (158193000,81967275752888,0), (159894000,216023053859138,0), (160065191,80825739021199,0), (163467191,106605696349324,1),
  (164487791,138160364118949,1), (169759800,183643427455013,0), (171801000,201586277755388,0), (172992791,83506854583324,1), (173673191,183945568333699,1), (174693791,215500236103324,1),
  (176563800,5246122744388,1), (178264800,139301900850638,1), (179796791,135066769239574,0), (179965800,35150873245013,0), (180477191,235505482989949,1), (181497791,28853345047699,1),
  (182007000,53093723545388,0), (183708000,187149501651638,0), (185409000,82998474046013,0), (187281191,48858591934324,1), (188301791,80413259703949,1), (188470800,229016152352513,1),
  (190002791,212406641223949,1), (190512000,8752196941013,0), (191703791,106193217032074,0), (191872800,20714097141263,1), (192384191,206631930782449,1), (193573800,154769875247513,1),
  (193914000,38656947441638,0), (195615000,172712725547888,0), (195786191,232411888110574,1), (196806791,25759750168324,1), (197316000,68561697942263,0), (199017000,202617476048513,0),
  (200208791,51539707496449,0), (202419000,232522226549138,0), (202590191,45764997054949,0), (205480800,140333099143763,1), (207522000,158275949444138,0), (208713791,235093003672699,1),
  (210414791,128879579480824,1), (212284800,200142600145013,0), (216198191,148884826367449,1), (217387800,125896323040013,0), (219429000,143839173340388,0), (221130000,39688145734763,1),
  (224022791,231999408793324,0), (225892800,81554796435638,1), (226233000,203648674341638,1), (226404191,226224698351824,1), (227424791,19572560409574,0), (227593800,215610574541888,0),
  (231336000,129402397236638,1), (231507191,145791231488074,0), (234228791,71132475065824,0), (234738000,159307147737263,0), (238140000,189211898237888,1), (240012191,91137721952449,1),
  (244434791,148472347050199,0), (244944000,10814593527263,1), (245115191,10704255088699,0), (246135791,42258922858324,1), (247836791,174252304378324,1), (248005800,156832271833763,0),
  (248346000,40719344027888,0), (251238791,200032261706449,0), (251407800,186737022334388,1), (251919191,62264169744949,1), (253108800,82585994728763,0), (255321191,88044127073074,1),
  (256510800,112490745229388,0), (256851000,234584623135388,1), (259743791,145378752170824,0), (261444791,39165327978949,1), (261954000,160338346030388,0), (262125191,139604041729324,1),
  (263145791,171158709498949,0), (263314800,172300246230638,1), (265015800,68149218625013,1), (267228191,59170574865574,1), (268758000,220147847031638,1), (270459000,115996819426013,1),
  (274032191,110730489521824,0), (275733191,4517065329949,0), (280155791,61851690427699,0), (280665000,205711070927888,1), (284067000,235615821428513,1), (285427800,9370915916888,1),
  (285768000,131464793822888,1), (287640191,213850318834324,0), (288829800,39275666417513,0), (289170000,161369544323513,0), (292062791,32978138220199,0), (292572000,191274294824138,1),
  (297675000,117028017719138,1), (297846191,52983385106824,1), (299035800,128989917919388,1), (301077000,146932768219763,0), (302949191,210756723954949,0), (304479000,176837518720388,0),
  (306180000,72686491114763,0), (307371791,29884543340824,1), (309582000,102591241615388,1), (314685000,28344964510388,1), (315876791,213437839517074,0), (319278791,1010991133324,1),
  (319788000,192305493117263,1), (321148800,204267393317513,0), (322680791,26790948461449,0), (324381791,158784329981449,0), (324550800,234172143818138,0), (329484791,78350863117699,1),
  (330165191,178789576868074,0), (331185791,210344244637699,1), (331354800,55774839107513,1), (332886791,104130820445824,1), (333055800,189830617213763,0), (334756800,85679589608138,1),
  (335268191,98356110004324,0), (338499000,237678218014763,0), (338670191,124136067332449,1), (339690791,155690735102074,0), (352278191,227255896644949,0), (359082191,40609005589324,1),
  (360612000,74748887701013,0), (362313000,208804665807263,0), (362484191,66388962917449,0), (363504791,97943630687074,1), (364014000,104653638201638,0), (365205791,229937012207074,0),
  (367075800,12464510796263,1), (369288191,117948877573699,0), (375411791,69070078479574,1), (377112791,201063459999574,1), (378813791,94850035807699,1), (387318791,40196526272074,1),
  (389019791,172189907792074,0), (392931000,1533808889138,0)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (3913391,1497922645996823,1), (34531391,820425367413698,1), (135570791,942931724636948,0), (166188791,265434446053823,0), (227424791,1054301140294448,0), (248857391,365666920145573,0),
  (310093391,1154533614386198,1), (325402391,1887715600798073,1), (349896791,488173277368823,0), (365205791,1221355263780698,0), (371329391,1943400308626823,0), (380514791,1954537250192573,1),
  (426441791,2010221958021323,0), (457059791,1332724679438198,1), (478492391,644090459289323,0), (487677791,655227400855073,0), (518295791,2121591373678823,1), (548913791,1444094095095698,1),
  (579531791,766596816512573,0), (594840791,1499778802924448,0), (631582391,1544326569187448,1), (640767791,1555463510753198,1), (646891391,133647304192448,1), (677509391,1600011277016198,0),
  (692818391,189332012021198,1), (702003791,200468953586948,1), (778548791,1722517634239448,0), (784672391,300701427678698,1), (793857791,311838369244448,0), (799981391,1033883414090573,1),
  (809166791,1045020355656323,0), (861217391,1822750108331198,0), (962256791,1945256465554448,1), (968380391,523440258993698,1), (992874791,1267759186971323,0), (998998391,1989804231817448,0),
  (1008183791,2000941173383198,1), (1023492791,590261908388198,1), (1130655791,1434813310457573,1), (1237818791,135503461120073,0), (1259251391,1590730492378073,1), (1283745791,191188168948823,0),
  (1289869391,913233213794948,1), (1314363791,1657552141772573,0), (1329672791,246872876777573,0), (1335796391,968917921623698,0), (1427650391,1080287337281198,0), (1482762791,1147108986675698,0),
  (1528689791,1202793694504448,0), (1543998791,1935975680916323,1), (1580740391,1980523447179323,0), (1596049391,569844182184323,0), (1635852791,2047345096573823,1), (1641976391,625528890013073,1),
  (1657285391,1358710876424948,1), (1666470791,1369847817990698,1), (1743015791,748035247236323,1), (1749139391,1470080292082448,1), (1825684391,848267721328073,0), (1834869791,859404662893823,1),
  (1850178791,1592586649305698,1), (1865487791,181907384310698,1), (1926723791,970774078551323,1), (1932847391,1692819123397448,0), (1972650791,1026458786380073,0), (1987959791,1759640772791948,0),
  (2009392391,1071006552643073,1), (2033886791,1815325480620698,0), (2070628391,1859873246883698,0), (2079813791,1871010188449448,0), (2095122791,460330923454448,1), (2177791391,560563397546198,0),
  (2202285791,1304882325523823,0), (2223718391,616248105374948,0), (2248212791,1360567033352573,0), (2278830791,683069754769448,0), (2294139791,1416251741181323,1), (2300263391,2138296786027448,0),
  (2355375791,61257184015073,1), (2447229791,172626599672573,0), (2468662391,1627853630930573,0), (2499280391,950356352347448,1), (2508465791,961493293913198,1), (2523774791,1694675280325073,0),
  (2545207391,1006041060176198,1), (2560516391,1739223046588073,1), (2575825391,328543781593073,0), (2600319791,1072862709570698,0), (2615628791,1806044695982573,0), (2621752391,384228489421823,0),
  (2652370391,1850592462245573,0), (2676864791,451050138816323,0), (2707482791,1917414111640073,1), (2713606391,495597905079323,1), (2722791791,506734846645073,1), (2738100791,1239916833056948,0),
  (2799336791,2028783527297573,1), (2814645791,618104262302573,0), (2897314391,718336736394323,0), (2998353791,840843093617573,0), (3035095391,885390859880573,0), (3050404391,1618572846292448,0),
  (3059589791,1629709787858198,0), (3120825791,274715230691948,0), (3243297791,1852448619173198,1), (3258606791,441769354178198,0), (3264730391,1163814399024323,1), (3295348391,486317120441198,1),
  (3319842791,1230636048418823,0), (3350460791,553138769835698,1), (3356584391,1275183814681823,0), (3365769791,1286320756247573,0), (3381078791,2019502742659448,0), (3411696791,1342005464076323,1),
  (3463747391,2119735216751198,0), (3472932791,2130872158316948,1), (3488241791,720192893321948,1), (3534168791,775877601150698,1), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (2143861251406875, 2110056677621, [
  (851591,2122897066836583,0), (15309000,735292043089496,0), (19222391,1003634439478708,1), (46778591,396671124145333,0), (48988800,204431161788746,0), (62087591,1250503310852833,0),
  (79606800,1670795134612496,0), (94915800,260115869617496,0), (108014591,1668138619568458,1), (110224800,993297856029371,0), (123323591,378109554869083,1), (126385391,548875992210583,0),
  (138632591,1231941741576583,0), (141694391,1402708178918083,0), (157003391,112679114218708,0), (184559591,1649577050292208,1), (217387800,1837849258098746,1), (229635000,280533595821371,1),
  (245795591,777183294308458,0), (248857391,947949731649958,1), (260253000,1746897568645121,1), (261104591,1631015481015958,0), (276413591,340986416316583,0), (279475391,511752853658083,1),
  (321489000,391903011478871,1), (324550800,538539408761246,0), (356020391,493191284381833,0), (368267591,1176257033747833,0), (370477800,594224116589996,0), (401095800,2060588089413746,1),
  (416404800,649908824418746,1), (428652000,1236454413548246,1), (444812591,1157695464471583,0), (463183391,38432837113708,1), (490739591,1575330773187208,1), (505197000,614641842793871,0),
  (509110391,456068145829333,0), (535815000,2081005815617621,0), (567284591,1556769203910958,0), (569494800,1550144934316871,1), (570346391,1727535641252458,1), (597902591,1120572325919083,0),
  (615421800,1605829642145621,1), (616273391,1309698561208,1), (630730800,195150377150621,0), (643829591,1538207634634708,0), (674447591,1102010756642833,0), (705065591,665813878650958,1),
  (722584800,306519792808121,1), (750141000,1626247368349496,0), (750992591,1083449187366583,1), (753202800,1772883765631871,1), (781610591,647252309374708,0), (811377000,271252811183246,0),
  (826686000,1004434797595121,0), (829747800,1151071194877496,1), (830599391,1235654055431833,1), (872613000,1060119505423871,1), (904082591,1046326048814083,1), (921601800,1262440610534996,0),
  (936910800,1995622596946871,1), (952219800,584943331951871,1), (965318591,173932292830333,1), (979776000,1904670907493246,0), (983689391,1198530916879333,1), (995936591,1881596666245333,1),
  (998998391,2052363103586833,1), (1011245591,591567601545958,1), (1013455800,1373810026192496,1), (1026554591,1445399788253458,0), (1059382800,1429494734021246,1), (1072481591,1863035096969083,0),
  (1074691800,18815469026246,0), (1103099591,1426838218977208,1), (1106161391,1597604656318708,0), (1120618800,74500176854996,0), (1121470391,307575591619333,1), (1132866000,661045765984496,1),
  (1133717591,990641340985333,0), (1148175000,1394227752396371,0), (1149026591,1844473527692833,1), (1152088391,2015239965034333,1), (1166545800,130184884683746,1), (1178793000,716730473813246,0),
  (1179644591,1408276649700958,0), (1181854800,863366871095621,0), (1194102000,1449912460225121,1), (1243942391,706649331058708,0), (1285956000,1561281875882621,1), (1289017800,1707918273164996,1),
  (1301265000,150602610887621,0), (1320487391,688087761782458,0), (1334944800,1763602980993746,0), (1348043591,81124446449083,0), (1362501000,939469305128246,1), (1365562800,1086105702410621,0),
  (1380871800,1819287688822496,1), (1412341391,1523358379213708,1), (1442107800,464293131656246,0), (1458268391,1940993687929333,0), (1469664000,1784020707197621,1), (1500282000,1106523428614496,0),
  (1533961800,575662547313746,1), (1547060591,461636616612208,0), (1562369591,1315468803319708,1), (1565431391,1486235240661208,1), (1595197800,1364529241554371,0), (1610506800,2097711227966246,0),
  (1654223591,6878169344083,0), (1669532591,860710356051583,0), (1687051800,1475898657211871,1), (1702360800,65219392216871,0), (1715459591,1278345664767208,0), (1746077591,842148786775333,0),
  (1760535000,707449689175121,1), (1763596800,854086086457496,0), (1764448391,1866747410824333,1), (1791153000,29952410591996,0), (1792004591,1259784095490958,1), (1794214800,176588807874371,0),
  (1795066391,1430550532832458,1), (1809523800,909770794286246,0), (1824832800,1642952780698121,0), (1837080000,85637118420746,1), (1856302391,558156776848708,0), (1886068800,287958223531871,0),
  (1886920391,121959898856833,1), (1901377800,1021140209943746,1), (1902229391,975792085564333,0), (1928934000,197006534078246,1), (1963465391,103398329580583,0), (2036948591,2057931574369708,0),
  (2052257591,767902509670333,1), (2055319391,938668947011833,0), (2067566591,1621734696377833,0), (2070628391,1792501133719333,0), (2082024000,1097242643976371,1), (2085085800,1243879041258746,0),
  (2085937391,502472069019958,0), (2097333000,1830424630388246,1), (2101246391,1356304255727458,0), (2116555391,66275191028083,1), (2143260000,1886109338216996,1), (2144111591,1603173127101583,0),
  (2146321800,2032745735499371,0), (2158569000,475430073221996,1), (2174729591,1166976249109708,0), (2190038591,2020808435817208,0), (2207557800,677751178333121,0), (2208409391,901545808459333,1),
  (2223718391,1755377995166833,0), (2250423000,586799488879496,0), (2251274591,1148414679833458,0), (2269645391,29152052475583,1), (2281892591,712217801841583,0), (2312510591,276020923849708,1),
  (2326968000,2108848169531996,0), (2330029800,111623315407496,1), (2345338800,844805301819371,1), (2358437591,693656232565333,1), (2373746591,1547488419272833,1), (2392117391,428225791914958,0),
  (2406574800,1633671996059996,1), (2419673591,1965123727988458,0), (2434131000,809538320194496,1), (2437192800,956174717476871,1), (2438044391,845861100630583,1), (2452501800,1689356703888746,0),
  (2467810800,278677438893746,1), (2496218591,1946562158712208,0), (2498428800,1745041411717496,0), (2499280391,2117328596053708,1), (2510676000,187725749440121,1), (2526836591,1510365280720333,1),
  (2559664800,390046854551246,1), (2571912000,976592443680746,0), (2572763591,1928000589435958,1), (2574973800,1123228840963121,1), (2618690591,201774646744708,0), (2620900800,1178913548791871,1),
  (2679075000,1821143845750121,1), (2725002000,1876828553578871,1), (2756471591,1454680572891583,1), (2758681800,1345967672278121,1), (2759533391,1625447010233083,1), (2787089591,1018483694899708,1),
  (2789299800,668470393694996,1), (2801547000,1255015982824496,1), (2817707591,582286816907833,0), (2850535800,1457337087935621,0), (2894252591,563725247631583,1), (2940179591,981360556347208,1),
  (2955488591,1835192743054708,0), (2969946000,744572827727621,1), (2973007800,891209225009996,1), (2988316800,1624391211421871,1), (3000564000,67075549144496,1), (3003625800,213711946426871,0),
  (3019786391,1133565424412458,0), (3032033591,1816631173778458,0), (3035095391,1987397611119958,1), (3046491000,122760256973246,0), (3049552800,269396654255621,1), (3061800000,855942243385121,1),
  (3062651591,1380434295786583,1), (3065713391,1551200733128083,1), (3077109000,1589124229796996,1), (3077960591,90405231087208,1), (3080170800,1735760627079371,1), (3081022391,261171668428708,0),
  (3110788800,1058263348496246,0), (3123036000,1644808937625746,0), (3141406800,380766069913121,0), (3153654000,967311659042621,1), (3154505591,71843661810958,0), (3172024800,1847130042736871,0),
  (3172876391,1096442285859958,0), (3202642800,1169632764153746,1), (3214890000,1756178353283246,1), (3217951800,1902814750565621,0), (3246359591,907114279242208,0), (3263878800,1958499458394371,0),
  (3276977591,470917401250333,1), (3322904591,888552709965958,0), (3325114800,603504901228121,1), (3353522591,452355831974083,1), (3356584391,623122269315583,1), (3384140591,16158953982208,0),
  (3398598000,1978917184598246,1), (3401659800,2125553581880621,0), (3416968800,714874316885621,0), (3432277800,1448056303297496,1), (3475994591,851429571413458,1), (3491303591,1705261758120958,1),
  (3494365391,1876028195462458,0), (3536379000,2110056677621,1)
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

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (orbList_12_ok))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [1207, 10657, 76807, 95707, 112717, 114607, 131617, 141067, 150517, 159967, 169417, 178867, 197767, 199657, 209107, 216667, 245017, 246907] [
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,24,41),(19,34,38),(10,80,84),(17,14,15),(20,5,6),(15,35,36),(4,4,12),(6,52,58),(11,106,107),(12,105,106),(21,91,92),(22,72,73),(14,87,91),(13,95,103),(18,99,101),(23,195,197),(25,36,37),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,11,70),(19,81,123),(10,93,116),(17,10,18),(20,65,68),(15,70,81),(3,72,37),(5,20,61),(11,76,87),(12,15,22),(21,96,101),(22,74,76),(14,112,148),(13,88,129),(18,187,194),(23,53,82),(25,38,41),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,73,33),(19,2,136),(10,28,63),(17,132,44),(20,94,122),(15,87,57),(8,48,31),(7,6,58),(11,61,140),(12,50,128),(21,135,173),(22,85,113),(14,64,124),(13,27,83),(18,161,207),(23,177,74),(25,50,67),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,47,14),(19,107,14),(10,48,133),(17,123,51),(20,14,55),(15,78,63),(3,27,1),(5,39,14),(11,12,108),(12,38,134),(21,152,186),(22,88,123),(14,115,23),(13,11,132),(18,128,178),(23,169,107),(25,54,77),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,38,49),(19,54,23),(10,8,136),(17,0,86),(20,86,131),(16,46,50),(3,35,79),(5,54,22),(11,68,1),(12,16,121),(21,31,73),(22,165,19),(14,28,212),(13,215,179),(18,115,174),(23,81,57),(25,196,226),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,22,70),(19,64,39),(10,71,54),(17,113,60),(20,141,188),(15,66,71),(4,25,82),(6,18,78),(11,136,67),(12,28,140),(21,165,200),(22,91,132),(14,162,142),(13,213,186),(18,86,151),(23,162,148),(25,58,88),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,13,28),(19,10,46),(10,37,59),(17,140,96),(20,10,62),(16,34,62),(4,32,76),(6,39,86),(11,16,145),(12,0,127),(21,44,90),(22,169,28),(14,75,114),(13,194,12),(18,74,145),(23,75,97),(25,203,233),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,3,57),(19,60,132),(10,44,94),(17,134,99),(20,73,125),(16,97,141),(3,17,15),(5,7,3),(11,166,126),(12,75,37),(21,48,99),(22,171,35),(14,102,176),(13,181,37),(18,159,24),(23,202,233),(25,209,1),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,65,7),(19,114,71),(10,55,126),(17,131,103),(20,136,194),(16,21,69),(8,23,58),(7,9,38),(11,139,112),(12,166,132),(21,52,108),(22,173,37),(14,126,11),(13,173,58),(18,32,127),(23,67,138),(25,211,6),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,52,33),(19,16,12),(10,66,14),(17,127,106),(20,201,56),(16,79,9),(4,15,8),(6,75,67),(11,114,93),(12,62,44),(21,57,118),(22,175,42),(14,149,71),(13,164,81),(18,126,2),(23,199,24),(25,213,11),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,37,63),(19,68,94),(10,78,49),(17,122,111),(20,60,117),(16,7,80),(3,81,34),(5,43,71),(11,86,74),(12,151,137),(21,63,128),(22,177,46),(14,180,130),(13,155,104),(18,214,96),(23,60,172),(25,216,16),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,26,14),(19,122,36),(10,91,83),(17,118,114),(20,116,189),(16,68,17),(8,16,9),(7,35,24),(11,55,53),(12,51,48),(21,67,139),(22,178,50),(14,202,189),(13,143,131),(18,85,191),(23,193,49),(25,218,19),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,1,70),(19,74,59),(10,112,4),(17,109,124),(20,43,114),(16,53,29),(3,66,54),(5,73,53),(11,3,19),(12,39,53),(21,77,161),(22,181,58),(14,32,89),(13,119,182),(18,46,164),(23,190,89),(25,222,28),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,60,14),(19,84,76),(10,30,70),(17,79,94),(20,92,172),(15,72,55),(4,63,50),(6,37,26),(11,70,90),(12,54,69),(21,2,72),(22,109,176),(14,166,9),(13,116,189),(18,17,137),(23,10,178),(25,80,121),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,45,41),(19,137,15),(10,39,104),(17,76,98),(20,156,32),(15,20,15),(3,50,70),(5,1,33),(11,40,69),(12,142,168),(21,4,81),(22,111,180),(14,193,68),(13,109,216),(18,114,14),(23,136,52),(25,84,125),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,51,49),(19,33,82),(10,135,73),(17,101,133),(20,169,45),(16,40,38),(4,69,43),(6,57,33),(11,127,162),(12,29,59),(21,88,180),(22,185,71),(14,78,206),(13,100,14),(18,7,135),(23,184,130),(25,225,35),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,12,57),(19,40,49),(10,26,34),(17,90,145),(20,149,38),(16,88,125),(4,51,65),(6,6,14),(11,44,113),(12,94,162),(21,104,199),(22,3,86),(14,152,160),(13,74,84),(18,57,204),(23,39,44),(25,231,47),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,71,2),(19,51,65),(10,85,95),(17,61,112),(20,3,90),(15,4,31),(8,34,51),(7,33,47),(11,115,175),(12,113,1),(21,27,117),(22,117,11),(14,69,86),(13,73,87),(18,30,177),(23,120,135),(25,91,141),(24,0,30),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [265807, 311167, 348967, 388657, 396217, 398107, 405667, 471817, 492607, 511507, 537967, 539857, 566317, 575767, 594667, 596557, 613567, 641917] [
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,44,57),(19,5,90),(10,108,18),(17,53,121),(20,124,22),(15,88,39),(3,12,24),(5,69,83),(11,57,143),(12,98,6),(21,37,138),(22,119,24),(14,121,205),(13,57,139),(18,211,149),(23,112,168),(25,95,151),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,0,21),(19,106,62),(10,103,122),(17,66,21),(20,185,91),(16,111,89),(3,83,38),(5,45,74),(11,34,163),(12,143,85),(21,149,55),(22,13,122),(14,108,138),(13,13,40),(18,28,218),(23,155,37),(25,8,74),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,23,57),(19,19,113),(10,0,113),(17,47,37),(20,27,154),(16,81,110),(8,8,20),(7,61,15),(11,110,95),(12,114,97),(21,176,89),(22,20,143),(14,207,151),(13,196,135),(18,169,162),(23,144,106),(25,17,94),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,30,33),(19,87,32),(10,110,25),(17,5,24),(20,123,66),(15,74,38),(8,36,54),(7,34,49),(11,61,91),(12,101,128),(21,103,47),(22,142,84),(14,0,93),(13,153,21),(18,70,83),(23,206,7),(25,115,199),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,32,41),(19,130,100),(10,60,139),(17,29,55),(20,135,78),(16,116,66),(3,39,2),(5,55,25),(11,149,2),(12,172,24),(21,193,136),(22,29,162),(14,111,7),(13,144,43),(18,184,203),(23,2,62),(25,29,109),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,17,63),(19,140,120),(10,119,57),(17,2,27),(20,190,132),(15,22,82),(4,29,1),(6,21,83),(11,35,71),(12,12,40),(21,110,54),(22,144,90),(14,27,150),(13,142,45),(18,155,176),(23,73,152),(25,118,210),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,22,70),(19,35,39),(10,71,29),(17,26,60),(20,199,143),(16,41,1),(8,44,49),(7,51,54),(11,123,164),(12,70,116),(21,198,151),(22,32,167),(14,136,65),(13,133,65),(18,56,81),(23,128,212),(25,30,113),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,8,33),(19,101,53),(10,3,118),(17,1,85),(20,26,202),(16,63,104),(4,0,33),(6,24,54),(11,114,37),(12,119,44),(21,28,3),(22,40,15),(14,90,41),(13,67,20),(18,26,94),(23,224,204),(25,43,144),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,39,33),(19,67,93),(10,89,107),(17,108,67),(20,0,186),(15,67,24),(3,53,78),(5,6,41),(11,124,73),(12,122,66),(21,174,150),(22,156,141),(14,54,80),(13,46,72),(18,180,42),(23,43,56),(25,140,15),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,15,14),(19,25,121),(10,111,32),(17,100,72),(20,121,106),(15,58,34),(4,49,75),(6,74,12),(11,70,33),(12,109,69),(21,184,171),(22,159,152),(14,104,201),(13,30,118),(18,143,12),(23,38,96),(25,146,24),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,71,2),(19,21,65),(10,85,65),(17,119,112),(20,57,53),(16,82,71),(3,41,6),(5,58,26),(11,105,96),(12,164,155),(21,64,62),(22,51,48),(14,42,13),(13,2,198),(18,3,112),(23,83,200),(25,56,177),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,53,21),(19,31,80),(10,146,130),(17,88,84),(20,105,100),(15,0,89),(4,31,5),(6,23,85),(11,167,161),(12,3,174),(21,192,190),(22,163,161),(14,183,156),(13,1,203),(18,195,82),(23,167,23),(25,152,34),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,31,7),(19,28,29),(10,117,24),(17,107,126),(20,39,46),(16,132,20),(3,23,25),(5,9,11),(11,21,38),(12,49,68),(21,80,87),(22,53,62),(14,116,191),(13,197,47),(18,54,172),(23,205,121),(25,60,183),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,19,33),(19,78,119),(10,129,56),(17,104,130),(20,98,109),(16,55,94),(8,28,3),(7,11,42),(11,171,23),(12,135,167),(21,85,98),(22,55,68),(14,143,31),(13,185,70),(18,142,52),(23,71,16),(25,62,189),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,69,14),(19,37,141),(10,5,124),(17,97,139),(20,25,42),(16,42,103),(3,5,48),(5,46,77),(11,117,165),(12,123,171),(21,97,115),(22,59,77),(14,190,147),(13,165,115),(18,109,22),(23,64,40),(25,69,192),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,52,33),(19,45,12),(10,66,43),(17,69,106),(20,77,93),(15,61,16),(4,85,40),(6,4,49),(11,4,52),(12,139,13),(21,19,38),(22,175,5),(14,107,71),(13,164,122),(18,80,2),(23,150,129),(25,165,57),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,43,70),(19,139,18),(10,33,47),(17,87,148),(20,146,177),(16,28,112),(4,3,34),(6,25,56),(11,59,130),(12,110,175),(21,107,134),(22,64,87),(14,19,44),(13,147,172),(18,69,217),(23,55,77),(25,73,205),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,6,2),(19,148,129),(10,62,1),(17,77,9),(20,133,170),(16,73,60),(4,74,54),(6,62,40),(11,160,77),(12,4,92),(21,126,169),(22,69,102),(14,94,1),(13,110,26),(18,123,68),(23,187,6),(25,83,221),(24,0,70),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [672157, 679717, 708067, 709957, 726967, 755317, 774217, 785557, 795007, 802567, 840367, 868717, 925417, 936757, 944317, 963217, 1001017, 1038817] [
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,25,28),(19,17,110),(10,10,27),(17,36,142),(20,173,12),(15,30,43),(8,42,59),(7,36,53),(11,147,94),(12,83,33),(21,60,106),(22,0,43),(14,83,103),(13,85,99),(18,140,113),(23,126,11),(25,181,92),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,30,33),(19,57,32),(10,110,141),(17,63,24),(20,181,28),(16,48,78),(3,47,8),(5,59,30),(11,50,5),(12,154,102),(21,153,197),(22,75,125),(14,195,18),(13,76,120),(18,40,9),(23,179,65),(25,90,234),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,68,41),(19,66,143),(10,144,97),(17,50,34),(20,165,20),(16,99,27),(3,26,30),(5,10,12),(11,149,131),(12,41,24),(21,172,21),(22,81,138),(14,47,197),(13,50,205),(18,89,79),(23,33,235),(25,97,13),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,50,63),(19,75,13),(10,58,15),(17,20,8),(20,11,74),(15,10,54),(4,17,28),(6,59,70),(11,35,20),(12,58,40),(21,79,148),(22,6,61),(14,185,120),(13,48,208),(18,66,55),(23,109,72),(25,188,106),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,40,21),(19,24,20),(10,21,20),(17,42,41),(20,82,151),(16,83,37),(4,23,20),(6,81,77),(11,99,97),(12,32,31),(21,183,36),(22,83,149),(14,98,95),(13,32,31),(18,51,50),(23,29,27),(25,99,22),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,4,28),(19,30,131),(10,53,120),(17,32,54),(20,69,145),(16,133,121),(4,7,37),(6,27,60),(11,16,39),(12,96,127),(21,191,61),(22,89,160),(14,173,51),(13,4,96),(18,107,124),(23,154,208),(25,103,33),(24,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,54,7),(19,133,9),(10,76,42),(17,25,62),(20,195,75),(16,117,131),(8,12,24),(7,0,20),(11,139,7),(12,84,132),(21,201,78),(22,92,170),(14,218,170),(13,207,154),(18,65,92),(23,147,232),(25,107,39),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,23,57),(19,48,113),(10,0,143),(17,141,37),(20,102,198),(15,62,83),(8,56,47),(7,10,2),(11,0,54),(12,9,60),(21,125,11),(22,20,101),(14,159,151),(13,196,183),(18,131,162),(23,88,211),(25,202,134),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,10,7),(19,99,52),(10,13,35),(17,135,40),(20,171,61),(15,14,42),(4,53,81),(6,76,17),(11,151,36),(12,87,157),(21,132,20),(22,23,110),(14,188,209),(13,184,211),(18,0,41),(23,216,101),(25,207,142),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,15,14),(19,142,121),(10,111,147),(17,13,72),(20,180,71),(16,30,75),(8,0,43),(7,25,7),(11,55,132),(12,158,48),(21,12,105),(22,97,186),(14,73,127),(13,176,9),(18,121,158),(23,14,171),(25,111,51),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,38,49),(19,54,23),(10,8,136),(17,0,86),(20,23,131),(16,0,100),(4,41,6),(6,45,7),(11,127,58),(12,130,59),(21,31,146),(22,104,19),(14,177,145),(13,134,101),(18,39,110),(23,0,228),(25,122,66),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,3,57),(19,60,132),(10,44,94),(17,134,99),(20,7,125),(16,49,44),(4,26,24),(6,82,80),(11,44,9),(12,23,162),(21,48,179),(22,112,35),(14,29,99),(13,105,180),(18,87,170),(23,116,161),(25,128,85),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,1,70),(19,74,59),(10,112,4),(17,109,124),(20,179,114),(16,10,72),(4,80,62),(6,64,44),(11,59,78),(12,163,175),(21,77,18),(22,120,58),(14,181,14),(13,52,106),(18,190,90),(23,99,9),(25,138,104),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,45,41),(19,137,15),(10,39,104),(17,76,98),(20,87,32),(15,84,45),(4,57,86),(6,79,20),(11,106,128),(12,76,106),(21,4,158),(22,44,180),(14,118,214),(13,41,136),(18,38,160),(23,42,222),(25,0,201),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,51,49),(19,33,82),(10,135,73),(17,101,133),(20,96,45),(16,135,84),(8,2,46),(7,27,8),(11,11,41),(12,149,5),(21,88,35),(22,124,71),(14,4,132),(13,34,157),(18,148,63),(23,93,36),(25,145,110),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,25,28),(19,135,110),(10,10,142),(17,95,142),(20,21,178),(16,119,95),(3,51,18),(5,60,36),(11,134,10),(12,133,10),(21,100,51),(22,128,80),(14,55,33),(13,15,212),(18,118,37),(23,87,69),(25,149,119),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,50,63),(19,47,13),(10,58,132),(17,78,8),(20,67,34),(16,91,114),(8,35,10),(7,14,48),(11,24,116),(12,107,21),(21,123,86),(22,133,99),(14,154,46),(13,200,86),(18,36,198),(23,76,145),(25,158,132),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,0,21),(19,106,62),(10,103,122),(17,66,21),(20,112,91),(16,64,140),(4,13,46),(6,30,65),(11,99,42),(12,77,31),(21,149,124),(22,140,122),(14,37,61),(13,156,187),(18,173,144),(23,61,210),(25,168,155),(24,0,112),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [1069057, 1076617, 1133317, 1142767, 1161667, 1191907, 1199467, 1208917, 1239157, 1275067, 1286407, 1305307, 1331767, 1333657, 1341217, 1388467, 1390357, 1397917] [
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,18,49),(19,124,42),(10,51,145),(17,23,6),(20,150,142),(15,19,1),(8,60,53),(7,12,5),(11,81,56),(12,169,146),(21,76,70),(22,67,57),(14,24,161),(13,121,44),(18,201,186),(23,12,217),(25,32,27),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,23,57),(19,19,113),(10,0,113),(17,47,37),(20,159,154),(16,36,16),(3,63,84),(5,31,51),(11,166,152),(12,52,37),(21,176,167),(22,147,143),(14,133,77),(13,112,64),(18,100,88),(23,48,25),(25,178,174),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,22,70),(19,35,39),(10,71,29),(17,26,60),(20,128,143),(16,136,47),(3,33,40),(5,13,21),(11,3,43),(12,19,53),(21,198,9),(22,153,167),(14,60,211),(13,60,217),(18,200,8),(23,35,133),(25,184,191),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,9,21),(19,83,125),(10,82,61),(17,22,65),(20,193,8),(16,57,123),(8,39,13),(7,16,52),(11,154,26),(12,95,150),(21,0,17),(22,154,174),(14,85,52),(13,54,17),(18,75,108),(23,170,20),(25,187,193),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,61,2),(19,41,1),(10,105,127),(17,16,71),(20,110,137),(16,43,134),(3,16,59),(5,47,2),(11,105,170),(12,81,155),(21,10,33),(22,158,184),(14,137,172),(13,36,66),(18,34,77),(23,163,46),(25,190,208),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,4,28),(19,58,131),(10,53,2),(17,120,54),(20,147,191),(15,6,92),(4,77,73),(6,43,41),(11,88,6),(12,173,88),(21,156,189),(22,89,127),(14,128,51),(13,4,148),(18,59,124),(23,98,47),(25,55,82),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,8,33),(19,101,53),(10,3,118),(17,1,85),(20,158,202),(16,14,13),(8,15,33),(7,3,23),(11,171,101),(12,56,167),(21,28,69),(22,164,15),(14,15,187),(13,218,167),(18,171,19),(23,151,119),(25,195,224),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,72,63),(19,4,138),(10,16,6),(17,146,89),(20,17,64),(16,76,87),(4,83,68),(6,66,47),(11,146,82),(12,144,73),(21,34,75),(22,166,21),(14,40,25),(13,209,195),(18,47,122),(23,21,15),(25,198,228),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,15,14),(19,25,121),(10,111,32),(17,100,72),(20,59,106),(15,33,59),(8,50,7),(7,39,59),(11,129,98),(12,46,18),(21,184,26),(22,97,152),(14,34,127),(13,176,51),(18,73,158),(23,213,19),(25,64,100),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,59,28),(19,72,3),(10,96,101),(17,115,117),(20,49,115),(16,102,54),(3,36,46),(5,16,24),(11,134,137),(12,8,10),(21,71,144),(22,179,52),(14,210,216),(13,137,145),(18,18,133),(23,131,4),(25,220,23),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,27,2),(19,134,108),(10,23,52),(17,81,91),(20,167,36),(15,51,37),(3,9,64),(5,28,81),(11,173,8),(12,103,118),(21,203,68),(22,108,172),(14,153,203),(13,123,175),(18,84,199),(23,66,221),(25,78,117),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,3,57),(19,89,132),(10,44,121),(17,73,99),(20,83,168),(15,44,41),(4,11,60),(6,9,63),(11,118,148),(12,90,125),(21,8,84),(22,112,183),(14,204,99),(13,105,6),(18,45,170),(23,59,8),(25,87,127),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,58,41),(19,86,77),(10,19,11),(17,92,143),(20,15,103),(16,58,85),(3,82,74),(5,80,72),(11,149,28),(12,147,24),(21,102,196),(22,2,82),(14,144,134),(13,79,71),(18,125,48),(23,105,103),(25,230,46),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,37,63),(19,96,94),(10,78,77),(17,64,111),(20,72,161),(15,75,3),(4,79,78),(6,46,42),(11,35,100),(12,165,40),(21,24,113),(22,115,8),(14,58,57),(13,78,75),(18,97,21),(23,189,188),(25,89,136),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,43,70),(19,139,18),(10,33,47),(17,87,148),(20,79,177),(16,120,22),(8,17,38),(7,4,26),(11,123,13),(12,47,116),(21,107,1),(22,4,87),(14,164,194),(13,69,90),(18,212,141),(23,227,234),(25,232,48),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,56,57),(19,103,6),(10,87,72),(17,70,17),(20,192,95),(16,15,115),(3,58,29),(5,65,44),(11,166,103),(12,104,37),(21,137,43),(22,10,114),(14,67,48),(13,24,3),(18,6,182),(23,92,207),(25,5,68),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,36,2),(19,115,26),(10,148,137),(17,39,136),(20,40,148),(15,48,23),(4,45,27),(6,28,8),(11,51,168),(12,124,55),(21,53,178),(22,126,39),(14,208,192),(13,22,10),(18,197,157),(23,176,31),(25,101,167),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,42,7),(19,7,91),(10,99,106),(17,68,19),(20,48,164),(16,77,51),(8,55,5),(7,56,1),(11,139,83),(12,14,132),(21,145,50),(22,12,118),(14,96,106),(13,16,28),(18,95,61),(23,218,95),(25,7,72),(24,0,35),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [1399807, 1407367, 1473517, 1501867, 1503757, 1532107, 1549117, 1568017, 1579357, 1596367, 1598257, 1605817, 1654957, 1662517, 1700317, 1711657, 1719217, 1730557] [
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,25,28),(19,17,110),(10,10,27),(17,36,142),(20,99,12),(15,90,73),(3,32,56),(5,78,18),(11,25,150),(12,26,152),(21,60,185),(22,128,43),(14,10,33),(13,15,33),(18,71,37),(23,34,182),(25,102,172),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,30,33),(19,57,32),(10,110,141),(17,63,24),(20,107,28),(16,2,127),(4,52,18),(6,48,16),(11,114,62),(12,91,44),(21,153,59),(22,14,125),(14,119,163),(13,8,53),(18,185,154),(23,84,231),(25,10,79),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,16,2),(19,126,44),(10,41,88),(17,35,49),(20,140,80),(16,23,92),(3,0,77),(5,82,76),(11,105,119),(12,136,155),(21,187,122),(22,26,155),(14,72,141),(13,159,7),(18,156,168),(23,198,226),(25,26,105),(24,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,54,7),(19,133,9),(10,76,42),(17,25,62),(20,126,75),(16,70,39),(3,68,13),(5,35,57),(11,21,63),(12,27,68),(21,201,157),(22,34,170),(14,146,97),(13,126,77),(18,210,16),(23,51,160),(25,31,114),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,34,28),(19,145,27),(10,138,109),(17,144,33),(20,182,129),(15,85,60),(4,67,14),(6,84,31),(11,88,133),(12,42,88),(21,119,66),(22,145,96),(14,63,20),(13,124,82),(18,183,215),(23,140,230),(25,124,217),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,73,33),(19,2,136),(10,28,63),(17,132,44),(20,166,122),(15,26,32),(4,48,30),(6,32,11),(11,4,80),(12,112,13),(21,135,95),(22,151,113),(14,140,198),(13,93,158),(18,15,62),(23,1,166),(25,130,227),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,66,70),(19,95,146),(10,134,67),(17,7,80),(20,33,1),(16,105,137),(4,55,22),(6,51,19),(11,59,155),(12,79,175),(21,22,195),(22,38,7),(14,50,174),(13,80,206),(18,4,60),(23,180,114),(25,40,133),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,38,49),(19,54,23),(10,8,136),(17,0,86),(20,155,131),(16,93,6),(8,45,18),(7,18,55),(11,11,121),(12,67,5),(21,31,7),(22,41,19),(14,101,66),(13,62,35),(18,181,31),(23,173,153),(25,45,147),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,9,21),(19,118,125),(10,82,90),(17,110,65),(20,70,47),(15,49,93),(8,21,32),(7,28,37),(11,46,169),(12,170,111),(21,170,143),(22,154,137),(14,43,52),(13,54,61),(18,25,108),(23,110,118),(25,137,12),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,3,57),(19,60,132),(10,44,94),(17,134,99),(20,139,125),(16,3,90),(8,27,26),(7,43,41),(11,110,64),(12,141,97),(21,48,32),(22,45,35),(14,179,26),(13,38,102),(18,13,102),(23,30,68),(25,49,160),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,61,2),(19,70,1),(10,105,9),(17,102,71),(20,196,183),(15,40,7),(3,80,3),(5,63,68),(11,173,135),(12,159,118),(21,181,166),(22,158,148),(14,92,172),(13,36,107),(18,208,77),(23,104,156),(25,143,20),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,65,7),(19,114,71),(10,55,126),(17,131,103),(20,2,194),(16,65,26),(4,19,61),(6,34,73),(11,79,47),(12,43,17),(21,52,41),(22,47,37),(14,200,84),(13,25,128),(18,111,196),(23,158,220),(25,52,164),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,60,14),(19,84,76),(10,30,70),(17,79,94),(20,163,172),(15,11,29),(3,55,42),(5,48,42),(11,12,27),(12,117,134),(21,2,6),(22,168,176),(14,21,82),(13,201,42),(18,93,213),(23,90,3),(25,157,44),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,64,21),(19,128,147),(10,123,40),(17,105,128),(20,176,184),(16,25,56),(4,72,10),(6,15,38),(11,99,122),(12,7,31),(21,83,94),(22,54,65),(14,129,217),(13,191,59),(18,206,119),(23,143,58),(25,61,186),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,12,57),(19,40,49),(10,26,34),(17,90,145),(20,13,38),(16,139,74),(3,45,57),(5,19,29),(11,166,48),(12,160,37),(21,104,133),(22,63,86),(14,6,17),(13,150,160),(18,134,58),(23,134,139),(25,71,200),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,59,28),(19,102,3),(10,96,128),(17,57,117),(20,130,157),(15,76,46),(3,19,71),(5,32,5),(11,25,102),(12,72,152),(21,29,58),(22,179,17),(14,169,216),(13,137,192),(18,193,133),(23,70,102),(25,173,65),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,62,33),(19,144,73),(10,46,100),(17,83,3),(20,138,174),(16,122,86),(4,39,44),(6,0,5),(11,114,15),(12,145,44),(21,116,155),(22,66,95),(14,56,135),(13,127,214),(18,91,29),(23,127,175),(25,76,215),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,31,7),(19,56,29),(10,117,50),(17,48,126),(20,54,84),(15,64,53),(4,16,70),(6,13,68),(11,151,60),(12,61,157),(21,42,74),(22,182,27),(14,215,117),(13,113,18),(18,153,105),(23,63,141),(25,176,75),(24,0,69),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [1738117, 1777807, 1785367, 1794817, 1853407, 1862857, 1870417, 1881757, 1898767, 1900657, 1910107, 1917667, 1927117, 1929007, 1936567, 1955467, 1985707, 2032957] [
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,35,14),(19,98,97),(10,69,22),(17,75,11),(20,63,97),(16,106,98),(8,30,29),(7,45,44),(11,55,157),(12,131,48),(21,129,177),(22,70,107),(14,105,35),(13,108,39),(18,53,5),(23,117,203),(25,86,223),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,43,70),(19,22,18),(10,33,75),(17,30,148),(20,162,9),(15,91,25),(8,6,4),(7,17,13),(11,17,153),(12,120,74),(21,65,121),(22,4,49),(14,123,194),(13,69,141),(18,167,141),(23,186,94),(25,182,98),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,48,2),(19,63,85),(10,125,45),(17,56,28),(20,175,24),(16,4,52),(3,73,20),(5,38,62),(11,105,66),(12,11,155),(21,162,5),(22,78,131),(14,8,109),(13,63,163),(18,67,44),(23,223,164),(25,93,4),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,34,28),(19,117,27),(10,138,79),(17,52,33),(20,31,85),(16,67,128),(8,11,61),(7,31,19),(11,75,49),(12,89,63),(21,168,16),(22,79,135),(14,38,165),(13,56,188),(18,152,138),(23,100,45),(25,96,9),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,17,63),(19,140,120),(10,119,57),(17,2,27),(20,52,132),(15,52,50),(3,21,76),(5,34,8),(11,156,14),(12,64,99),(21,110,194),(22,16,90),(14,100,3),(13,0,114),(18,11,33),(23,165,225),(25,194,129),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,5,14),(19,43,55),(10,131,92),(17,147,31),(20,113,200),(15,2,9),(8,25,40),(7,30,40),(11,129,172),(12,153,18),(21,114,202),(22,18,94),(14,125,62),(13,210,146),(18,106,132),(23,28,125),(25,197,131),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,9,21),(19,83,125),(10,82,61),(17,22,65),(20,120,8),(16,11,31),(3,28,69),(5,52,15),(11,34,89),(12,36,85),(21,0,82),(22,93,174),(14,12,199),(13,204,166),(18,1,27),(23,78,191),(25,108,42),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,55,70),(19,0,79),(10,7,12),(17,138,38),(20,37,127),(15,86,17),(3,85,10),(5,66,75),(11,76,138),(12,138,22),(21,127,15),(22,22,105),(14,178,184),(13,190,199),(18,64,103),(23,26,159),(25,204,139),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,46,28),(19,92,88),(10,115,17),(17,12,74),(20,104,4),(16,59,113),(3,7,4),(5,0,79),(11,134,31),(12,108,10),(21,14,112),(22,98,1),(14,88,155),(13,170,19),(18,49,98),(23,201,108),(25,112,53),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,29,49),(19,104,105),(10,36,81),(17,129,45),(20,160,58),(15,77,21),(4,87,2),(6,50,53),(11,22,104),(12,126,25),(21,141,30),(22,25,116),(14,2,79),(13,169,23),(18,23,76),(23,22,194),(25,212,150),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,16,2),(19,8,44),(10,41,114),(17,125,49),(20,19,118),(15,27,69),(3,67,31),(5,17,56),(11,173,84),(12,30,118),(21,147,40),(22,26,121),(14,30,141),(13,159,49),(18,120,168),(23,146,80),(25,214,154),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,20,7),(19,50,116),(10,140,86),(17,4,82),(20,30,134),(16,45,126),(4,9,84),(6,72,61),(11,79,174),(12,93,17),(21,25,131),(22,100,9),(14,139,53),(13,152,68),(18,10,72),(23,196,149),(25,116,59),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,8,33),(19,101,53),(10,3,118),(17,1,85),(20,89,202),(16,107,61),(3,75,22),(5,40,64),(11,50,158),(12,2,102),(21,28,142),(22,103,15),(14,158,113),(13,140,89),(18,104,166),(23,54,32),(25,120,63),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,67,57),(19,112,69),(10,64,38),(17,116,58),(20,144,51),(15,18,79),(4,71,21),(6,87,36),(11,118,45),(12,20,125),(21,160,56),(22,30,130),(14,76,39),(13,138,91),(18,78,139),(23,142,113),(25,219,162),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,72,63),(19,4,138),(10,16,6),(17,146,89),(20,153,64),(16,32,138),(8,14,1),(7,32,21),(11,24,142),(12,78,21),(21,34,154),(22,106,21),(14,186,175),(13,130,111),(18,192,43),(23,192,183),(25,123,70),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,45,41),(19,109,15),(10,39,74),(17,137,98),(20,76,197),(16,18,8),(3,61,43),(5,67,49),(11,149,109),(12,65,24),(21,46,175),(22,111,33),(14,16,68),(13,109,168),(18,150,14),(23,185,214),(25,126,81),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,66,70),(19,127,146),(10,134,98),(17,93,80),(20,111,41),(15,80,8),(4,36,59),(6,69,1),(11,136,120),(12,156,140),(21,188,111),(22,38,157),(14,5,174),(13,80,29),(18,175,60),(23,124,219),(25,229,185),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,3,57),(19,89,132),(10,44,121),(17,73,99),(20,18,168),(15,13,68),(8,19,57),(7,57,29),(11,0,29),(12,34,60),(21,8,164),(22,45,183),(14,131,26),(13,38,151),(18,189,102),(23,229,181),(25,2,206),(24,0,102),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_6 : checkRows orbitTable [2097217, 2099107, 2108557, 2116117, 2125567, 2127457, 2135017, 2144467, 2163367, 2182267] [
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,6,2),(19,148,129),(10,62,1),(17,77,9),(20,203,170),(16,124,12),(3,62,49),(5,70,50),(11,105,18),(12,57,155),(21,126,93),(22,134,102),(14,167,74),(13,193,92),(18,188,136),(23,18,85),(25,159,135),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,64,21),(19,11,147),(10,123,68),(17,46,128),(20,50,16),(15,28,47),(4,58,42),(6,35,22),(11,167,85),(12,71,174),(21,45,13),(22,54,31),(14,81,217),(13,191,97),(18,165,119),(23,86,174),(25,18,235),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,51,49),(19,61,82),(10,135,102),(17,43,133),(20,108,81),(15,65,5),(3,44,65),(5,84,27),(11,141,65),(12,161,82),(21,49,23),(22,56,36),(14,110,59),(13,178,125),(18,35,209),(23,215,50),(25,21,3),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,56,57),(19,103,6),(10,87,72),(17,70,17),(20,119,95),(16,109,24),(4,66,35),(6,55,29),(11,44,159),(12,45,162),(21,137,109),(22,136,114),(14,213,196),(13,171,149),(18,146,116),(23,13,123),(25,163,148),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,42,7),(19,7,91),(10,99,106),(17,68,19),(20,187,164),(16,33,101),(3,52,60),(5,23,37),(11,21,144),(12,129,68),(21,145,120),(22,139,118),(14,22,36),(13,162,174),(18,20,205),(23,137,17),(25,166,153),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,25,28),(19,17,110),(10,10,27),(17,36,142),(20,35,12),(15,56,12),(4,38,64),(6,71,3),(11,88,30),(12,148,88),(21,60,39),(22,60,43),(14,157,182),(13,161,177),(18,216,179),(23,209,91),(25,25,14),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,30,33),(19,57,32),(10,110,141),(17,63,24),(20,44,28),(16,96,35),(8,52,22),(7,22,60),(11,171,125),(12,35,167),(21,153,130),(22,142,125),(14,45,93),(13,153,202),(18,117,83),(23,5,157),(25,169,156),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,17,63),(19,111,120),(10,119,31),(17,59,27),(20,101,88),(16,19,108),(4,47,56),(6,2,10),(11,146,111),(12,115,73),(21,159,140),(22,144,129),(14,70,150),(13,142,5),(18,202,176),(23,132,41),(25,171,161),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,68,41),(19,66,143),(10,144,97),(17,50,34),(20,29,20),(16,5,118),(8,37,41),(7,46,50),(11,92,72),(12,100,80),(21,172,163),(22,146,138),(14,122,49),(13,117,55),(18,163,147),(23,122,79),(25,175,170),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,40,21),(19,24,20),(10,21,20),(17,42,41),(20,152,151),(16,130,129),(3,14,11),(5,4,85),(11,34,32),(12,86,85),(21,183,182),(22,150,149),(14,171,168),(13,98,94),(18,130,129),(23,115,111),(25,180,179),(24,0,118),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (checkRows_sound orbitTable_ok rowChunk_6))))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 :=
  A249609OrbitProof.all_rows
