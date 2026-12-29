import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- 列22の二進長除法で余りの周期を共有し、176行の商の二進桁和の偶数性を確かめる (27周期)。 -/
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
private def orb3 : Orbit := (359286283125, 909773341, [
  (171191,42482384018,0), (681491,269252687393,0), (850500,266874943966,0), (2382491,306581132393,1), (3402000,346197889591,0), (3572100,40104640591,1),
  (4083491,343909577393,0), (5273100,212748698716,0), (5783400,13041517966,0), (5784491,21951739268,0), (6804000,332199722716,0), (6974100,26106473716,1),
  (7825691,210460386518,0), (8335991,77944406768,1), (8505000,145557497716,1), (9355500,52236385216,1), (10035900,265008521716,0), (10376100,12108306841,1),
  (10717391,58346973143,0), (11227691,285117276518,1), (11737991,152601296768,0), (12077100,184752364966,0), (12078191,303781499018,0), (12588491,171265519268,0),
  (12757500,38238218341,0), (12927600,91431252466,0), (12928691,322445721518,0), (13268891,114339640643,0), (14289491,208593964268,1), (15989400,330333300466,0),
  (16329600,77433085591,1), (16670891,188996530643,0), (16840991,264586631768,1), (17180100,343398256216,0), (17181191,56480550893,1), (17690400,143691075466,0),
  (18030600,250077143716,0), (18031691,75144773393,1), (18541991,301915076768,1), (18881100,156756031216,0), (19222391,244989198143,0), (19732691,112473218393,1),
  (20242991,339243521768,0), (20412000,276207055216,1), (21262500,182885942716,1), (21432600,236078976841,1), (21942900,36371796091,0), (21943991,17285683643,0),
  (22624391,319646088143,0), (22794491,35949906143,1), (23133600,49436751841,1), (23134691,187130108393,1), (23643900,209015854216,0), (23814000,262208888341,0),
  (23984100,315401922466,0), (24495491,73278351143,0), (24664500,168887775841,0), (25175891,16352472518,0), (25686191,243122775893,0), (26365500,341531833966,0),
  (27386100,301403755591,0), (27896400,101696574841,0), (28577891,91009362518,0), (28747991,166599463643,1), (29087100,114761530591,0), (29937600,21440418091,0),
  (30448991,203927908643,0), (30618000,234212554591,0), (31639691,14486050268,1), (32149991,241256353643,0), (34190100,273407421841,1), (34531391,221658920018,0),
  (34701491,297249021143,1), (35551991,315913243643,1), (35891100,86765196841,1), (36402491,334577466143,1), (36741600,352730367466,1), (37593191,145135607768,0),
  (38103491,12619628018,0), (38272500,112895108341,0), (39293100,72767029966,0), (39803400,232346132341,1), (40484891,352308477518,1), (40994100,245411088091,0),
  (41504400,45703907341,1), (41505491,87276518018,1), (41674500,98896941466,0), (41844600,152089975591,1), (42355991,105940740518,0), (42525000,5575828966,0),
  (42696191,257120942768,0), (43546691,275785165268,0), (44056991,143269185518,1), (45246600,138091808716,1), (45756900,297670911091,0), (46438391,123671751893,0),
  (46608491,199261853018,0), (46947600,310735866841,1), (46948691,350442055268,0), (47457900,111028686091,1), (47458991,217926075518,0), (47798100,217414754341,0),
  (48648600,124093641841,0), (48649691,28484217143,0), (48989891,179664419393,1), (50010491,273918743018,1), (51711491,311247188018,0), (52050600,110095474966,0),
  (52391891,254321309393,1), (52901100,16774362466,0), (53581500,229546498966,1), (53751600,282739533091,1), (54262991,7953572393,0), (54602100,189418420591,0),
  (54943391,310313976893,0), (56133000,308869444591,0), (56983500,215548332091,1), (57153600,268741366216,0), (57663900,69034185466,1), (57664991,82610462393,1),
  (58515491,101274684893,1), (58855691,252454887143,0), (59365991,119938907393,1), (59705100,348064311841,0), (59706191,271119109643,0), (60216491,138603129893,1),
  (60555600,254743199341,1), (60556691,289783332143,0), (60896891,81677251268,1), (62086500,14907940216,1), (63107100,334066144966,0), (63617400,134358964216,1),
  (63618491,213260019893,0), (63957600,240745032466,1), (64468991,231924242393,0), (64808100,147423919966,1), (64809191,23818161518,1), (65318400,307003022341,1),
  (65319491,250588464893,0), (65488500,909773341,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 1723944763, [
  (1091,287362855949,1), (850500,109043224138,0), (1530900,266755904263,0), (1531991,191242110074,0), (1701000,216362503513,0), (2382491,97920997574,1),
  (2551500,323681782888,0), (3061800,172501580638,0), (3402000,71714779138,1), (3403091,273364689074,0), (4252500,179034058513,1), (4762800,27853856263,0),
  (4932900,336746738638,1), (4933991,177243943199,1), (5103000,286353337888,0), (5274191,355487268074,1), (5954591,352687634699,0), (7314300,349811694388,0),
  (7484400,299418293638,1), (7485491,256566888824,0), (7825691,75523930574,1), (8335991,163245776324,1), (8506091,72724297199,1), (9355500,104377168513,1),
  (10036991,335889834449,1), (10207091,245368355324,1), (10377191,154846876199,1), (10886400,10122844888,1), (11736900,117442124263,1), (11737991,149247609449,0),
  (11907000,67048723513,0), (11908091,58726130324,1), (14459591,138049075949,0), (14968800,237826359388,1), (15139991,135249442574,0), (15310091,44727963449,0),
  (16160591,310693134074,1), (16330691,220171654949,1), (17181191,126850542449,0), (17520300,200497914388,0), (17690400,150104513638,1), (17861591,124050909074,1),
  (18541991,121251275699,0), (19732691,206173488074,0), (20242991,293895333824,0), (20412000,62382667888,0), (20413091,203373854699,1), (20922300,270488748763,0),
  (21263591,110052742199,0), (21942900,327414627388,0), (21943991,107253108824,1), (22113000,277021226638,0), (22114091,16731629699,0), (22284191,285496433699,0),
  (22793400,75447623638,1), (23643900,182766903013,0), (23644991,279897166949,1), (24495491,186576054449,1), (25174800,88512579388,1), (25344900,38119178638,0),
  (26365500,95045057263,0), (27217091,175377520949,0), (27897491,172577887574,0), (28237691,350821212449,1), (28747991,79256775074,0), (29088191,257500099949,1),
  (29427300,265822693138,1), (29597400,215429292388,1), (29768591,254700466574,0), (30618000,272355171013,0), (31128300,121174968763,0), (31639691,336823045574,1),
  (32149991,65258608199,0), (32490191,243501933074,1), (33169500,235026726013,1), (34020000,342346005388,1), (34021091,147381187199,0), (34700400,140772402388,1),
  (35380800,298485082513,1), (35721000,197698281013,0), (36402491,317225611949,0), (36571500,305017560388,1), (37081800,153837358138,1), (37251900,103443957388,1),
  (37252991,223904499449,1), (37593191,42861541199,1), (38953991,37262274449,1), (39124091,306027078449,1), (39803400,66115512388,0), (39974591,212705965949,1),
  (40144691,122184486824,1), (40653900,173434791763,1), (40654991,209906332574,0), (41334300,331147471888,0), (41674500,230360670388,0), (42355991,23264107574,1),
  (43375500,85712946013,0), (44907491,102587053199,1), (45076500,300351504763,1), (45077591,12065574074,0), (45757991,9265940699,0), (45927000,48384501013,0),
  (45928091,278030744699,1), (46607400,206097181138,1), (46777500,155703780388,0), (47457900,313416460513,0), (48478500,11056056013,1), (48988800,219162136888,0),
  (49158900,168768736138,0), (49159991,354554056949,0), (50010491,261232944449,1), (50179500,225694614763,0), (50180591,170711465324,1), (50860991,167911831949,0),
  (51030000,333013894138,0), (51031091,77390352824,0), (51710400,131440291138,1), (51711491,74590719449,1), (51880500,81046890388,1), (51881591,343355523449,1),
  (52390800,289152971263,0), (52560900,238759570513,1), (52561991,340555890074,0), (52731000,188366169763,0), (52902191,159512931824,0), (53241300,37185967513,1),
  (53411400,346078849888,0), (54262991,153913665074,1), (55112400,201431125513,0), (55113491,60592552574,0), (55282500,151037724763,0), (55453691,238835877449,1),
  (55963991,326557723199,0), (56643300,107176801888,0), (56814491,233236610699,0), (56983500,6390000388,0), (57663900,164102680513,1), (57664991,139915498199,0),
  (57835091,49394019074,1), (58005191,318158823074,0), (58514400,271421959888,1), (59194800,69848356888,0), (59365991,312559556324,1), (59535000,328347838513,0),
  (59536091,222038077199,1), (60385500,76380834763,0), (61065900,234093514888,0), (61236000,183700114138,1), (62086500,291019393513,1), (62257691,210839543699,1),
  (62596800,139839191263,1), (63787500,146371669138,0), (63788591,114718797824,0), (63958691,24197318699,0), (64467900,304084349263,1), (64809191,290162489324,1),
  (65148300,102510746263,1), (65488500,1723944763,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 2154054841, [
  (850500,268119225466,1), (1020600,321312259591,1), (1701000,174798112966,0), (1871100,227991147091,0), (2042291,188685460268,0), (2551500,81477000466,1),
  (2721600,134670034591,0), (3232991,358529885018,0), (3402000,347442171091,1), (3742200,94541956216,0), (3743291,226013905268,0), (5103000,160799946091,1),
  (5784491,55236269393,0), (5953500,67478833591,1), (5954591,130826370518,0), (6293700,173864901841,1), (6804000,333444004216,1), (6805091,149490593018,1),
  (7654500,240122891716,1), (8335991,111228936893,1), (8505000,146801779216,0), (8675100,199994813341,1), (8845200,253187847466,1), (9696791,356663462768,0),
  (10036991,148557381893,1), (10206000,319445837341,1), (10376100,13352588341,1), (10547291,16041402143,1), (10887491,167221604393,1), (11057591,242811705518,0),
  (11397791,34705624643,1), (11737991,185885826893,0), (12758591,280140150518,0), (13097700,145868568091,1), (13949291,90698292143,1), (14628600,265319592091,0),
  (14798700,318512626216,1), (15649200,225191513716,0), (16329600,78677367091,0), (17691491,316535384393,0), (17860500,198128391091,1), (18541991,335199606893,0),
  (18711000,104807278591,0), (18712091,51503424893,0), (19392491,353863829393,0), (19562591,70167647393,0), (19731600,64679200216,0), (19902791,221347849643,0),
  (20242991,13241768768,1), (21262500,184130224216,0), (21602700,290516292466,0), (22283100,144002145841,0), (22964591,144824537393,0), (23304791,296004739643,0),
  (23644991,87898658768,0), (23814000,263453169841,1), (24154200,10552954966,1), (24664500,170132057341,0), (24665591,182152982393,1), (24834600,223325091466,0),
  (25345991,125227103768,1), (25516091,200817204893,1), (25856291,351997407143,0), (26365500,342776115466,0), (26535600,36682866466,1), (26705700,89875900591,0),
  (27557291,30039569018,1), (27897491,181219771268,0), (28066500,156133890466,1), (28236600,209326924591,0), (28407791,48703791518,1), (30788100,288649870216,0),
  (31299491,255876661268,0), (31468500,142135723591,1), (31638600,195328757716,0), (31809791,123360681518,1), (32489100,102007645216,1), (32659200,155200679341,1),
  (33509700,61879566841,0), (33510791,160689126518,0), (33850991,311869328768,0), (34190100,274651703341,0), (34361291,179353349018,1), (34870500,128137556716,1),
  (35722091,65501591768,0), (36061200,141202512466,0), (36402491,8575713143,0), (36571500,300781614841,1), (36741600,353974648966,0), (37423091,102830036768,1),
  (37592100,260653536466,0), (37763291,254010239018,1), (38272500,114139389841,0), (38442600,167332423966,0), (38612700,220525458091,1), (38953991,64568380643,0),
  (39464291,291338684018,0), (39973500,286783447966,1), (40824000,193462335466,1), (41675591,196151149268,1), (42526091,214815371768,0), (43206491,157889493143,1),
  (43376591,233479594268,1), (43545600,325978315216,1), (44056991,176553715643,1), (44226000,179464168591,0), (44566200,285850236841,1), (44907491,195217938143,0),
  (45076500,86143056091,0), (45416700,192529124341,1), (45417791,62701958393,0), (46097100,46014977716,1), (46268291,81366180893,0), (47118791,100030403393,1),
  (47968200,271852069966,1), (48309491,269874828143,1), (48478500,72144889216,0), (48818700,178530957466,1), (49159991,288539050643,1), (49330091,4842868643,1),
  (49670291,156023070893,0), (50010491,307203273143,0), (50349600,297981981466,0), (51711491,344531718143,1), (52221791,212015738393,1), (52731000,324111892966,1),
  (53412491,22573880018,0), (53581500,230790780466,1), (53582591,98163981143,0), (53921700,337176848716,1), (54262991,41238102518,0), (55282500,44148555466,0),
  (55283591,135492426143,0), (55452600,97341589591,1), (55623791,286672628393,1), (55963991,78566547518,0), (56303100,4020477091,0), (56473200,57213511216,1),
  (56814491,97230770018,1), (56983500,216792613591,0), (57324791,324001073393,1), (58175291,342665295893,1), (58515491,134559215018,0), (58684500,30150388591,0),
  (59365991,153223437518,1), (59536091,228813538643,1), (61236000,109473334216,1), (61237091,266141983643,1), (61406100,162666368341,0), (61577291,58035902768,0),
  (61917491,209216105018,1), (62086500,16152221716,0), (62256600,69345255841,1), (62767991,227880327518,1), (63618491,246544550018,1), (64468991,265208772518,1),
  (64979291,132692792768,0), (65488500,2154054841,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 3901437388, [
  (341291,254389396199,0), (680400,161614117513,0), (1701000,218539996138,0), (1872191,158268650324,1), (2381400,16966393138,1), (2551500,325859275513,0),
  (2721600,275465874763,1), (2722691,64947537824,0), (2892791,333712341824,0), (3403091,62147904449,0), (3572100,23498871013,1), (4082400,231604951888,1),
  (5444291,53749004324,1), (6294791,319714174949,1), (6633900,194276506888,1), (7484400,301595786263,1), (7825691,223593429074,1), (8334900,49628782513,0),
  (8505000,358521664888,0), (8846291,39750837449,0), (9356591,127472683199,1), (9696791,305716008074,1), (10035900,264267341263,0), (10206000,213873940513,0),
  (10547291,212394895574,0), (10886400,12300337513,1), (11057591,300116741324,0), (11227691,209595262199,1), (12078191,116274149699,1), (13437900,334258175638,0),
  (13608000,283864774888,0), (14288400,82291171888,1), (14628600,340790653513,1), (14629691,195597095324,0), (14799791,105075616199,1), (15479100,88823649763,1),
  (16500791,277719674324,1), (16839900,44962726888,0), (17011091,6155236949,1), (18031691,181598928449,0), (18201791,91077449324,0), (18540900,259601285638,1),
  (19391400,7634281888,1), (19561500,316527164263,1), (19732691,354242986574,0), (20582100,14166759763,1), (20583191,260921874074,1), (21263591,258122240699,0),
  (21603791,77079282449,1), (21942900,329592120013,1), (22793400,77625116263,0), (23304791,249723340574,1), (23985191,246923707199,1), (24155291,156402228074,1),
  (24494400,292263675013,1), (25344900,40296671263,1), (26365500,97222549888,0), (27217091,323447019449,0), (27386100,154148428513,1), (27557291,142404061199,1),
  (28407791,49082948699,1), (28746900,110287505638,1), (28918091,136804794449,1), (29258291,315048119324,1), (30108791,221727006824,0), (31298400,72959060638,1),
  (31468500,22565659888,0), (31639691,125606260949,0), (32148900,180278340013,0), (32489100,79491538513,1), (32490191,32285148449,1), (32660291,301049952449,0),
  (33170591,29485515074,0), (33339600,186810817888,0), (34361291,114407727449,0), (34700400,142949895013,0), (34871591,202129573199,0), (35041691,111608094074,1),
  (35211791,21086614949,0), (35721000,199875773638,0), (35892191,18286981574,0), (36401400,357588453763,0), (37251900,105621450013,1), (37422000,55228049263,1),
  (37593191,190931039699,0), (38442600,112153927888,0), (38613791,7088448074,0), (39124091,94810293824,1), (40314791,179732506199,1), (41165291,86411393699,1),
  (41674500,232538163013,0), (41845691,83611760324,0), (43375500,87890438638,1), (44055900,245603118763,0), (44226000,195209718013,1), (44396100,144816317263,1),
  (45246600,252135596638,0), (45417791,338378397449,0), (45756900,100955394388,0), (46607400,208274673763,0), (47118791,151736172449,1), (47969291,58415059949,1),
  (48308400,63626949388,0), (49158900,170946228763,1), (49500191,321580597199,0), (50179500,227872107388,0), (50520791,137738005574,1), (51031091,225459851324,0),
  (51880500,83224383013,0), (52221791,310382063699,1), (52560900,240937063138,0), (52732091,38817626324,1), (52902191,307582430324,1), (53072291,217060951199,0),
  (53752691,214261317824,1), (55962900,310927897513,0), (56303100,210141096013,0), (56474291,203062784324,0), (56984591,290784630074,1), (57153600,317460375388,1),
  (57834000,115886772388,1), (58175291,16420559324,0), (58514400,273599452513,1), (58685591,104142405074,1), (59025791,282385729949,0), (59535000,330525331138,1),
  (59876291,189064617449,0), (60215400,128951728138,1), (61065900,236271007513,1), (61916400,343590286888,0), (62086500,293196886138,1), (62256600,242803485388,1),
  (63278291,175066450574,1), (63617400,198942562513,0), (63787500,148549161763,1), (64128791,81745338074,1), (64467900,306261841888,0), (64809191,78945704699,0),
  (64979291,347710508699,0), (65488500,3901437388,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (359286283125, 6078930013, [
  (171191,133694090699,0), (850500,113398209388,1), (1872191,306338148824,1), (2892791,122495557199,1), (3742200,334569246013,0), (3913391,297939248699,1),
  (5614391,111297023699,1), (6124691,199018869449,1), (7824600,202986477388,1), (8846291,187820335949,1), (11907000,71403708763,0), (12757500,178722988138,0),
  (13779191,77701423199,1), (14799791,253145114699,1), (17521391,241946581199,1), (18711000,211385377513,0), (20752200,325237134763,1), (21602700,73270131013,1),
  (23474891,307271359949,0), (29767500,169390876888,0), (29938691,101031701324,1), (30618000,276710156263,0), (31638600,333636034888,0), (32659200,31275630388,1),
  (33680891,265276859324,0), (35381891,78634634324,0), (37592100,7012141138,0), (38613791,155157946574,0), (39634391,330601638074,1), (41335391,143959413074,0),
  (41674500,234715655638,0), (41845691,231681258824,0), (43545600,39674530513,1), (43546691,45039033824,1), (44566200,96600409138,1), (45587891,36640133699,0),
  (47288891,209284191824,0), (47799191,297006037574,1), (49500191,110363812574,0), (50519700,129262798513,0), (50520791,285807504074,1), (51370200,236582077888,1),
  (53752691,3044533199,0), (54432000,48073430638,0), (55452600,104999309263,0), (56473200,161925187888,0), (56474291,351132282824,1), (59535000,332702823763,0),
  (60385500,80735820013,0), (61406100,137661698638,1), (62426700,194587577263,0), (63277200,301906856638,1), (63448391,232614469949,1), (65488500,6078930013,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (359286283125, 9930814216, [
  (2721600,142446793966,1), (4253591,211704668018,0), (7655591,286361558018,0), (9695700,167643494341,1), (10207091,342354225518,1), (11907000,140580371716,0),
  (13608000,313224429841,1), (14628600,273096351466,0), (15139991,19463176268,0), (15649200,232968273091,0), (17350200,46326048091,0), (17691491,75455843768,0),
  (17860500,205905150466,1), (19562591,188374389893,0), (20582100,338421130216,0), (21093491,150112733768,1), (21603791,17596754018,1), (22114091,244367057393,1),
  (23644991,206105401268,0), (25515000,84587704216,1), (26535600,44459625841,1), (27046991,280762291268,0), (27557291,148246311518,1), (28067591,15730331768,1),
  (29257200,176975605591,1), (31469591,90387221768,1), (33510791,278895869018,1), (35210700,242300384341,0), (35551991,108118233143,1), (37423091,221036779268,0),
  (39974591,277029446768,1), (41674500,107917982341,1), (44907491,313424680643,0), (45416700,200305883716,0), (45417791,180908700893,0), (47117700,13663658716,1),
  (47458991,10131065018,0), (50349600,305758740841,0), (51370200,265630662466,0), (51371291,311558258393,0), (53071200,78988437466,0), (53581500,238567539841,0),
  (55282500,51925314841,0), (56814491,215437512518,1), (57323700,330955441216,1), (59024700,144313216216,0), (59535000,303892318591,1), (61236000,117250093591,1),
  (61237091,25062443018,0), (62256600,77122015216,0), (62767991,346087070018,0), (63278291,213571090268,1), (63788591,81055110518,1), (65488500,9930814216,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (1058696914275, 11977377119, [
  (22680,66974619419,0), (57791,320059441237,1), (68040,176969104019,0), (90720,231966346319,1), (113400,286963588619,1), (136080,341960830919,0),
  (158760,396958073219,0), (181440,451955315519,1), (216551,31323919162,1), (226800,561949800119,0), (249480,616947042419,1), (272160,671944284719,0),
  (294840,726941527019,1), (317520,781938769319,1), (340200,836936011619,0), (362880,891933253919,0), (375311,801285311362,1), (385560,946930496219,1),
  (408240,1001927738519,0), (430920,1056924980819,1), (453600,53225308844,0), (476280,108222551144,1), (498960,163219793444,0), (521640,218217035744,0),
  (534071,512549789287,0), (544320,273214278044,1), (567000,328211520344,0), (589680,383208762644,1), (612360,438206004944,1), (635040,493203247244,0),
  (657720,548200489544,0), (680400,603197731844,1), (692831,223814267212,1), (703080,658194974144,0), (725760,713192216444,0), (748440,768189458744,0),
  (771120,823186701044,1), (793800,878183943344,0), (816480,933181185644,1), (839160,988178427944,1), (851591,993775659412,0), (861840,1043175670244,1),
  (884520,39475998269,1), (907200,94473240569,0), (929880,149470482869,0), (952560,204467725169,0), (975240,259464967469,0), (997920,314462209769,1),
  (1010351,705040137337,0), (1020600,369459452069,0), (1043280,424456694369,1), (1065960,479453936669,0), (1088640,534451178969,1), (1111320,589448421269,0),
  (1134000,644445663569,0), (1156680,699442905869,0), (1169111,416304615262,0), (1179360,754440148169,1), (1202040,809437390469,0), (1224720,864434632769,1),
  (1247400,919431875069,1), (1270080,974429117369,1), (1292760,1029426359669,0), (1315440,25726687694,1), (1327871,127569093187,1), (1338120,80723929994,1),
  (1360800,135721172294,0), (1383480,190718414594,1), (1406160,245715656894,0), (1428840,300712899194,0), (1451520,355710141494,1), (1474200,410707383794,0),
  (1486631,897530485387,1), (1496880,465704626094,1), (1519560,520701868394,0), (1542240,575699110694,0), (1587600,685693595294,1), (1610280,740690837594,1),
  (1632960,795688079894,0), (1645391,608794963312,1), (1655640,850685322194,1), (1678320,905682564494,1), (1701000,960679806794,1), (1723680,1015677049094,1),
  (1746360,11977377119,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (1077858849375, 4441863574, [
  (1361891,529771102277,1), (1872191,51033795152,0), (2382491,650155337402,0), (2551500,116427198574,0), (3913391,291802265402,1), (4933991,412186500527,0),
  (5103000,228412533574,1), (7485491,174217663652,0), (7654500,340397868574,0), (9526691,414986133902,1), (10206000,452383203574,0), (11567891,655754604152,1),
  (12588491,776138839277,0), (12757500,564368538574,1), (14119391,417785767277,0), (15139991,538170002402,0), (15309000,676353873574,0), (16670891,179816930402,1),
  (17860500,788339208574,0), (19222391,1019706942902,0), (19732691,540969635777,1), (20412000,900324543574,1), (21773891,781738106027,0), (22963500,1012309878574,1),
  (25345991,664153504277,1), (27387191,904921974527,1), (27897491,426184667402,0), (28066500,158421699199,0), (29428391,67831595402,1), (29938691,666953137652,0),
  (30618000,270407034199,0), (31979891,907721607902,1), (32490191,428984300777,1), (33000491,1028105843027,1), (33169500,382392369199,1), (34531391,669752771027,0),
  (35041691,191015463902,1), (35551991,790137006152,0), (35721000,494377704199,0), (37082891,431783934152,0), (38103491,552168169277,0), (38272500,606363039199,0),
  (39634391,193815097277,0), (40654991,314199332402,0), (40824000,718348374199,1), (43206491,76230495527,0), (43375500,830333709199,0), (45247691,316998965777,1),
  (45757991,916120508027,1), (45927000,942319044199,1), (48309491,678151671152,0), (48478500,1054304379199,0), (49840391,319798599152,1), (50860991,440182834277,1),
  (51030000,88430864824,1), (52391891,81829762277,0), (52902191,680951304527,1), (53581500,200416199824,0), (54943391,921719774777,0), (55453691,442982467652,0),
  (56133000,312401534824,0), (58005191,205013630777,0), (58684500,424386869824,0), (61236000,536372204824,1), (63108191,806934806402,1), (63618491,328197499277,0),
  (63787500,648357539824,0), (65659691,568965969527,0), (66339000,760342874824,1), (67700891,809734439777,1), (68721491,930118674902,1), (68890500,872328209824,0),
  (70252391,571765602902,1), (70762691,93028295777,0), (71442000,984313544824,0), (72803891,333796766027,0), (73824491,454181001152,1), (73993500,18440030449,1),
  (75355391,95827929152,1), (75865691,694949471402,0), (76545000,130425365449,0), (77906891,935717941652,0), (79096500,242410700449,1), (80968691,219011797652,1),
  (81648000,354396035449,1), (84030491,580164503027,1), (84199500,466381370449,0), (86581991,342195666152,0), (86751000,578366705449,0), (88112891,1061701443527,1),
  (88623191,582964136402,0), (89133491,104226829277,0), (89302500,690352040449,0), (90664391,823732606652,1), (91174691,344995299527,1), (91854000,802337375449,1),
  (93215891,585763769777,1), (94405500,914322710449,0), (95767391,347794932902,1), (96787991,468179168027,0), (96957000,1026308045449,0), (99339491,230210331152,0),
  (99508500,60434531074,1), (100870391,949716108527,0), (101380691,470978801402,1), (101890991,1070100343652,0), (102060000,172419866074,1), (103421891,711747271652,1),
  (103932191,233009964527,1), (104442491,832131506777,1), (104611500,284405201074,1), (105973391,473778434777,1), (106483691,1072899977027,0), (106993991,594162669902,1),
  (107163000,396390536074,0), (108524891,235809597902,1), (109035191,834931140152,0), (109545491,356193833027,1), (109714500,508375871074,0), (111076391,1075699610402,0),
  (111586691,596962303277,1), (112096991,118224996152,1), (112266000,620361206074,0), (113627891,837730773527,1), (114817500,732346541074,1), (116689691,121024629527,1),
  (117199991,720146171777,0), (117369000,844331876074,1), (118730891,361793099777,0), (119241191,960914642027,1), (119751491,482177334902,1), (119920500,956317211074,0),
  (122302991,244208498027,0), (122472000,1068302546074,0), (123833891,963714275402,0), (124854491,6239661152,0), (125023500,102429031699,0), (127405991,846129673652,1),
  (127575000,214414366699,1), (128936891,487776601652,0), (129447191,9039294527,0), (129957491,608160836777,0), (130126500,326399701699,1), (132508991,370191999902,0),
  (132678000,438385036699,1), (134550191,610960470152,0), (135060491,132223163027,0), (135229500,550370371699,1), (136591391,851728940402,1), (137101691,372991633277,1),
  (137611991,972113175527,0), (137781000,662355706699,1), (139142891,613760103527,1), (139653191,135022796402,1), (140163491,734144338652,1), (140332500,774341041699,1),
  (142204691,974912808902,0), (142884000,886326376699,1), (144245891,137822429777,0), (144756191,736943972027,0), (145266491,258206664902,0), (145435500,998311711699,1),
  (146797391,977712442277,1), (147307691,498975135152,0), (147987000,32438197324,1), (149348891,739743605402,1), (150369491,860127840527,1), (150538500,144423532324,0),
  (152410691,23037461402,1), (152920991,622159003652,1), (153090000,256408867324,1), (154451891,263805931652,0), (154962191,862927473902,0), (155641500,368394202324,1),
  (157003391,25837094777,0), (158023991,146221329902,0), (159554891,865727107277,0), (160065191,386989800152,0), (160744500,592364872324,1), (163126991,748142505527,0),
  (163296000,704350207324,1), (164657891,389789433527,1), (165168191,988910975777,1), (165678491,510173668652,1), (165847500,816335542324,1), (168229991,272204831777,0),
  (170271191,512973302027,1), (170950500,1040306212324,0), (172312391,753741772277,0), (172822691,275004465152,1), (173502000,74432697949,1), (174863891,515772935402,1),
  (176053500,186418032949,0), (177415391,277804098527,1), (178435991,398188333652,0), (178605000,298403367949,1), (179966891,39835261652,0), (181156500,410388702949,1),
  (182518391,879725274152,1), (183028691,400987967027,1), (183538991,1000109509277,1), (183708000,522374037949,1), (185069891,641756437277,1), (186090491,762140672402,1),
  (186259500,634359372949,1), (188131691,1002909142652,1), (188811000,746344707949,0), (190172891,165818763527,1), (190683191,764940305777,1), (191362500,858330042949,1),
  (192724391,1005708776027,0), (193234691,526971468902,1), (193744991,48234161777,1), (193914000,970315377949,0), (195275891,767739939152,1), (195786191,289002632027,0),
  (196465500,4441863574,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (3233576548125, 4617051154, [
  (2551500,2090343915529,1), (4592700,1172064168529,1), (5613300,712924295029,1), (6975191,2716138157867,1), (7144200,24214484779,1), (9695700,2109941349154,1),
  (10547291,148874352992,0), (15819300,2588678656279,0), (17350200,1899968846029,1), (20922300,292979288779,1), (21263591,2147812582742,1), (22453200,2837846026654,1),
  (25515000,1460426406154,0), (28407791,246861521117,1), (32659200,1480023839779,0), (35210700,332174156029,0), (38782800,1958761146904,0), (39124091,2245799750867,1),
  (40824000,1040481399904,1), (42696191,2912112494117,1), (43885800,2896638327529,1), (47968200,1060078833529,1), (53581500,1768386077404,1), (56133000,620536393654,1),
  (56984591,2343786918992,0), (58174200,2935833194779,0), (60556691,3010099662242,1), (64128791,442835857367,0), (69400800,1118871134404,1), (70931700,430161324154,1),
  (71952300,3204597998779,0), (73993500,2286318251779,0), (74845091,2441774087117,1), (78417191,3108086830367,1), (78586200,220188821029,1), (79096500,3224195432404,1),
  (81989291,540823025492,1), (82158300,1846775811904,0), (86240700,10216317904,0), (88792200,2095943182279,1), (92705591,2539761255242,1), (94405500,2804250426154,1),
  (96277691,3206073998492,0), (97467300,1426830805654,1), (99849791,638810193617,1), (102060000,2594277923029,0), (102570300,2364707986279,1), (105121800,1216858302529,1),
  (110566091,2637748423367,1), (114138191,70484618492,0), (116858700,2403902853529,0), (117710291,736797361742,1), (122982300,2882640160654,0), (127575000,816510729904,0),
  (128426591,2735735591492,1), (129616200,3131807531029,1), (132678000,1754387910529,0), (135229500,606538226779,0), (135570791,834784529867,1), (135739800,376968290029,0),
  (139822200,1773985344154,0), (142373700,626135660404,1), (142884000,396565723654,1), (143394300,166995786904,0), (145945800,2252722651279,1), (146287091,2833722759617,1),
  (149859191,266458954742,0), (150538500,186593220529,0), (155131200,1354040337904,0), (156151800,894900464404,1), (163296000,914497898029,0), (164147591,2931709927742,0),
  (166357800,2770654825654,0), (167719691,364446122867,1), (171291791,1030758866117,1), (174012300,2560682322529,1), (175543200,1871972512279,1), (176563800,1412832638779,0),
  (178094700,724122828529,1), (181156500,2580279756154,1), (181666800,2350709819404,1), (182008091,3029697095867,0), (183197700,1662000009154,0), (185749200,514150325404,0),
  (186259500,284580388654,0), (189152291,1128746034242,1), (199527300,782915129404,0), (199868591,3127684263992,0), (201568500,3098211930529,1), (203440691,560420459117,1),
  (204120000,1950362246779,1), (204630300,1720792310029,1), (207012791,1226733202367,0), (208712700,3117809364154,1), (209223000,2888239427404,0), (217729091,3225671432117,1),
  (221301191,658407627242,1), (221470200,612137493529,1), (227593800,1090874800654,1), (229124700,402164990404,1), (231676200,2487891854779,0), (235248300,880902297529,1),
  (235589591,90082052117,0), (239330700,2277919351654,1), (242392500,900499731154,1), (242733791,1422707538617,1), (246985200,2067946848529,1), (250557300,460957291279,1),
  (253450091,188069220242,1), (255150000,1628404408654,1), (257022191,854381963492,0), (260594291,1520694706742,1), (267907500,2356309086154,1), (272500200,290179655404,1),
  (273520800,3064616330029,0), (274882691,952369131617,0), (277603200,1228056836029,0), (278454791,1618681874867,1), (288319500,2874241260529,0), (288829800,2644671323779,1),
  (289171091,384043556492,1), (292743191,1050356299742,0), (293422500,578541893029,1), (296315291,1716669042992,0), (303628500,2454296254279,0), (306690300,1076876633779,0),
  (307031591,482030724617,1), (310603691,1148343467867,1), (314175791,1814656211117,0), (315875700,178194320404,1), (316386000,3182200931779,1), (316896300,2952630995029,1),
  (320978700,1116071501029,0), (324892091,580017892742,0), (327102300,1594808808154,1), (328464191,1246330635992,1), (328633200,906098997904,1), (331184700,2991825862279,0),
  (332036291,1912643379242,1), (336287700,696126494779,1), (337308300,236986621279,1), (341901000,1404433738654,0), (342752591,678005060867,0), (343942200,486153991654,0),
  (346324691,1344317804117,0), (346493700,2571880856029,0), (347004000,2342310919279,0), (349896791,2010630547367,0), (354148200,2361908352904,1), (360613091,775992228992,0),
  (364185191,1442304972242,0), (364864500,774516229279,1), (367757291,2108617715492,1), (369457200,1941963346654,1), (369967500,1712393409904,0), (374560200,2879840527279,0),
  (375070500,2650270590529,1), (378473591,873979397117,0), (379663200,584141159779,1), (382045691,1540292140367,1), (382214700,2669868024154,1), (385617791,2206604883617,1),
  (388338300,3148605331279,0), (390889800,2000755647529,1), (392420700,1312045837279,0), (393441300,852905963779,1), (396334091,971966565242,1), (397523700,2249923017904,1),
  (399906191,1638279308492,0), (400075200,1102073334154,1), (403478291,2304592051742,0), (403647300,2728660325029,1), (407729700,892100831029,0), (414194591,1069953733367,0),
  (415894500,452558391154,0), (417766691,1736266476617,1), (418446000,2538285255529,1), (421338791,2402579219867,1), (423549000,242585888029,1), (424059300,13015951279,0),
  (426610800,2098742815654,0), (428652000,1180463068654,1), (433244700,2347910186029,0), (435627191,1834253644742,1), (439199291,2500566387992,1), (444471300,530948125654,1),
  (447022800,2616674990029,1), (449064000,1698395243029,0), (449915591,1265928069617,0), (451105200,780115496029,1), (453656700,2865842360404,0), (454167000,2636272423654,0),
  (456718500,1488422739904,1), (457059791,2598553556117,0), (457228800,1258852803154,1), (461311200,2655869857279,0), (463862700,1508020173529,1), (464373000,1278450236779,0),
  (464883300,1048880300029,1), (467434800,3134607164404,0), (467776091,1363915237742,1), (471348191,2030227980992,1), (472027500,1068477733654,0), (472537800,838907796904,1),
  (476620200,2235924851029,1), (480192300,628935293779,0), (485636591,1461902405867,1), (487846800,418962790654,1), (489208691,2128215149117,1), (492780791,2794527892367,1),
  (497032200,2753857025404,0), (498052800,2294717151904,1), (499583700,1606007341654,0), (500604300,1146867468154,1), (503155800,3232594332529,0), (503497091,1559889573992,0),
  (504686700,2543884522279,0), (507069191,2226202317242,1), (507238200,1396034838529,1), (507748500,1166464901779,0), (510300000,18615218029,0), (510641291,2892515060492,1),
  (510810300,3022621829404,0), (514892700,1186062335404,0), (517954500,3042219263029,0), (518464800,2812649326279,1), (521357591,1657876742117,0), (523057500,746519895529,0),
  (524929691,2324189485367,0), (525609000,2832246759904,1), (530201700,766117329154,1), (531222300,306977455654,1), (535815000,1474424573029,1), (538366500,326574889279,0),
  (540407700,2641871690404,0), (541428300,2182731816904,1), (542790191,2422176653492,0), (542959200,1494022006654,0), (545510700,346172322904,0), (546362291,3088489396742,1),
  (549082800,1972759313779,1), (550613700,1284049503529,0), (553165200,136199819779,1), (557078591,1853851078367,0), (560650691,2520163821617,0), (561330000,2930233928029,1),
  (564222791,3186476564867,1), (564391800,1552814307529,0), (568474200,2949831361654,1), (571025700,1801981677904,0), (572046300,1342841804404,0), (574597800,194992120654,0),
  (574939091,1951838246492,1), (576639000,2510288921779,0), (578511191,2618150989742,1), (579700800,1132869301279,1), (582083291,50887184867,0), (583783200,2529886355404,1),
  (584293500,2300316418654,1), (584803800,2070746481904,1), (589396500,4617051154,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (3233576548125, 8693289046, [
  (341291,1568121370358,0), (6464891,3113518993358,1), (7144200,1556890545421,1), (9016391,523858121483,1), (10547291,910207527233,0), (12588491,1425340068233,1),
  (14288400,3105087801796,1), (15139991,2069255744483,0), (17860500,2262398155921,1), (22794491,767426225108,1), (23304791,896209360358,1), (24325391,1153775630858,1),
  (25004700,577018864171,1), (32148900,2125216120546,0), (35721000,1282526474671,1), (36062291,882211193483,0), (38103491,1397343734483,0), (38613791,1526126869733,1),
  (42865200,2830723731046,0), (45757991,95514215108,0), (46268291,224297350358,1), (49840391,1125779297108,1), (50009400,1145344439296,1), (53412491,2027261243858,1),
  (53581500,302654793421,0), (53922791,2156044379108,1), (54943391,2413610649608,0), (56474291,2799960055358,1), (60725700,1850852049796,1), (61066991,725431724483,0),
  (61577291,854214859733,1), (63618491,1369347400733,0), (66169991,2013263076983,1), (67700891,2399612482733,1), (67869900,165472758046,0), (68721491,2657178753233,1),
  (71442000,2556359660296,0), (75355391,1097782963358,0), (76375991,1355349233858,1), (76886291,1484132369108,0), (78586200,870980368546,0), (84030491,53519714483,1),
  (85730400,2419177624921,1), (92195291,2114049878483,0), (96446700,3124685235421,0), (100870391,1069786629608,0), (102401291,1456136035358,0), (103421891,1713702305858,0),
  (103590900,1439305943671,0), (107163000,596616297796,1), (107504291,2743967387858,0), (108524891,3001533658358,1), (110055791,154306515983,0), (113627891,1055788462733,0),
  (114307200,2144813554171,1), (114648491,1313354733233,0), (116179391,1699704138983,1), (119751491,2601186085733,1), (120261791,2729969220983,1), (125023500,2850321164671,1),
  (130467791,2072055377858,0), (132167700,1164941872921,0), (139311900,2713139129296,1), (143225291,2058057210983,0), (145776791,2701972887233,1), (150028200,185070191671,0),
  (152920991,1271360232608,0), (153431291,1400143367858,1), (157003391,2301625314608,0), (157172400,1733267448046,1), (160575491,3203107261358,1), (160744500,890577802171,0),
  (163637291,742229524733,0), (167888700,2438775058546,1), (169760891,2287627147733,1), (173332991,3189109094483,1), (175032900,753395766796,0), (178605000,3144282669046,0),
  (178946291,1372147034108,0), (184049291,2659978386608,0), (185069891,2917544657108,0), (190172891,971799461483,0), (192893400,3007100633671,0), (193744991,1873281408233,1),
  (196465500,2164410987796,1), (196806791,2645980219733,1), (198847991,3161112760733,0), (199358291,56319347858,0), (203609700,479031696046,1), (207012791,1988066376608,1),
  (209564291,2631982052858,1), (210753900,2027228952421,1), (214156991,557453721983,0), (214326000,1184539306546,0), (215687891,943803127733,1), (220790891,2231634480233,1),
  (221470200,2732736562921,1), (221811491,2489200750733,0), (223342391,2875550156483,1), (224873291,28323014108,0), (226914491,543455555108,0), (227424791,672238690358,1),
  (228614400,1047357271171,1), (238651391,271891117733,0), (239330700,1752864881671,0), (243754391,1559722470233,0), (246474900,67485589921,0), (247326491,2461204416983,0),
  (252939791,644242356608,1), (257191200,772993200421,1), (260594291,2575989385358,0), (261614891,2833555655858,1), (264335400,2321190456796,0), (267738491,1145376730733,1),
  (267907500,1478500810921,0), (270800291,1918075542233,1), (275051700,3026698067296,1), (276923891,229896617108,1), (277944491,487462887608,1), (281006291,1260161699108,0),
  (285768000,498629129671,0), (289681391,215898450233,0), (290701991,473464720733,0), (292232891,859814126483,1), (292912200,2046826386046,1), (297335891,2147645478983,0),
  (298356491,2405211749483,1), (300056400,361447094296,1), (303628500,2752333996546,1), (306521291,1232165365358,1), (310772700,1066954704796,1), (311113991,2391213582608,0),
  (314175791,3163912394108,0), (316727291,574251522233,1), (317916900,2615151961171,1), (321489000,1772462315296,0), (321830291,1862082874733,0), (327953891,173903949608,0),
  (328633200,87083023546,0), (328974491,431470220108,0), (329484791,560253355358,1), (330505391,817819625858,0), (332036291,1204169031608,0), (334077491,1719301572608,0),
  (335608391,2105650978358,1), (335777400,1635280279921,0), (336628991,2363217248858,0), (339349500,792590634046,0), (345814391,1447737135233,0), (353637900,655408598671,1),
  (354489491,403473886358,0), (359592491,1691305238858,1), (364354200,1360916209171,0), (364695491,2979136591358,1), (367246991,389475719483,1), (367757291,518258854733,1),
  (370308791,1162174530983,0), (371329391,1419740801483,1), (371498400,2909113465546,0), (374901491,2321222748233,0), (375070500,2066423819671,0), (375411791,2450005883483,0),
  (376432391,2707572153983,0), (377963291,3093921559733,0), (381535391,761826958358,0), (382214700,381044527921,0), (383066291,1148176364108,0), (388169291,2436007716608,0),
  (389189891,2693573987108,0), (392931000,1086552138421,0), (396844391,1391744467733,0), (397864991,1649310738233,0), (398375291,1778093873483,0), (399395891,2035660143983,0),
  (400075200,2634749394796,1), (404498891,89914948358,0), (407219400,949370103046,0), (408070991,991396895108,1), (410791500,106680457171,1), (411132791,1764095706608,1),
  (413684291,2408011382858,0), (417935700,1654877713546,0), (418276991,333483051983,1), (421338791,1106181863483,1), (423890291,1750097539733,0), (425079900,3203074969921,0),
  (428652000,2360385324046,1), (430013891,61918614608,0), (435116891,1349749967108,0), (435796200,675006032296,1), (436647791,1736099372858,0), (441240491,2895147590108,0),
  (441750791,3023930725358,0), (442771391,47920447733,0), (446512500,1380513642796,1), (451956791,2366016882233,0), (452977391,2623583152733,1), (458080391,677837957108,0),
  (460800900,1243331607421,1), (461652491,1579319903858,0), (464373000,400641961546,1), (467265791,2995934391608,1), (471517200,1948839217921,0), (471858491,921406060733,0),
  (474409991,1565321736983,0), (475940891,1951671142733,1), (477471791,2338020548483,0), (478492391,2595586818983,1), (478661400,263459926171,1), (482233500,2654346828421,1),
  (482574791,392275352858,1), (489377700,968967536671,1), (492270491,2839154922608,1), (492780791,2967938057858,1), (495332291,378277185983,1), (496521900,2517164793046,0),
  (500094000,1674475147171,0), (505027991,2825156755733,1), (505538291,2953939890983,1), (506558891,3211506161483,0), (514382400,1537293111796,1), (515233991,2167242912608,1),
  (517954500,694603465921,0), (520336991,221497716983,1), (525098700,2242800722296,0), (525439991,1509329069483,0), (529522391,2539594151483,1), (531053291,2925943557233,0),
  (532073891,3183509827733,0), (532242900,557421430546,0), (535815000,2948308332796,1), (536156291,980198361608,0), (537176891,1237764632108,1), (542959200,1262929041046,0),
  (543300491,2783162255108,1), (543810791,2911945390358,0), (544831391,3169511660858,0), (545851991,193501383233,0), (546362291,322284518483,1), (548403491,837417059483,1),
  (550103400,2811126297421,1), (550954991,1481332735733,1), (553675500,1968436651546,1), (554016791,2254031547233,1), (557588891,3155513493983,1), (558609491,179503216358,1),
  (559119791,308286351608,0), (560140391,565852622108,0), (565243391,1853683974608,0), (566263991,2111250245108,0), (567963900,1831254616171,1), (571536000,988564970296,0),
  (571877291,294288184733,0), (573918491,809420725733,0), (574428791,938203860983,0), (578680200,2536762226671,0), (579021491,2097252078233,1), (581572991,2741167754483,0),
  (585824400,851382934921,0), (589227491,1439338235108,0), (589396500,8693289046,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (14012165041875, 6479435903, [
  (171191,9701688297544,0), (681491,9010178853919,1), (850500,10439779813403,1), (3232991,5552631635794,0), (3402000,13715350862153,0), (4763891,3478103304919,0),
  (4933991,3247600157044,1), (5784491,2095084417669,1), (6124691,1634078121919,1), (6464891,1173071826169,0), (6804000,13412057246528,1), (7654500,9833192582153,0),
  (8165891,12880205389294,0), (8505000,6254327917778,0), (8676191,12188695945669,0), (9355500,2675463253403,0), (10377191,9883664466919,0), (11056500,9529898966528,1),
  (11737991,8039639283919,1), (12588491,6887123544544,1), (12757500,2372169637778,1), (13268891,5965110953044,1), (13438991,5734607805169,0), (13608000,12805470015278,1),
  (14458500,9226605350903,1), (14629691,4121085770044,0), (15820391,2507563734919,0), (15990491,2277060587044,1), (16159500,2068876022153,0), (16670891,1355047995544,0),
  (17010000,12502176399653,0), (17860500,8923311735278,0), (18031691,13523187854419,0), (18711000,5344447070903,0), (20923391,9604634340544,1), (21262500,8620018119653,1),
  (21943991,8221615453294,1), (22624391,7299602861794,0), (22794491,7069099713919,1), (23814000,11895589168403,0), (24325391,4994571383044,0), (24664500,8316724504028,0),
  (25515000,4737859839653,0), (26026391,2689539904294,1), (26196491,2459036756419,1), (27727391,384508425544,0), (28747991,13013654580169,0), (28917000,4434566224028,1),
  (29088191,12552648284419,1), (29598491,11861138840794,1), (30278891,10939126249294,1), (30618000,11289001937153,0), (30789191,10247616805669,1), (31129391,9786610509919,1),
  (32490191,7942585326919,0), (33680891,6329063291794,0), (34020000,10985708321528,1), (34870500,7406843657153,0), (35892191,3332522369419,0), (36232391,2871516073669,1),
  (36571500,249114328403,0), (37422000,10682414705903,0), (38953991,13195630749544,1), (39123000,3524685377153,1), (39804491,12043115010169,1), (40484891,11121102418669,0),
  (41674500,6800256425903,1), (41845691,9277077235669,1), (42525000,3221391761528,1), (43036391,7663555200544,0), (43375500,13654692139028,0), (44226000,10075827474653,1),
  (44397191,5819530017544,1), (45076500,6496962810278,0), (45587891,4206007982419,0), (46098191,3514498538794,1), (46608491,2822989095169,0), (46777500,13351398523403,0),
  (48309491,517957616419,0), (48649691,56951320669,0), (48989891,13608110066794,1), (49329000,2614804530278,0), (49500191,12916600623169,0), (51030000,9469240243403,1),
  (51880500,5890375579028,1), (52391891,8998047109294,1), (52731000,2311510914653,0), (53581500,12744811292153,1), (53752691,7154021926294,0), (54092891,6693015630544,0),
  (54262991,6462512482669,0), (54432000,9165946627778,1), (55282500,5587081963403,0), (56133000,2008217299028,0), (56983500,12441517676528,0), (59535000,1704923683403,1),
  (59706191,13098576792544,1), (60896891,11485054757419,1), (61407191,10793545313794,1), (61747391,10332539018044,1), (62086500,4980494732153,1), (62937000,1401630067778,1),
  (63958691,7335998095669,1), (64809191,6183482356294,0), (65319491,5491972912669,1), (66169991,4339457173294,0), (66510191,3878450877544,0), (66850391,3417444581794,1),
  (67020491,3186941433919,1), (67189500,11531636829653,0), (68040000,7952772165278,0), (68211191,1573419398794,0), (68890500,4373907500903,1), (69401891,13972062405544,1),
  (69741000,795042836528,1), (70591500,11228343214028,1), (71953391,10514515187419,0), (72292500,4070613885278,1), (73143000,491749220903,1), (73993500,10925049598403,1),
  (74504891,7056967969294,1), (74674991,6826464821419,0), (75525491,5673949082044,0), (76205891,4751936490544,1), (77395500,10621755982778,0), (78246000,7042891318403,1),
  (79096500,3464026654028,1), (79607891,141873533044,0), (80118191,13462529131294,0), (80797500,10318462367153,1), (81308891,11849007096169,0), (81819191,11157497652544,1),
  (82329491,10465988208919,0), (82498500,3160733038403,1), (82669691,10004981913169,1), (83179991,9313472469544,0), (84030491,8160956730169,1), (84710891,7238944138669,1),
  (84880991,7008440990794,0), (85050000,6436304087153,0), (85221191,6547434695044,0), (85900500,2857439422778,1), (86071691,5394918955669,1), (86751000,13290739800278,0),
  (87262391,3781396920544,1), (88452000,6133010471528,1), (89473691,784855998169,1), (89983991,93346554544,1), (91003500,9408581520278,1), (92535491,10647964378294,0),
  (93385991,9495448638919,0), (94066391,8573436047419,0), (95427191,6729410864419,1), (96106500,1947558575903,1), (96617891,5115888829294,0), (96957000,12380858953403,1),
  (97468391,3963373089919,0), (97638491,3732869942044,1), (97807500,8801994289028,0), (99679691,966832167544,1), (100189991,275322723919,1), (101040491,13134972026419,0),
  (102060000,4919836009028,1), (102231191,11521449991294,0), (102741491,10829940547669,1), (102910500,1340971344653,1), (103081691,10368934251919,1), (103761000,11774271722153,1),
  (104611500,8195407057778,0), (105292991,7372393329544,1), (105462000,4616542393403,1), (106312500,1037677729028,0), (107334191,4606355555044,0), (107674391,4145349259294,1),
  (108013500,7892113442153,1), (108864000,4313248777778,1), (109714500,734384113403,1), (110565000,11167684490903,0), (112096991,12164432456419,1), (112947491,11011916717044,0),
  (113116500,431090497778,1), (113627891,10089904125544,1), (113967000,10864390875278,0), (115498991,7554369498919,1), (116518500,127796882153,0), (117540191,4788331724419,1),
  (118219500,6982232595278,0), (118390691,3635815985044,0), (118900991,2944306541419,0), (119751491,1791790802044,0), (120091691,1330784506294,0), (120771000,10257803644028,1),
  (121621500,6678938979653,0), (121792691,13037918069419,1), (122983391,11424396034294,1), (123153491,11193892886419,0), (123833891,10271880294919,1), (124173000,9954510028403,0),
  (125023500,6375645364028,0), (125194691,8427855111919,1), (125534891,7966848816169,1), (125704991,7736345668294,0), (125874000,2796780699653,0), (126724500,13230081077153,1),
  (127575000,9651216412778,1), (128086391,4509301598044,1), (128256491,4278798450169,1), (130977000,9347922797153,1), (131148191,360244936294,1), (131488391,13911403682419,0),
  (131827500,5769058132778,1), (132338891,12758887943044,0), (132678000,2190193468403,0), (133189391,11606372203669,1), (133359491,11375869055794,0), (133528500,12623493845903,0),
  (133699691,10914862760044,0), (134379000,9044629181528,0), (136080000,1886899852778,0), (137441891,5843793506794,0), (137952191,5152284063169,1), (138292391,4691277767419,1),
  (138631500,5162470901528,1), (138802691,3999768323794,1), (139482000,1583606237153,1), (140332500,12016906614653,0), (140843891,1233730549294,1), (141183000,8438041950278,1),
  (141694391,81214809919,0), (142033500,4859177285903,1), (142884000,1280312621528,1), (143395391,11788348373044,0), (143734500,11713612999028,0), (144585000,8134748334653,1),
  (145946891,8330801154919,1), (146116991,8100298007044,0), (146967491,6947782267669,1), (147647891,6025769676169,0), (147817991,5795266528294,0), (148668491,4642750788919,0),
  (148837500,4252590054653,0), (149008691,4181744493169,1), (149688000,673725390278,0), (150709691,1876713014419,1), (151049891,1415706718669,0), (151219991,1185203570794,1),
  (152239500,3949296439028,0), (152750891,13122840281794,1), (153940500,10803732152153,0), (154621991,10587305655169,0), (156152891,8512777324294,1), (156322991,8282274176419,0),
  (156663191,7821267880669,0), (157342500,10500438536528,1), (158193000,6921573872153,0), (158874491,4824726958294,0), (159043500,3342709207778,1), (159554891,3902714366794,1),
  (159894000,13776009585278,1), (160744500,10197144920903,1), (160915691,2058689183794,1), (161595000,6618280256528,1), (162445500,3039415592153,0), (164146500,9893851305278,0),
  (164827991,10769281824544,0), (166698000,13169422354028,0), (167548500,9590557689653,0), (168570191,5698212571294,1), (169249500,2432828360903,1), (171801000,5708399409653,1),
  (172482491,396640170169,0), (173502000,12562835122778,1), (173673191,12795283176919,1), (174013391,12334276881169,1), (174183491,12103773733294,1), (174352500,8983970458403,1),
  (174523691,11642767437544,1), (175203000,5405105794028,1), (176734991,8646226515169,1), (176904000,12259541507153,1), (177754500,8680676842778,1), (178776191,5880188740669,1),
  (179116391,5419182444919,0), (179455500,1522947514028,0), (181156500,8377383227153,0), (181667891,1961635226794,0), (182007000,4798518562778,0), (183368891,13668768789919,0),
  (184558500,8074089611528,0), (185069891,11363737311169,1), (185409000,4495224947153,1), (185920391,10211221571794,0), (186430691,9519712128169,0), (186770891,9058705832419,1),
  (187960500,7770795995903,0), (188471891,6753674353669,0), (189492491,5370655466419,0), (189661500,613066667153,1), (191193491,3065623987669,0), (191873891,2143611396169,0),
  (192213000,3888637715903,0), (193063500,309773051528,1), (193234691,299586213169,0), (194425391,12698229219919,1), (194764500,7164208764653,0), (195275891,11545713480544,1),
  (195615000,3585344100278,1), (196465500,6479435903,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (14012165041875, 55222164394, [
  (170100,13836884058394,0), (510300,13375877762644,0), (1360800,12223362023269,1), (1871100,11531852579644,0), (2382491,12097486919762,1), (2551500,10609839988144,1),
  (3061800,9918330544519,0), (3572100,9226821100894,1), (4762800,7613299065769,0), (4933991,7184130346637,1), (6123600,5769273882769,0), (6974100,4616758143394,1),
  (7485491,2270773773512,0), (8335991,9974431610387,0), (9186491,3665924405387,0), (9355500,1389714073144,1), (9525600,1159210925269,0), (10036991,11369582242262,0),
  (10206000,237198333769,0), (10887491,5061075037262,0), (11737991,12764732874137,1), (12077100,11713828749019,1), (12588491,6456225669137,1), (12757500,10791816157519,1),
  (13438991,147718464137,1), (15139991,1542869096012,0), (15990491,9246526932887,0), (16159500,6181753200019,1), (16329600,5951250052144,1), (16669800,5490243756394,1),
  (17010000,5029237460644,0), (17691491,10641677564762,1), (18370800,3185212277644,1), (18881100,2493702834019,1), (19221300,2032696538269,0), (19392491,12036828196637,1),
  (20412000,419174503144,1), (21432600,13048320657769,0), (21772800,12587314362019,1), (22623300,11434798622644,1), (22794491,814964418512,1), (22963500,10973792326894,1),
  (23644991,8518622255387,1), (24834600,8438257700269,1), (25345991,9913772887262,0), (25515000,7516245108769,1), (26025300,6824735665144,0), (26196491,3605265682262,1),
  (28236600,3828194742769,0), (28747991,12704074151012,1), (29598491,6395566946012,1), (29937600,1523163264019,1), (30618000,601150672519,1), (31299491,7790717577887,1),
  (31978800,12769290531394,0), (33000491,9185868209762,0), (33850991,2877361004762,1), (36231300,7006711834519,1), (36741600,6315202390894,0), (37592100,5162686651519,1),
  (38782800,3549164616394,0), (39633300,2396648877019,0), (39804491,754305695387,1), (40654991,8457963532262,1), (41505491,2149456327262,0), (42695100,12259757257144,1),
  (43206491,3544606959137,1), (43375500,11337744665644,0), (43885800,10646235222019,0), (44056991,11248264796012,0), (44226000,10185228926269,0), (44907491,4939757591012,1),
  (45076500,9032713186894,1), (45246600,8802210039019,1), (45757991,12643415427887,1), (45927000,7880197447519,1), (46608491,6334908222887,0), (47798100,5344662820894,1),
  (48309491,7730058854762,0), (48478500,4422650229394,1), (49159991,1421551649762,1), (50349600,1887115602769,1), (50860991,2816702281637,1), (51711491,10520360118512,0),
  (51880500,13824752313769,0), (52050600,13594249165894,0), (53412491,11915510750387,1), (53581500,11519720835019,1), (54091800,10828211391394,0), (54942300,9675695652019,0),
  (55452600,8984186208394,1), (55963991,7002154177262,1), (56133000,8062173616894,1), (56643300,7370664173269,0), (57153600,6679154729644,1), (57664991,8397304809137,1),
  (58344300,5065632694519,1), (58515491,2088797604137,1), (60555600,2069091772144,0), (61066991,11187606072887,0), (61746300,455569737019,1), (61917491,4879098867887,0),
  (62086500,14006728483144,1), (62767991,12582756704762,0), (63107100,12623709595894,0), (63618491,6274249499762,0), (64468991,13977907336637,1), (65319491,7669400131637,1),
  (66169991,1360892926637,1), (67020491,9064550763512,0), (67699800,6400124603269,1), (67870991,2756043558512,1), (68721491,10459701395387,1), (69571991,4151194190387,0),
  (69741000,3634086828769,1), (69911100,3403583680894,1), (70251300,2942577385144,1), (71272991,5546344822262,0), (71442000,1329055350019,0), (72462600,13958201504644,0),
  (73313100,12805685765269,1), (73824491,632988249137,0), (73993500,11883673173769,1), (74503800,11192163730144,0), (75354300,10039647990769,0), (75525491,2028138881012,1),
  (76375991,9731796717887,1), (77226491,3423289512887,0), (78927491,4818440144762,1), (80628491,6213590776637,0), (82329491,7608741408512,1), (83179991,1300234203512,0),
  (83519100,12987661934644,1), (84880991,2695384835387,0), (85560300,10221624160144,1), (86581991,4090535467262,0), (86751000,8608102125019,0), (87261300,7916592681394,1),
  (87432491,11794193304137,0), (88452000,6303070646269,0), (89133491,13189343936012,0), (89472600,4920051759019,1), (93214800,13861147547644,0), (94405500,12247625512519,1),
  (95086991,11066288626637,0), (96787991,12461439258512,0), (96957000,8790078294394,1), (97467300,8098568850769,1), (97638491,6152932053512,0), (98658000,6485046815644,0),
  (98828100,6254543667769,0), (99339491,7548082685387,1), (99508500,5332531076269,1), (99678600,5102027928394,0), (100189991,1239575480387,0), (101040491,8943233317262,0),
  (101379600,2796996449644,0), (101890991,2634726112262,1), (102741491,10338383949137,1), (103591991,4029876744137,1), (103931100,13351614273394,0), (105121800,11738092238269,1),
  (105462000,11277085942519,1), (106312500,10124570203144,1), (106993991,6820178007887,0), (107163000,8972054463769,0), (107333100,8741551315894,0), (108183600,7589035576519,1),
  (108694991,8215328639762,0), (109034100,6436519837144,1), (109714500,5514507245644,0), (110224800,4822997802019,0), (111075300,3670482062644,1), (112096991,11005629903512,0),
  (112947491,4697122698512,0), (113286600,673941140269,0), (114137100,13533590442769,0), (114648491,6092273330387,0), (115327800,11920068407644,1), (115498991,13795931167262,1),
  (115668000,11459062111894,0), (116518500,10306546372519,1), (116688600,10076043224644,0), (117539100,8923527485269,0), (118050491,8882574594137,0), (119240100,6618496006519,1),
  (119751491,10277725226012,1), (119920500,5696483415019,0), (121452491,11672875857887,1), (121791600,3160948788394,0), (122302991,5364368652887,0), (122472000,2238936196894,0),
  (122982300,1547426753269,1), (123153491,13068026489762,0), (123322500,1086420457519,0), (123492600,855917309644,1), (124854491,451012079762,0), (126555491,1846162711637,1),
  (126894600,10258019394019,1), (127405991,9549820548512,0), (128595600,7952987915269,0), (129106991,10944971180387,1), (129786300,6339465880144,0), (129957491,4636463975387,0),
  (131997600,3342924957769,0), (132678000,2420912366269,1), (133188300,1729402922644,1), (133359491,7426765239137,0), (133528500,1268396626894,0), (135399600,12745027042144,0),
  (135910991,2513408666012,1), (137611991,3908559297887,0), (138462491,11612217134762,1), (139141800,7673957788894,1), (139312991,5303709929762,1), (140332500,6060435753769,0),
  (141013991,6698860561637,1), (141693300,4216410570769,0), (142033500,3755404275019,0), (143394300,1911379092019,0), (145266491,3180654620387,0), (146967491,4575805252262,0),
  (147646800,10160965437019,0), (147987000,9699959141269,0), (148668491,5970955884137,1), (149858100,7164424514644,0), (150369491,7366106516012,0), (151048800,5550902479519,0),
  (151219991,1057599311012,0), (152070491,8761257147887,1), (152920991,2452749942887,1), (153771491,10156407779762,0), (154961100,249330078394,1), (155472491,11551558411637,0),
  (156322991,5243051206637,1), (157512600,10803947902144,1), (158023991,6638201838512,0), (158874491,329694633512,0), (159043500,8729419571269,1), (159213600,8498916423394,0),
  (159894000,7576903831894,0), (160575491,1724845265387,0), (160744500,6424388092519,1), (160914600,6193884944644,0), (161765100,5041369205269,0), (162105300,4580362909519,0),
  (162615600,3888853465894,0), (163126991,10823653734137,0), (163806300,2275331430769,0), (164316600,1583821987144,0), (165507300,13982464993894,1), (165678491,5910297161012,1),
  (166528991,13613954997887,1), (167718600,10985924071519,0), (168229991,996940587887,0), (168399000,10063911480019,1), (168909300,9372402036394,1), (169249500,8911395740644,0),
  (170270100,7528376853394,0), (171120600,6375861114019,0), (171631991,3787241851637,1), (172482491,11490899688512,1), (173332991,5182392483512,0), (174183491,12886050320387,0),
  (174862800,1304791860769,1), (175033991,6577543115387,0), (175884491,269035910387,1), (176053500,13703434867519,0), (176904000,12550919128144,0), (177074100,12320415980269,1),
  (177414300,11859409684519,0), (177754500,11398403388769,1), (178435991,9367844379137,0), (178605000,10245887649394,1), (178775100,10015384501519,0), (179115300,9554378205769,0),
  (180136991,10762995011012,0), (180476100,7710353022769,0), (180987491,4454487806012,0), (181666800,6096830987644,1), (182517300,4944315248269,0), (183538991,13553296274762,0),
  (183708000,3330793213144,1), (184389491,7244789069762,1), (185579100,795258586519,1), (186090491,8639939701637,0), (186259500,13885411036894,1), (186769800,13193901593269,1),
  (187110000,12732895297519,0), (187791491,10035090333512,0), (188130600,11349876410269,0), (188641991,3726583128512,1), (188981100,10197360670894,1), (189492491,11430240965387,0),
  (191193491,12825391597262,1), (191362500,6970316600644,0), (192043991,6516884392262,1), (192723300,5126291417644,1), (192894491,208377187262,0), (193233600,4434781974019,0),
  (193744991,7912035024137,0), (193914000,3512769382519,1), (194424300,2821259938894,0), (194595491,1603527819137,1), (194764500,2360253643144,1), (194934600,2129750495269,0),
  (196296491,2998678451012,0), (196465500,55222164394,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 42612557674, [
  (341291,10397275395077,0), (7654500,17839881922549,0), (7995791,13563660742202,1), (9526691,19241317226702,0), (10716300,19914410253424,0), (13778100,21988938584299,0),
  (15309000,10415254212049,1), (18712091,2863461982952,0), (19901700,916098170674,0), (20242991,8541118467452,1), (23304791,19896431436452,1), (24494400,16638839204674,1),
  (24835691,352190845577,1), (26366591,6029847330077,0), (27556200,18713367535549,0), (29087100,7139683163299,1), (32490191,3518576192702,0), (39803400,1789583783674,1),
  (41675591,12362618024327,0), (42865200,3864112114549,1), (45927000,5938640445424,1), (46268291,4173690402452,1), (47799191,9851346886952,1), (50519700,21661381479424,1),
  (50860991,21206659855952,0), (52050600,10087697107174,1), (52391891,1662419265077,0), (56643300,588541065799,0), (59705100,2663069396674,0), (64297800,18385810430674,1),
  (64639091,21861774065702,1), (72293591,25028159412827,0), (73824491,5483918821952,0), (75014100,13035711051049,0), (78075900,15110239381924,0), (78417191,22516888275452,0),
  (79948091,2972647684577,0), (81137700,17184767712799,1), (88792200,9760140002299,0), (90664391,17494346000702,0), (91854000,11834668333174,1), (93384900,260983960924,0),
  (96446700,2335512291799,0), (105973391,23827116694952,0), (107163000,22207309987549,1), (110224800,24281838318424,0), (110566091,15638189073077,1), (111755700,12708153946174,1),
  (112096991,21315845557577,1), (113286600,1134469573924,0), (115158791,7449261451202,1), (116348400,3208997904799,1), (120941100,18931738938799,0), (121282391,4937990313827,0),
  (122813291,10615646798327,1), (124002900,21006267269674,1), (125875091,21970959767327,0), (128936891,8104375660952,1), (138122291,16948417492577,0), (142714991,8759489870702,0),
  (144245891,14437146355202,0), (145435500,10306068510424,1), (148497300,12380596841299,0), (148838591,6248218733327,1), (151900391,17603531702327,1), (153431291,23281188186827,0),
  (156151800,4955969130799,1), (157682700,18604181833924,1), (158023991,15092260564952,0), (160744500,20678710164799,0), (161085791,1225676458577,0), (168399000,13254082454299,1),
  (180646200,21552195777799,1), (184049291,10724832499952,0), (185238900,12053039736424,1), (187111091,22080145468952,1), (189831600,2553883695049,1), (202420091,3191019087827,0),
  (206671500,1352840977174,1), (207012791,20223988541327,1), (209733300,3427369308049,0), (211605491,12035060919452,0), (212795100,5501897638924,0), (213136391,17712717403952,0),
  (217387800,21224638672924,1), (217729091,9523789782077,1), (225383591,12690175129202,0), (232696800,6375383251924,1), (235758600,8449911582799,1), (239161691,13345289338952,0),
  (240692591,19022945823452,0), (241882200,12598968244549,0), (243754391,5156361717077,0), (245285291,10834018201577,0), (249536700,5174340534049,1), (257532491,5811475926827,1),
  (265186991,8977861273952,1), (266717891,14655517758452,1), (267907500,17621510519299,1), (272500200,8122354477924,0), (272841491,12144246621077,0), (280495991,15310631968202,0),
  (284747400,16420467801424,0), (286278300,4846783429174,1), (296994600,24718581124924,1), (297335891,2099162071577,0), (298866791,7776818556077,0), (300056400,1571212380424,0),
  (303459491,24809788009577,0), (304649100,17293953414424,0), (306180000,5720269042174,0), (308052191,16620860387702,0), (309241800,7794797373049,1), (313834500,23517538407049,0),
  (315706691,19787245734827,0), (316896300,370169662549,1), (318427200,14018382365674,0), (321489000,16092910696549,1), (321830291,17275974597452,0), (329484791,20442359944577,0),
  (331015691,898119353702,0), (336798000,1243655275549,0), (337139291,23608745291702,0), (339859800,3318183606424,1), (340201091,9742161185327,0), (341390700,16966396309549,1),
  (344793791,1553233563452,0), (345983400,7467240268174,1), (346324691,7230890047952,0), (347855591,12908546532452,1), (350576100,23189981302174,0), (353637900,42612557674,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (25221897075375, 108123978649, [
  (1530900,13756336681774,1), (7654500,17905393343524,0), (13778100,22054450005274,1), (14119391,19110294384752,0), (16839900,24128978336149,1), (20242991,16599023247377,0),
  (22963500,3056137922524,0), (26366591,14087752110002,0), (32148900,9279722915149,1), (32490191,11576480972627,1), (33679800,22927935618274,1), (39803400,1855095204649,0),
  (41334300,15503307907774,1), (42865200,3929623535524,0), (43206491,876282213377,1), (45927000,6004151866399,0), (52391891,9720324045002,0), (65828700,6877637479399,0),
  (66169991,10375438254752,1), (71952300,11026694141149,0), (75014100,13101222472024,1), (75355391,19219480086377,1), (79948091,11030552464502,0), (81137700,17250279133774,1),
  (93726191,11685666674252,0), (96446700,2401023712774,1), (96787991,23040979643252,1), (97977600,16049236415899,1), (101039400,18123764746774,0), (105632100,8624608705399,1),
  (107163000,22272821408524,1), (107504291,12340780884002,0), (110224800,24347349739399,1), (110566091,23696093853002,1), (112096991,4151853262127,0), (114817500,14848193698024,0),
  (116689691,21184822715627,0), (122813291,18673551578252,1), (124002900,21071778690649,0), (128595600,11572622649274,0), (128936891,16162280440877,1), (130126500,25220835352399,1),
  (130467791,21839936925377,0), (133188300,2073466607899,1), (135060491,13651009303502,0), (142714991,16817394650627,0), (153431291,6117195891377,0), (154962191,11794852375877,1),
  (156151800,5021480551774,1), (158023991,23150165344877,1), (162275400,9170537213524,1), (167209391,6772310101127,0), (168399000,13319593875274,1), (169929900,1745909503024,1),
  (173332991,4261038963752,0), (174522600,17468650537024,1), (174863891,9938695448252,1), (190172891,16271466142502,1), (193234691,2404882036127,0), (197486100,20416664480899,0),
  (203609700,24565721142649,0), (203950991,16926580352252,0), (207012791,3059996245877,1), (211264200,17141093432149,0), (213136391,548725108502,1), (219259991,23259351046502,0),
  (220449600,23364678424774,1), (222321791,9392766940127,1), (225383591,20748079909127,1), (226914491,1203839318252,1), (229635000,4366366342024,1), (231507191,18236808771752,1),
  (232696800,6440894672899,1), (235758600,8515423003774,0), (240692591,1858953528002,1), (245285291,18891922981502,0), (251408891,16380651844127,0), (252598500,7314380285899,1),
  (259063391,19547037191252,0), (261783900,13537965278524,1), (263656091,11358109569377,1), (264845700,15612493609399,1), (266376600,4038809237149,0), (267907500,17687021940274,0),
  (268248791,3169181947502,0), (269779691,8846838432002,0), (271310591,14524494916502,1), (274031100,21836078602024,0), (275562000,10262394229774,0), (277434191,12013223779127,1),
  (280154700,763238188399,0), (282026891,3824296157252,0), (284747400,16485979222399,1), (286619591,20857265610752,0), (289681391,6990681504377,1), (290871000,20635035884149,1),
  (291212291,12668337988877,0), (293932800,22709564215024,0), (295804991,4479410367002,0), (298525500,13210408173649,1), (301928591,1968139229627,1), (303118200,3711252132274,1),
  (303459491,7645795714127,0), (306180000,5785780463149,0), (307710900,19433993166274,0), (312303600,9934837124899,0), (314175791,22167494030252,1), (315706691,2623253439377,1),
  (321489000,16158422117524,0), (323019900,4584737745274,1), (327953891,22822608240002,1), (334077491,20311337102627,0), (335267100,12882851068774,0), (335608391,767096511752,1),
  (337139291,6444752996252,1), (353637900,108123978649,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (25221897075375, 239146820599, [
  (6123600,4388203482349,1), (13778100,22185472847224,0), (18370800,12686316805849,0), (18712091,1815279247352,1), (23304791,18848248700852,1), (27897491,10659321078977,1),
  (29428391,16336977563477,1), (30618000,20984430129349,0), (32490191,2470393457102,1), (44737391,22669748257727,0), (47799191,8803164151352,0), (50519700,21857915742349,1),
  (50860991,20158477120352,0), (52391891,614236529477,0), (55112400,12358759700974,0), (56643300,785075328724,0), (70421400,22731401355349,1), (76886291,15791049055352,0),
  (79948091,1924464948977,0), (82668600,5807617603474,1), (83009891,13279777917977,0), (84199500,19455830306599,0), (87261300,21530358637474,0), (93726191,2579579158727,1),
  (94915800,14105730926974,0), (96446700,2532046554724,1), (96787991,13934892127727,0), (97977600,16180259257849,1), (102570300,6681103216474,0), (112096991,20267662821977,1),
  (116348400,3405532167724,1), (119410200,5480060498599,0), (119751491,23434048169102,0), (120941100,19128273201724,0), (125875091,20922777031727,0), (127064700,23277329863474,0),
  (128936891,7056192925352,1), (141184091,2033650650602,0), (142373700,8428074442474,0), (146966400,24150815476474,0), (148838591,5200035997727,0), (151559100,14651659435099,0),
  (153090000,3077975062849,1), (156493091,8366421344852,1), (162275400,9301560055474,1), (176394791,6510264417227,1), (179456591,17865577386227,1), (180646200,21748730040724,1),
  (180987491,23543233870727,0), (190172891,7165378626977,1), (191362500,16398630661099,0), (192893400,4824946288849,1), (193234691,18520691595977,0), (194424300,18473158991974,0),
  (203950991,7820492836727,0), (211264200,17272116274099,1), (211605491,10986878183852,1), (215856900,7772960232724,1), (216198191,2797950561977,0), (217387800,21421172935849,0),
  (220790891,19830920015477,0), (222321791,286679424602,0), (225042300,13996545225349,1), (225383591,11641992393602,1), (226573200,2422860853099,1), (238820400,10720974176599,1),
  (240692591,17974763087852,1), (243413100,1221818135224,1), (245285291,9785835465977,1), (248005800,16944559169224,1), (249536700,5370874796974,0), (254470691,18629877297602,0),
  (257532491,4763293191227,0), (258722100,11594459789599,1), (268248791,19284991507352,1), (269779691,24962647991852,1), (277092900,24041629774849,1), (277434191,2907136263602,1),
  (280154700,894261030349,0), (281685600,14542473733474,1), (286619591,11751178095227,1), (289340100,7117846022974,0), (290871000,20766058726099,0), (300397691,12406292304977,0),
  (301928591,18083948789477,1), (303118200,3842274974224,0), (304990391,4217364683102,1), (309583091,21250334136602,0), (312303600,10065859966849,0), (318768491,4872478892852,1),
  (319958100,2641232256349,0), (321489000,16289444959474,1), (327612600,20438501621224,0), (332546591,5527593102602,0), (334077491,11205249587102,0), (339859800,3514717869349,1),
  (340201091,8693978449727,1), (341731991,14371634934227,0), (344452500,19237458903349,1), (344793791,505050827852,0), (349386491,17538020281352,0), (350917391,23215676765852,1),
  (352107000,11812831192849,1), (353637900,239146820599,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (42036495125625, 515582725673, [
  (3061800,33162107511548,1), (4933991,14875976054629,0), (6123600,23772137171798,1), (10716300,9687181662173,1), (12588491,27978260249629,1), (18370800,28248750938423,1),
  (20242991,41080544444629,1), (29087100,37420349874923,1), (30618000,32725364705048,1), (35551991,25248617709004,0), (36741600,13945424025548,1), (38272500,9250438855673,1),
  (43206491,38350901904004,1), (45927000,27812008131923,0), (48988800,18422037792173,0), (50860991,9416690973379,0), (52050600,9032067452423,0), (56643300,36983607068423,0),
  (58515491,22518975168379,1), (64297800,13508681219048,1), (66169991,35621259363379,1), (67359600,4118710879298,0), (68890500,41460220835048,1), (71952300,32070250495298,1),
  (73824491,6687048432754,1), (75014100,22680280155548,0), (76545000,17985294985673,1), (81478991,19789332627754,0), (82668600,41241849431798,0), (84199500,36546864261923,0),
  (87261300,27156893922173,0), (89133491,32891616822754,0), (90323100,17766923582423,0), (91854000,13071938412548,0), (94915800,3681968072798,1), (96787991,3957405892129,1),
  (99508500,31633507688798,0), (102570300,22243537349048,0), (104442491,17059690087129,1), (105632100,12853567009298,1), (107163000,8158581839423,0), (110224800,40805106625298,1),
  (112096991,30161974282129,0), (113286600,31415136285548,0), (119751491,1227763351504,0), (120941100,7940210436173,0), (125533800,35891750052173,0), (127405991,14330047546504,0),
  (130126500,21806794542548,0), (135060491,27432331741504,1), (136250100,3026853863048,1), (137781000,40368363818798,0), (140842800,30978393479048,0), (142714991,40534615936504,1),
  (145435500,16893437969423,0), (148497300,7503467629673,1), (150369491,11600405005879,0), (156151800,26065036905923,1), (158023991,24702689200879,0), (159213600,16675066566173,1),
  (160744500,11980081396298,0), (163806300,2590111056548,1), (165678491,37804973395879,1), (166868100,35236635842423,0), (168399000,30541650672548,1), (171460800,21151680332798,1),
  (173332991,8870762465254,1), (174522600,11761709993048,0), (176053500,7066724823173,0), (179115300,39713249609048,0), (180987491,21973046660254,1), (183708000,25628294099423,1),
  (188641991,35075330855254,1), (189831600,6848353419923,0), (194424300,34799893035923,1), (196296491,6141119924629,0), (199017000,20714937526298,1), (203950991,19243404119629,1),
  (206671500,39276506802548,1), (209733300,29886536462798,0), (211605491,32345688314629,1), (212795100,20496566123048,0), (219259991,3411477384004,1), (220449600,39058135399298,0),
  (221980500,34363150229423,0), (225042300,24973179889673,1), (226914491,16513761579004,0), (228104100,15583209549923,0), (232696800,1498254040298,0), (234568991,29616045774004,1),
  (237289500,29449793656298,0), (242223491,681834843379,1), (243413100,10669852976798,0), (244944000,5974867806923,1), (249877991,13784119038379,1), (251067600,29231422253048,0),
  (252598500,24536437083173,1), (255660300,15146466743423,0), (257532491,26886403233379,0), (260253000,1061511233798,1), (263314800,33708036019673,0), (265186991,39988687428379,0),
  (266376600,24318065679923,1), (267907500,19623080510048,0), (270969300,10233110170298,0), (272841491,11054476497754,0), (274031100,843139830548,0), (275562000,38184649786298,0),
  (278623800,28794679446548,1), (280495991,24156760692754,1), (283216500,14709723936923,1), (288150491,37259044887754,0), (295804991,8324833957129,0), (296994600,14491352533673,0),
  (298525500,9796367363798,0), (303459491,21427118152129,1), (304649100,33052921809923,1), (306180000,28357936640048,1), (309241800,18967966300298,0), (311113991,34529402347129,0),
  (313834500,4883010790673,0), (316896300,37529535576548,1), (318768491,5595191416504,0), (319958100,28139565236798,0), (321489000,23444580066923,0), (326422991,18697475611504,0),
  (327612600,4664639387423,0), (329143500,42006149343173,1), (332205300,32616179003423,1), (334077491,31799759806504,1), (335267100,23226208663673,0), (341731991,2865548875879,0),
  (342921600,41787777939923,0), (349386491,15967833070879,1), (350576100,18312852090548,0), (352107000,13617866920673,0), (355168800,4227896580923,0), (358230600,36874421366798,0),
  (359761500,32179436196923,1), (364695491,135906335254,0), (367416000,8704510347548,0), (370477800,41351035133423,0), (372349991,13238190530254,0), (373539600,31961064793673,0),
  (375070500,27266079623798,1), (378132300,17876109284048,1), (380004491,26340474725254,1), (381194100,8486138944298,1), (385786800,36437678560298,1), (387658991,39442758920254,1),
  (388848600,27047708220548,1), (395313491,10508547989629,0), (396503100,3572782371173,0), (402967991,23610832184629,1), (404157600,22134351647423,0), (405688500,17439366477548,1),
  (410622491,36713116379629,1), (411812100,40695920923673,1), (418276991,7778905449004,0), (420997500,12526009904423,0), (424059300,3136039564673,1), (425931491,20881189644004,0),
  (427121100,35782564350548,1), (428652000,31087579180673,1), (431713800,21697608840923,1), (433585991,33983473839004,1), (434775600,12307638501173,1), (436306500,7612653331298,0),
  (439368300,40259178117173,1), (441240491,5049262908379,1), (442430100,30869207777423,0), (443961000,26174222607548,1), (447022800,16784252267798,0), (448894991,18151547103379,1),
  (450084600,7394281928048,0), (456549491,31253831298379,0), (459270000,21260866034423,1), (464203991,2319620367754,1), (465393600,2480925354923,0), (471858491,15421904562754,1),
  (474579000,16347509461298,1), (477640800,6957539121548,0), (479512991,28524188757754,1), (487167491,41626472952754,1), (488357100,16129138058048,1), (494821991,12692262022129,1),
  (496011600,34690707334298,0), (497542500,29995722164423,0), (500604300,20605751824673,1), (502476491,25794546217129,0), (503666100,11215781484923,1), (505197000,6520796315048,1),
  (510130991,38896830412129,1), (515913300,15692395251548,0), (517785491,9962619481504,1), (518975100,6302424911798,0), (525439991,23064903676504,0), (528160500,20169009018173,1),
  (531222300,10779038678423,1), (533094491,36167187871504,0), (534284100,1389068338673,0), (540748991,7232976940879,0), (541938600,19950637614923,0), (543469500,15255652445048,0),
  (548403491,20335261135879,0), (554185800,24427251381548,0), (556057991,33437545330879,1), (558778500,10342295871923,0), (564902100,33598850318048,1), (569494800,19513894808423,1),
  (571366991,17605618595254,1), (572556600,10123924468673,0), (579021491,30707902790254,0), (581742000,23990508575048,1), (586675991,1773691859629,0), (587865600,5210567895548,0),
  (589396500,515582725673,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (54970801318125, 133979596921, [
  (4933991,7132552386233,0), (6123600,32830897783546,1), (8164800,43729870512421,0), (10036991,14509586329358,1), (15139991,21886620272483,0), (20242991,29263654215608,1),
  (21432600,32116991272921,1), (28576800,42777995164921,0), (30448991,44017722101858,0), (36741600,31403084762296,0), (40654991,3800988669983,1), (41844600,31165115925421,0),
  (48988800,41826119817421,1), (50860991,18555056556233,1), (55963991,25932090499358,1), (59194800,41350182143671,1), (61066991,33309124442483,1), (66169991,40686158385608,0),
  (67359600,29975271741046,1), (74503800,40636275633046,0), (76375991,469424953733,0), (81478991,7846458896858,0), (86581991,15223492839983,1), (91684991,22600526783108,1),
  (96957000,50583373014421,1), (102060000,50345404177546,0), (107163000,50107435340671,1), (108183600,28071521046046,1), (113286600,27833552209171,0), (117369000,49631497666921,0),
  (122302991,11891929123733,0), (127405991,19268963066858,1), (128595600,27119645698546,1), (132678000,48917591156296,0), (137611991,34023030953108,0), (138801600,26643708024796,0),
  (147987000,48203684645671,0), (149007600,26167770351046,0), (152920991,1183331464358,1), (158023991,8560365407483,0), (163126991,15937399350608,0), (163296000,47489778135046,1),
  (166357800,36352836569296,0), (168229991,23314433293733,0), (169419600,25215895003546,1), (173332991,30691467236858,1), (174522600,24977926166671,0), (178605000,46775871624421,0),
  (181666800,35638930058671,1), (183538991,45445535123108,1), (188641991,52822569066233,1), (188811000,46299933950671,0), (189831600,24264019656046,1), (193744991,5228801691233,0),
  (198847991,12605835634358,1), (199017000,45823996276921,0), (204120000,45586027440046,0), (214156991,34736937463733,1), (214326000,45110089766296,1), (215346600,23074175471671,0),
  (217387800,33973148200546,0), (219259991,42113971406858,0), (220449600,22836206634796,0), (224362991,49491005349983,1), (224532000,44634152092546,0), (229465991,1897237974983,1),
  (232696800,33259241689921,1), (234568991,9274271918108,0), (235758600,22122300124171,1), (244774991,24028339804358,1), (251067600,21408393613546,1), (254980991,38782407690608,0),
  (255150000,43206339071296,1), (260083991,46159441633733,0), (263314800,31831428668671,0), (270459000,42492432560671,1), (273520800,31355490994921,1), (275392991,13319742144983,1),
  (280495991,20696776088108,0), (281685600,19980580592296,1), (293932800,30403615647421,1), (295804991,42827877917483,1), (295974000,41302588376296,0), (301077000,41064619539421,1),
  (306180000,40826650702546,1), (316386000,40350713028796,0), (321319991,24742246314983,1), (324550800,28975802626171,0), (326422991,32119280258108,1), (331525991,39496314201233,1),
  (336628991,46873348144358,0), (339859800,28261896115546,1), (346834991,6656614712483,0), (347004000,38922900007546,0), (348024600,16886985712921,1), (350065800,27785958441796,1),
  (351937991,14033648655608,1), (353127600,16649016876046,1), (358230600,16411048039171,0), (362313000,38208993496921,0), (372349991,43541784428108,0), (377452991,50918818371233,1),
  (382555991,3325050996233,1), (387658991,10702084939358,0), (395992800,25644238909921,1), (397864991,25456152825608,0), (399054600,14507297344171,0), (402967991,32833186768733,1),
  (404157600,14269328507296,1), (413173991,47587254654983,0), (418446000,35591336291296,1), (428482991,14747555166233,1), (428652000,35115398617546,0), (429672600,13079484322921,0),
  (433585991,22124589109358,0), (436816800,23740488214921,1), (438858000,34639460943796,1), (447022800,23264550541171,1), (448894991,44255690938733,1), (450084600,12127608975421,1),
  (459100991,4038957506858,1), (460290600,11651671301671,1), (469476000,33211647922546,1), (474409991,26170059336233,0), (484785000,32497741411921,1), (487846800,21360799846171,1),
  (489718991,48301161165608,1), (490908600,10223858280421,0), (494821991,707393790608,1), (500094000,31783834901296,0), (503155800,20646893335546,0), (508258800,20408924498671,0),
  (511320600,9271982932921,0), (515403000,31069928390671,0), (518464800,19932986824921,0), (520336991,37592563506233,1), (525609000,30593990716921,1), (530712000,30356021880046,1),
  (535815000,30118053043171,0), (538876800,18981111477421,0), (540748991,12129897960608,0), (541938600,7844169911671,1), (546021000,29642115369421,0), (550954991,26883965846858,1),
  (556057991,34260999789983,1), (557247600,7130263401046,1), (561160991,41638033733108,1), (561330000,28928208858796,0), (562350600,6892294564171,1), (564391800,17791267293046,0),
  (566263991,49015067676233,0), (572556600,6416356890421,1), (581572991,16175368187483,0), (586675991,23552402130608,1), (591948000,27500395837546,0), (596881991,38306470016858,0),
  (598071600,5226512706046,0), (601984991,45683503959983,1), (603174600,4988543869171,1), (610318800,15649547761171,1), (612190991,5466770528108,1), (617293991,12843804471233,1),
  (617463000,26310551653171,0), (622396991,20220838414358,1), (622566000,26072582816296,0), (627499991,27597872357483,1), (627669000,25834613979421,0), (642808991,49728974186858,1),
  (643998600,3084793174171,0), (651142800,13745797066171,1), (653014991,9512240754983,0), (658117991,16889274698108,1), (661348800,13269859392421,0), (663220991,24266308641233,0),
  (664410600,2132917826671,1), (668323991,31643342584358,1), (669513600,1894948989796,1), (671554800,12793921718671,0), (679719600,1419011316046,1), (683632991,53774444413733,1),
  (684822600,1181042479171,1), (709147991,35688812811233,1), (710337600,54961999612921,1), (714420000,21789143752546,1), (717481800,10652202186796,1), (719353991,50442880697483,0),
  (722584800,10414233349921,1), (734662991,17603181208733,0), (734832000,20837268405046,1), (749971991,39734283038108,1), (750141000,20123361894421,1), (753202800,8986420328671,0),
  (755074991,47111316981233,0), (756264600,52820280081046,1), (758305800,8748451491796,1), (760347000,19647424220671,1), (768511800,8272513818046,0), (770383991,14271617492483,1),
  (778717800,7796576144296,1), (780589991,29025685378733,1), (781779600,51630435896671,1), (786882600,51392467059796,0), (790795991,43779753264983,0), (791985600,51154498222921,1),
  (801001991,3563019833108,1), (812397600,50202622875421,0), (816310991,25694121662483,1), (817500600,49964654038546,0), (824644800,5654856612421,1), (826516991,40448189548733,1),
  (831619991,47825223491858,0), (831789000,16315860504421,0), (832809600,49250747527921,0), (836722991,231456116858,1), (841825991,7608490059983,0), (852201000,15363985156921,0),
  (857134991,29739591889358,0), (857304000,15126016320046,0), (860365800,3989074754296,0), (862237991,37116625832483,1), (863427600,47822934506671,1), (867340991,44493659775608,0),
  (872443991,51870693718733,1), (877546991,4276926343733,1), (878736600,47109027996046,1), (882649991,11653960286858,1), (882819000,13936172135671,0), (883839600,46871059159171,1),
  (887752991,19030994229983,1), (897958991,33785062116233,0), (898128000,13222265625046,0), (899148600,46157152648546,0), (903061991,41162096059358,1), (906292800,1847355222421,0),
  (908164991,48539130002483,0), (913267991,945362627483,1), (918370991,8322396570608,0), (919560600,45205277301046,1), (923473991,15699430513733,0), (924663600,44967308464171,0),
  (931807800,657511038046,0), (938782991,37830532343108,0), (943885991,45207566286233,1), (944055000,11080546093171,0), (947116800,54914405845546,1), (948988991,52584600229358,1),
  (954261000,10604608419421,0), (959364000,10366639582546,1), (964297991,19744900740608,1), (970590600,42825588932296,1), (972631800,53724561661171,1), (979606991,41876002569983,1),
  (982837800,53248623987421,1), (984709991,49253036513108,0), (985899600,42111682421671,0), (989812991,1659269138108,1), (991002600,41873713584796,0), (993043800,52772686313671,0),
  (994915991,9036303081233,0), (1005121991,23790370967483,1), (1010224991,31167404910608,0), (1015327991,38544438853733,1), (1023661800,51344873292421,1), (1025533991,53298506739983,1),
  (1026723600,40207931726671,0), (1030636991,5704739364983,0), (1031826600,39969962889796,1), (1040842991,20458807251233,0), (1042032600,39494025216046,1), (1045945991,27835841194358,0),
  (1051218000,6083200518796,0), (1054279800,49917060271171,1), (1056151991,42589909080608,0), (1056321000,5845231681921,0), (1071460991,9750209591858,1), (1071630000,5131325171296,0),
  (1072650600,38066212194796,1), (1074691800,48965184923671,0), (1076563991,17127243534983,0), (1079794800,48727216086796,0), (1086769991,31881311421233,1), (1091872991,39258345364358,1),
  (1096975991,46635379307483,1), (1098165600,36876368010421,0), (1100206800,47775340739296,1), (1103268600,36638399173546,1), (1108371600,36400430336671,0), (1120618800,46823465391796,1),
  (1122490991,28549747704983,0), (1127763000,2513667965671,0), (1130824800,46347527718046,0), (1132696991,43303815591233,0), (1133886600,35210586152296,1), (1137799991,50680849534358,0),
  (1138989600,34972617315421,1), (1146133800,45633621207421,0), (1151236800,45395652370546,0), (1153108991,17841150045608,1), (1154298600,34258710804796,0), (1158211991,25218183988733,1),
  (1158381000,1085854944421,1), (1161442800,44919714696796,1), (1163314991,32595217931858,1), (1163484000,847886107546,0), (1168587000,609917270671,1), (1173690000,371948433796,1),
  (1178623991,54726319761233,1), (1178793000,133979596921,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (79402268570625, 368639911174, [
  (340200,56259587398549,0), (511391,18675116952077,0), (680400,32748266315299,1), (2041200,18105250552924,0), (2212391,10425530607077,1), (2381400,73996198040299,0),
  (3402000,3462234790549,1), (3742200,59353182277924,1), (3913391,2175944262077,1), (5103000,44710166515549,1), (5443200,21198845432299,0), (5614391,73328626487702,0),
  (5783400,77089792919674,1), (6804000,6555829669924,0), (7144200,62446777157299,1), (7315391,65079040142702,1), (7484400,38935456074049,0), (8845200,24292440311674,1),
  (9016391,56829453797702,1), (10717391,48579867452702,0), (10886400,42029050953424,0), (11907000,50897356274299,0), (12247200,27386035191049,1), (12418391,40330281107702,0),
  (12587400,3874714107799,0), (13948200,68633966916049,1), (14119391,32080694762702,1), (15309000,53990951153674,1), (15820391,23831108417702,1), (15989400,6968308987174,0),
  (17010000,15836614308049,0), (17350200,71727561795424,0), (17521391,15581522072702,1), (18711000,57084546033049,0), (19051200,33573224949799,1), (19222391,7331935727702,0),
  (19391400,10061903866549,1), (20412000,18930209187424,1), (20923391,78484617953327,0), (21092400,51309835591549,0), (22624391,70235031608327,0), (23814000,22023804066799,1),
  (24325391,61985445263327,1), (25515000,63271735791799,1), (26026391,53735858918327,0), (26195400,16249093625299,1), (27216000,25117398946174,0), (27556200,1606077862924,1),
  (27727391,45486272573327,0), (27896400,57497025350299,0), (28917000,66365330671174,0), (29257200,42854009587924,1), (29428391,37236686228327,1), (30618000,28210993825549,0),
  (30958200,4699672742299,0), (31129391,28987099883327,0), (31298400,60590620229674,1), (32319000,69458925550549,0), (32659200,45947604467299,0), (32830391,20737513538327,0),
  (32999400,22436283384049,1), (34531391,12487927193327,0), (34700400,63684215109049,0), (35721000,72552520429924,1), (36061200,49041199346674,0), (36232391,4238340848327,0),
  (36401400,25529878263424,0), (37762200,10886862501049,0), (37933391,75391023073952,1), (38102400,66777809988424,0), (39123000,75646115309299,1), (39463200,52134794226049,1),
  (39634391,67141436728952,0), (40824000,37491778463674,0), (41335391,58891850383952,1), (42865200,55228389105424,1), (43036391,50642264038952,1), (44226000,40585373343049,1),
  (44566200,17074052259799,0), (44737391,42392677693952,1), (44906400,72964999747174,0), (46438391,34143091348952,1), (47628000,43678968222424,0), (48139391,25893505003952,0),
  (48308400,76058594626549,1), (49669200,61415578864174,0), (49840391,17643918658952,0), (51030000,46772563101799,0), (51541391,9394332313952,1), (51710400,79152189505924,0),
  (52731000,8618226256174,0), (53411400,40997852660299,0), (54432000,49866157981174,0), (54772200,26354836897924,0), (54943391,72297428194577,0), (55112400,2843515814674,0),
  (56133000,11711821135549,0), (56473200,67602768622924,0), (56644391,64047841849577,1), (56813400,44091447539674,1), (58345391,55798255504577,0), (59535000,14805416014924,1),
  (60046391,47548669159577,1), (61236000,56053347739924,1), (61576200,32542026656674,1), (61916400,9030705573424,0), (63277200,73789958381674,1), (63448391,31049496469577,1),
  (63617400,50278637298424,0), (64638000,59146942619299,0), (65149391,22799910124577,1), (65318400,12124300452799,1), (66339000,20992605773674,1), (66679200,76883553261049,1),
  (66850391,14550323779577,1), (67019400,53372232177799,0), (68040000,62240537498674,1), (68380200,38729216415424,1), (68551391,6300737434577,1), (68720400,15217895332174,0),
  (70252391,77453419660202,1), (70421400,56465827057174,1), (71442000,65334132378049,1), (71953391,69203833315202,1), (73143000,27179795532424,1), (73654391,60954246970202,1),
  (73823400,59559421936549,1), (74844000,68427727257424,1), (75184200,44916406174174,0), (75355391,52704660625202,0), (75524400,21405085090924,1), (76545000,30273390411799,1),
  (77056391,44455074280202,1), (77225400,62653016815924,1), (78246000,71521322136799,1), (78586200,48010001053549,1), (78757391,36205487935202,0), (79947000,33366985291174,1),
  (80287200,9855664207924,1), (80458391,27955901590202,1), (80627400,65746611695299,1), (82159391,19706315245202,1), (82328400,27592274849674,1), (83349000,36460580170549,1),
  (83860391,11456728900202,1), (84029400,68840206574674,0), (85390200,54197190812299,0), (85561391,3207142555202,1), (86751000,39554175049924,0), (87262391,74359824780827,0),
  (88452000,1399838204299,1), (88792200,57290785691674,0), (88963391,66110238435827,0), (89132400,33779464608424,0), (90493200,19136448846049,1), (90664391,57860652090827,0),
  (91854000,4493433083674,0), (92194200,60384380571049,1), (92365391,49611065745827,0), (92534400,36873059487799,0), (94066391,41361479400827,1), (94235400,78120991212799,1),
  (95256000,7587027963049,0), (95767391,33111893055827,1), (96957000,48834959688049,1), (97468391,24862306710827,0), (97637400,1812317521549,1), (98998200,66571570329799,1),
  (99169391,16612720365827,0), (99338400,43060249246549,1), (100870391,8363134020827,1), (102060000,13774217721799,0), (102571391,113547675827,0), (102740400,46153844125924,1),
  (104101200,31510828363549,0), (104272391,71266229901452,0), (104441400,7999507280299,1), (105973391,63016643556452,0), (107163000,58115744326174,1), (107503200,34604423242924,1),
  (107674391,54767057211452,0), (107843400,11093102159674,0), (109375391,46517470866452,0), (109544400,52341033884674,0), (110565000,61209339205549,0), (110905200,37698018122299,0),
  (111076391,38267884521452,0), (112266000,23055002359924,0), (112606200,78945949847299,0), (113967000,64302934084924,1), (114307200,40791613001674,1), (114478391,21768711831452,0),
  (114647400,17280291918424,0), (115668000,26148597239299,0), (116179391,13519125486452,1), (116348400,58528223643424,0), (117880391,5269539141452,1), (119581391,76422221367077,0),
  (120771000,70490123843674,1), (121111200,46978802760424,0), (121282391,68172635022077,0), (122472000,32335786998049,0), (122812200,8824465914799,0), (122983391,59923048677077,1),
  (123152400,64715413402174,1), (124173000,73583718723049,0), (124513200,50072397639799,1), (124684391,51673462332077,1), (126214200,11918060794174,1), (126385391,43423875987077,1),
  (126554400,67809008281549,1), (127575000,76677313602424,1), (128086391,35174289642077,1), (128255400,29654671435924,0), (129787391,26924703297077,0), (129956400,70902603160924,1),
  (130977000,368639911174,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 251411917147, [
  (18712091,103407400234106,1), (19901700,91858215580522,1), (21432600,69802703852272,1), (23304791,35930636629856,0), (27556200,107690142316147,1), (30618000,63579118859647,0),
  (41675591,18242552966606,1), (42865200,13244510410522,1), (45927000,95242972330897,0), (46268291,76875274739231,1), (52050600,7020925417897,0), (53581500,111074899066522,1),
  (58174200,44908363881772,0), (65828700,60740290617397,1), (73824491,50343149244356,0), (75014100,54516705624772,0), (88792200,108236070824272,1), (92195291,32655065581106,1),
  (110566091,14966981917856,0), (111755700,29622365654272,1), (115158791,73599703690481,0), (119751491,6122940086231,0), (120941100,23398780661647,0), (122472000,1343268933397,0),
  (130126500,17175195669022,0), (133529591,55911620027231,0), (136250100,55062634132897,1), (138122291,114544341799856,0), (142714991,47067578195606,1), (143904600,70894560868522,1),
  (150028200,108781999332397,0), (156493091,96856258136606,0), (160744500,80502902611522,0), (179456591,11691410869106,1), (184049291,70324132641731,0), (188641991,2847369037481,0),
  (202420091,52636048978481,1), (203609700,93496001104897,1), (205140600,71440489376647,0), (206671500,49384977648397,0), (207012791,111268770751106,1), (211605491,43792007146856,1),
  (226573200,14882295934897,0), (228104100,118936269583522,0), (234227700,30714222670522,1), (235758600,8658710942272,1), (241882200,46546149406147,1), (249536700,62378076141772,1),
  (252939791,67048561592981,1), (260253000,34098979420897,0), (271310591,49360477929731,0), (275903291,107993199702356,1), (280495991,40516436098106,1), (281685600,103650271356022,1),
  (290871000,97426686363397,1), (294274091,90305116039106,0), (298866791,22828352434856,1), (303459491,81461074207481,0), (310772700,62924004649897,1), (317237591,5140268771606,0),
  (321830291,63772990544231,1), (326422991,122405712316856,0), (340201091,46084906880981,0), (342921600,104196199864147,1), (349045200,15974152951147,1), (349386491,37240865049356,1),
  (358230600,9750567958522,0), (363164591,87029544990356,1), (364354200,47638006422397,1), (365885100,25582494694147,0), (372349991,78185503158731,0), (373539600,41414421429772,0),
  (379663200,79301859893647,0), (386128091,1864697722856,1), (387317700,95133786629272,0), (395313491,119130141268106,0), (396503100,88910201636647,1), (402626700,688154723647,1),
  (405688500,82686616644022,1), (410281200,16520081459272,0), (413684291,101442057604856,0), (418276991,33965294000606,1), (420997500,114350470115272,0), (432055091,83753973941606,1),
  (443961000,35736764945272,0), (451615500,51568691680897,1), (455018591,124698612050981,0), (457739100,89456130144772,1), (464203991,115854570219356,0), (466924500,83232545152147,1),
  (471517200,17066009967397,1), (477982091,39533764783481,1), (482233500,114896398623397,0), (482574791,98166486556106,1), (487167491,30689722951856,1), (502135200,80393716909897,0),
  (503666100,58338205181647,0), (518975100,90002058652897,1), (525098700,1780011739897,1), (526629600,105833985388522,1), (534284100,121665912124147,0), (546872591,36258193734731,0),
  (555716700,65107718682397,0), (557247600,43052206954147,0), (566433000,36828621961522,1), (574428791,9726068239856,0), (597392291,50670706349231,0), (601984991,109303428121856,0),
  (603174600,11934281991022,0), (615763091,32982622685981,0), (618483600,43598135462272,0), (624948491,24138580854356,1), (627669000,37374550469647,1), (632261700,97317500661772,0),
  (638726591,73927260795356,1), (643319291,6450497191106,1), (650632500,84870330676522,1), (661690091,114871898904731,1), (662879700,34535722227397,1), (664410600,12480210499147,0),
  (670875491,106027857073106,0), (679719600,44144063970397,0), (684653591,29707051637231,0), (685843200,82031502434272,0), (687374100,59975990706022,1), (688905000,37920478977772,1),
  (689246291,88339773409856,0), (707617091,70651689746606,1), (710337600,107471770912897,1), (716802491,61807647914981,0), (717992100,123303697648522,1), (724115700,35081650735522,1),
  (727177500,117080112655897,0), (735173291,44119564251731,0), (739765991,102752286024356,1), (753544091,26431480588481,0), (754733700,98409357678022,1), (758136791,85064202361106,1),
  (762729491,17587438756856,0), (763919100,92185772685397,0), (765450000,70130260957147,1), (770042700,3963725772397,0), (779228100,123849626156647,1), (781100291,126008840470481,1),
  (799471091,108320756807231,0), (803722500,23180409258397,1), (804063791,40843993202981,0), (808656491,99476714975606,1), (811377000,39012335994022,1), (822434591,23155909539731,0),
  (823624200,114787212921772,1), (825155100,92731701193522,0), (827027291,81788631312356,0), (831619991,14311867708106,0), (845398091,64100547649106,0), (849649500,118171969672147,0),
  (854583491,55256505817481,1), (869551200,83669287958647,1), (877205700,99501214694272,0), (877546991,96201143926856,1), (884860200,115333141429897,0), (892514700,5055582788647,1),
  (895917791,78513060263606,0), (900510491,11036296659356,1), (915478200,52551362995522,1), (924663600,46327778002897,1), (937252091,101769614709731,1), (941844791,34292851105481,1),
  (946437491,92925572878106,0), (947627100,93823558209772,1), (960215591,16604767442231,0), (964808291,75237489214856,0), (983179091,57549405551606,1), (984368700,68929218239272,1),
  (985899600,46873706511022,0), (987771791,116182127324231,1), (992023200,84761144974897,0), (992364491,48705363719981,1), (995085000,40650121518397,1), (1001208600,78537559982272,1),
  (1006142591,98494043660981,0), (1007332200,116424998446147,1), (1008863100,94369486717897,1), (1010394000,72313974989647,0), (1010735291,31017280056731,0), (1018048500,88145901725272,1),
  (1029106091,13329196393481,1), (1030295700,37811293276147,1), (1031826600,15755781547897,0), (1037950200,53643220011772,1), (1038291491,4485154561856,1), (1041012000,9532196555272,0),
  (1045604700,69475146747397,0), (1056662291,112906556275481,1), (1061254991,45429792671231,0), (1075033091,95218472612231,0), (1076222700,6693368313022,1), (1079625791,27741709007981,0),
  (1091531700,38357221784272,1), (1094593500,120355683704647,0), (1097996591,10053625344731,1), (1107181991,1209583513106,0), (1108371600,47965563527272,0), (1109902500,25910051799022,1),
  (1114495200,85853001991147,1), (1120960091,50998263454106,1), (1130145491,42154221622481,1), (1132866000,73405832005897,1), (1148516291,24466137959231,1), (1152767700,38903150292397,0),
  (1155829500,120901612212772,0), (1161953100,32679565299772,0), (1166887091,6778054295981,0), (1168076700,70567003763647,0), (1176072491,124043497841231,0), (1178793000,42287907042772,1),
  (1183385700,102230857234897,0), (1191040200,118062783970522,0), (1201756500,89783687249647,1), (1206349200,23617152064897,0), (1221999491,79823288683106,0), (1224720000,11169982079647,1),
  (1240370291,62135205019856,1), (1255338000,74497689022147,0), (1258741091,44447121356606,1), (1261461600,112385127486022,1), (1267926491,35603079524981,0), (1286297291,17914995861731,0),
  (1290889991,76547717634356,1), (1293610500,27547837323397,1), (1304668091,226912198481,0), (1305857700,103322714251147,1), (1307388600,81267202522897,0), (1309260791,58859633971106,1),
  (1313512200,119154640986772,1), (1313853491,117492355743731,0), (1316574000,75043617530272,1), (1327631591,41171550307856,0), (1328821200,24709009081147,0), (1330352100,2653497352897,1),
  (1332224291,99804272080481,1), (1344130200,56372862552397,1), (1351784700,72204789288022,1), (1353315600,50149277559772,0), (1359780491,73272146585606,0), (1367093700,103868642759272,0),
  (1370155500,59757619302772,1), (1378151291,55584062922356,0), (1382743991,114216784694981,0), (1396522091,37895979259106,1), (1397711700,41086864324897,0), (1401114791,96528701031731,0),
  (1405707491,29051937427481,0), (1408428000,12807767604022,0), (1416082500,28639694339647,1), (1428670991,69996575536856,0), (1429860600,82359059539147,0), (1431391500,60303547810897,0),
  (1442449091,119785255477856,0), (1447041791,52308491873606,1), (1454355000,107799328017772,0), (1465412591,34620408210356,0), (1468133100,35409207840397,1), (1474597991,25776366378731,0),
  (1483442100,67073061311647,0), (1488376091,75565046319731,0), (1491096600,82904988047272,0), (1492627500,60849476319022,1), (1492968791,8088282715481,0), (1497561491,66721004488106,1),
  (1500282000,76681403054647,0), (1520524991,107665642597481,1), (1521714600,20123209612897,1), (1523245500,124177183261522,0), (1530900000,13899624620272,0), (1538895791,89977558934231,1),
  (1543488491,22500795329981,1), (1557266591,72289475270981,1), (1558456200,121338355019272,0), (1567641600,115114770026647,1), (1569172500,93059258298397,0), (1576827000,108891185034022,1),
  (1580230091,113234113380356,1), (1589415491,104390071548731,1), (1603193591,28069266112856,0), (1607786291,86701987885481,1), (1615099500,61941333335272,1), (1626157091,69013904222231,0),
  (1627346700,11606724886147,1), (1628877600,115660698534772,1), (1635001200,27438651621772,1), (1638063000,109437113542147,0), (1649120591,109958542331606,0), (1650310200,59102505093022,0),
  (1653713291,42481778727356,1), (1658305991,101114500499981,1), (1659495600,52878920100397,0), (1661026500,30823408372147,0), (1665619200,90766358564272,0), (1672084091,24793695064106,1),
  (1673273700,106598285299897,1), (1680928200,122430212035522,1), (1681269491,15949653232481,0), (1691644500,94151115314647,0), (1696237200,27984580129897,1), (1699640291,124371054946106,1),
  (1706953500,125814968785897,1), (1718011091,106682971282856,1), (1719200700,75480360336772,1), (1722603791,39206207678606,0), (1727196491,97838929451231,1), (1729917000,47201263615897,0),
  (1737571500,63033190351522,0), (1740974591,21518124015356,1), (1743695100,100920628815397,0), (1750159991,12674082183731,1), (1752880500,94697043822772,0), (1763938091,62462762124731,0),
  (1768189500,251411917147,1)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (126109485376875, 294502952494, [
  (3403091,78910143237437,1), (4592700,100526977044244,1), (15650291,124658952218312,1), (18370800,22895943188869,0), (22963500,123128417280619,0), (26366591,54343360371812,1),
  (30959291,24208106723312,1), (38613791,100092169352687,1), (40144691,90047084803187,0), (41334300,19620372140119,0), (47799191,39821662055687,0), (64639091,55435217388062,0),
  (68890500,116577275183119,0), (72293591,5209794640562,0), (73483200,90700263897994,1), (87261300,13069230042619,0), (91854000,113301704134369,1), (96446700,87424692849244,0),
  (110224800,9793658993869,1), (114817500,110026133085619,0), (116689691,92230798835687,1), (125875091,31960291538687,0), (130467791,1825037890187,0), (133188300,6518087945119,0),
  (137781000,106750562036869,1), (142373700,80873550751744,1), (147307691,17438593222562,0), (156151800,3242516896369,1), (171802091,108936211184312,0), (176394791,78800957535812,0),
  (188300700,74322408654244,1), (194765591,84369428318687,1), (199358291,54234174670187,0), (202078800,122800860175744,0), (208543691,120073152750062,1), (211264200,71046837605494,0),
  (214667291,79892814552062,0), (225042300,119525289126994,0), (225383591,9577222705562,1), (229635000,93648277841869,1), (229976291,105551454433937,0), (231507191,95506369884437,0),
  (233038091,85461285334937,1), (234227700,67771266556744,1), (246816191,121165009766312,0), (248005800,116249718078244,1), (248347091,111119925216812,1), (252598500,90372706793119,0),
  (268248791,106643311450187,1), (275562000,87097135744369,0), (292743191,72031444035062,0), (303118200,57944553410494,1), (308052191,97690083916937,0), (315706691,47464661169437,0),
  (316896300,106423004931994,1), (324892091,113303639249312,0), (339859800,103147433883244,1), (344452500,77270422598119,1), (347855591,88736856383687,1), (349045200,51393411312994,0),
  (352448291,58601602735187,0), (360102791,8376179987687,1), (362823300,99871862834494,0), (367757291,84260242617062,1), (369288191,74215158067562,0), (372008700,48117840264244,0),
  (375411791,34034819869562,1), (385786800,96596291785744,1), (390379500,70719280500619,0), (393782591,39603290652437,0), (394972200,44842269215494,0), (408750300,93320720736994,1),
  (417935700,41566698166744,0), (431713800,90045149688244,1), (438178691,514809470687,0), (453487691,26173449352562,1), (459270000,60892567354369,1), (463862700,35015556069244,0),
  (476451191,1606666486937,1), (486826200,31739985020494,0), (497883791,113194453547687,1), (500604300,80218436541994,1), (505197000,54341425256869,1), (507069191,52923946250687,0),
  (508600091,42878861701187,0), (509789700,28464413971744,0), (516254591,118762924330562,0), (520847291,88627670682062,0), (523567800,76942865493244,0), (528501791,38402247934562,0),
  (530032691,28357163385062,1), (532753200,25188842922994,1), (536156291,114286310563937,0), (543810791,64060887816437,1), (546531300,73667294444494,1), (551124000,47790283159369,0),
  (555716700,21913271874244,0), (562181591,69629358599312,0), (568305191,29449020401312,0), (569836091,19403935851812,1), (577490591,95287998481187,0), (578680200,18637700825494,0),
  (598923191,80766300165062,0), (600454091,70721215615562,1), (608108591,20495792868062,1), (612701291,116470024596437,1), (620014500,37963570013119,1), (624607200,12086558727994,0),
  (637195691,81858157181312,1), (638385300,60565010249494,1), (647570700,8810987679244,1), (661348800,57289439200744,1), (667813691,7065951568187,1), (669344591,123130352395562,1),
  (670534200,5535416630494,0), (673937291,92995098747062,0), (690777191,108608654079437,1), (693497700,2259845581744,0), (696900791,68428315881437,1), (704555291,18202893133937,1),
  (711868500,24861285818119,1), (713740691,84041871213812,1), (716461200,125093759909869,1), (722926091,23771363916812,0), (727518791,119745595645187,0), (730239300,47462726054494,1),
  (730580591,99655426546187,1), (734832000,21585714769369,1), (738235091,49430003798687,0), (739424700,121818188861119,1), (757795500,18310143720619,1), (759667691,34908305482562,1),
  (761198591,24863220933062,1), (768853091,100747283562437,0), (774976691,60566945364437,1), (776166300,40911583956994,0), (780759000,15034572671869,1), (785351700,115267046763619,1),
  (796409291,46045247048312,0), (808315200,111991475714869,1), (822093300,34360441859494,0), (830089091,77272357713062,0), (834681791,47137104064562,0), (837743591,27046934965562,1),
  (843867191,112976082144437,0), (849990791,72795743946437,0), (851521691,62750659396937,0), (857645291,22570321198937,0), (868361591,78364214729312,0), (872954291,48228961080812,1),
  (874485191,38183876531312,1), (877205700,102164762568619,1), (883670591,104022854611187,1), (890983800,24533728713244,0), (895576500,124766202804994,1), (898979591,3572009116187,1),
  (900169200,98889191519869,1), (911226791,49320818097062,0), (913947300,21258157664494,1), (918540000,121490631756244,1), (920412191,115159796176937,1), (929597591,54889288879937,1),
  (941503500,118215060707494,1), (946096200,92338049422369,1), (951030191,40367590563812,1), (969059700,89062478373619,0), (982837800,11431444518244,1), (987430500,111663918609994,0),
  (990833591,31414363030562,1), (995426291,1279109382062,1), (998488091,107298425659937,1), (1004611691,67118087461937,1), (1010735291,26937749263937,0), (1012266191,16892664714437,0),
  (1014986700,82511336276119,1), (1018389791,102821811893312,1), (1026044291,52596389145812,1), (1028764800,4880302420744,1), (1036760591,108390282676187,1), (1037950200,79235765227369,0),
  (1049007791,28029606280187,1), (1052069591,7939437181187,0), (1056321000,101837205463744,1), (1059724091,83823499810562,1), (1060913700,75960194178619,0), (1074691800,124438645700119,1),
  (1081156691,69301801494437,0), (1082687591,59256716944937,1), (1094934791,105005525925812,0), (1097655300,121163074651369,1), (1102248000,95286063366244,1), (1119429191,70393658510687,0),
  (1120618800,117887503602619,1), (1125211500,92010492317494,1), (1128614591,10123151213687,1), (1129804200,66133481032369,1), (1140861791,55871960194562,1), (1143582300,114611932553869,0),
  (1150047191,121710938274437,0), (1151578091,111665853724937,1), (1156170791,81530600076437,0), (1159232591,61440430977437,0), (1163825291,31305177328937,0), (1165356191,21260092779437,1),
  (1171479791,107189239958312,1), (1173010691,97144155408812,0), (1175731200,59582338934869,1), (1186788791,6738394463312,1), (1189509300,108060790456369,0), (1195974191,72577372543187,0),
  (1198694700,56306767886119,1), (1205159591,12306865246187,0), (1211283191,98236012425062,0), (1212814091,88190927875562,0), (1217065500,78908208122494,1), (1220468591,37965505128062,1),
  (1221658200,53031196837369,1), (1232715791,83714314108937,1), (1240029000,75632637073744,0), (1243432091,13398722262437,0), (1255679291,59147531243312,0), (1262992500,72357066024994,1),
  (1272519191,74761086575687,0), (1281363300,94958506261369,1), (1285956000,69081494976244,1), (1289359091,90374641908062,1), (1290548700,43204483691119,0), (1297013591,40149219160562,1),
  (1304326800,91682935212619,0), (1312322591,65807859042437,0), (1316915291,35672605393937,1), (1319977091,15582436294937,0), (1327290300,88407364163869,0), (1332224291,61331245275812,0),
  (1336475700,36653341593619,1), (1347533291,86989885157687,0), (1350253800,85131793115119,0), (1350595091,66899716058687,0), (1354846500,59254781829994,1), (1358249591,16674293311187,1),
  (1359439200,33377770544869,1), (1373558591,42332933193062,1), (1377810000,55979210781244,1), (1381213091,118216995822437,0), (1382402700,30102199496119,1), (1393460291,37856319426437,1),
  (1404176591,93650212956812,1), (1416423791,13289536560812,0), (1417954691,3244452011312,1), (1419144300,75305079968869,1), (1423737000,49428068683744,1), (1428329700,23551057398619,1),
  (1433263691,28903091893187,1), (1439387291,114832239072062,0), (1440918191,104787154522562,0), (1442107800,72029508920119,0), (1450103591,44516647225562,1), (1451293200,20275486349869,1),
  (1462350791,90265456206437,1), (1465071300,68753937871369,0), (1469664000,42876926586244,0), (1474256700,16999915301119,0), (1477659791,115924096088312,1), (1480721591,95833926989312,0),
  (1485314291,65698673340812,0), (1488034800,65478366822619,0), (1497220200,13724344252369,1), (1510998300,62202795773869,1), (1511339591,21041721376187,0), (1515591000,36325784488744,0),
  (1515932291,117015953104562,0), (1517463191,106970868555062,1), (1518994091,96925784005562,1), (1526648591,46700361258062,0), (1532772191,6520023060062,1), (1538554500,33050213439994,1),
  (1541957591,72359001139937,1), (1543147200,7173202154869,1), (1556925300,55651653676369,1), (1561518000,29774642391244,1), (1564921091,47792218274312,0), (1572575591,123676280903687,1),
  (1578699191,83495942705687,0), (1579888800,52376082627619,0), (1584481500,26499071342494,1), (1589074200,622060057369,1), (1600131791,68974244389562,0), (1602852300,49100511578869,1),
  (1607445000,23223500293744,0), (1612037700,123455974385494,1), (1625815800,45824940530119,0), (1630408500,19947929244994,0), (1632280691,110246439603812,0), (1633811591,100201355054312,1),
  (1648779300,42549369481369,1), (1655244191,85679656738187,0), (1669022291,121383381169562,1), (1671742800,39273798432619,1), (1676335500,13396787147494,0), (1676676791,71157958422062,0),
  (1678207691,61112873872562,0), (1679738591,51067789323062,1), (1680928200,113629261239244,0), (1691985791,96816598303937,1), (1694706300,35998227383869,1), (1702702091,26501006457437,0),
  (1703891700,110353690190494,1), (1714949291,72249815438312,1), (1722262500,6845645049994,0), (1724134691,11979308141312,0), (1725665591,1934223591812,0), (1739443691,37637948023187,0),
  (1740633300,29447085286369,0), (1745226000,3570074001244,0), (1749818700,103802548092994,1), (1754752691,63296587905062,0), (1760876291,23116249707062,0), (1762407191,13071165157562,1),
  (1768189500,294502952494,0)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (126109485376875, 2322361448117, [
  (6464891,124501155146041,1), (7654500,7781646529367,1), (22963500,18700216691867,0), (24835691,46215007080916,0), (29428391,121225584097291,1), (45927000,35078071935617,1),
  (47799191,42939436032166,1), (53581500,40537357016867,0), (68890500,51455927179367,0), (70762691,39663864983416,0), (89133491,87487202295166,0), (93726191,36388293934666,0),
  (98318891,111398870951041,0), (99508500,73293067504367,0), (112096991,84211631246416,0), (114817500,84211637666867,0), (130126500,95130207829367,0), (135060491,80936060197666,0),
  (137781000,100589492910617,0), (144245891,104847728853541,1), (145435500,106048777991867,0), (158023991,77660489148916,0), (160744500,116967348154367,1), (162616691,26561580788416,1),
  (167209391,101572157804791,1), (168399000,122426633235617,0), (185580191,23286009739666,1), (190172891,98296586756041,0), (191362500,12695003102492,0), (199017000,18154288183742,0),
  (206671500,23613573264992,1), (214326000,29072858346242,0), (221980500,34532143427492,0), (226914491,67833776002666,1), (229635000,39991428508742,0), (231507191,16734867642166,1),
  (236099891,91745444658541,0), (249877991,64558204953916,0), (252598500,56369283752492,1), (259063391,88469873609791,0), (260253000,61828568833742,0), (272841491,61282633905166,1),
  (275562000,72747138996242,1), (277434191,10183725544666,1), (282026891,85194302561041,0), (295804991,58007062856416,0), (304990391,81918731512291,1), (318768491,54731491807666,1),
  (321489000,105502849483742,1), (323361191,3632583447166,1), (329143500,110962134564992,1), (346324691,357012398416,1), (350917391,75367589414791,1), (364695491,48180349710166,1),
  (367416000,12149074594367,0), (369288191,123190926726541,1), (375070500,17608359675617,1), (382725000,23067644756867,1), (387658991,44904778661416,0), (390379500,28526929838117,1),
  (392251691,119915355677791,0), (396844391,68816447317291,1), (410622491,41629207612666,0), (413343000,44904785081867,1), (415215191,116639784629041,0), (419807891,65540876268541,0),
  (420997500,50364070163117,1), (433585991,38353636563916,1), (438178691,113364213580291,0), (451615500,72201210488117,1), (456549491,35078065515166,1), (459270000,77660495569367,0),
  (466924500,83119780650617,0), (479512991,31802494466416,0), (482233500,94038350813117,0), (484105691,106813071482791,0), (488698391,55714163122291,1), (489888000,99497635894367,1),
  (502476491,28526923417666,0), (505197000,110416206056867,1), (511661891,52438592073541,0), (512851500,115875491138117,1), (520506000,121334776219367,1), (530032691,100261929385291,1),
  (535815000,6143861004992,1), (548403491,21975781320166,1), (552996191,96986358336541,1), (557588891,45887449976041,0), (566433000,27981001329992,0), (575959691,93710787287791,1),
  (580552391,42611878927291,0), (581742000,38899571492492,1), (594330491,15424639222666,1), (597051000,49818141654992,1), (598923191,90435216239041,1), (612360000,60736711817492,0),
  (617293991,12149068173916,0), (620014500,66195996898742,0), (627669000,71655281979992,0), (642978000,82573852142492,1), (644850191,83884074141541,1), (649442891,32785165781041,1),
  (663220991,5597926076416,0), (665941500,98951707386242,0), (667813691,80608503092791,0), (672406391,29509594732291,1), (686184491,2322355027666,0), (688905000,115329562629992,1),
  (690777191,77332932044041,1), (696559500,120788847711242,0), (709147991,125156269355791,0), (711868500,5597932496867,1), (713740691,74057360995291,0), (718333391,22958452634791,1),
  (732111491,121880698307041,1), (734832000,21975787740617,0), (742486500,27435072821867,0), (750141000,32894357903117,1), (757795500,38353642984367,0), (764260391,16407310537291,0),
  (773104500,49272213146867,1), (778038491,115329556209541,1), (787223891,13131739488541,0), (788413500,60190783309367,1), (801001991,112053985160791,0), (803722500,71109353471867,1),
  (805594691,60955076800291,0), (810187391,9856168439791,1), (811377000,76568638553117,1), (823965491,108778414112041,1), (826686000,87487208715617,1), (828558191,57679505751541,1),
  (834340500,92946493796867,0), (849649500,103865063959367,1), (851521691,54403934702791,1), (857304000,109324349040617,1), (864958500,114783634121867,0), (872613000,120242919203117,1),
  (879077891,29455293541,0), (887922000,5052003988742,0), (892855991,98951700965791,1), (903231000,15970574151242,1), (915819491,95676129917041,0), (920412191,44577221556541,1),
  (925004891,119587798572916,1), (938782991,92400558868291,1), (941503500,43266999557492,1), (947968391,116312227524166,0), (949158000,48726284638742,1), (961746491,89124987819541,1),
  (964467000,59644854801242,0), (966339191,38026079459041,0), (970931891,113036656475416,1), (984709991,85849416770791,0), (987430500,76022710044992,0), (993895391,109761085426666,1),
  (995085000,81481995126242,0), (1007673491,82573845722041,0), (1010394000,92400565288742,0), (1018048500,97859850369992,1), (1033357500,108778420532492,1), (1035229691,28199366312791,1),
  (1039822391,103209943329166,0), (1048666500,119696990694992,1), (1056321000,125156275776242,1), (1062785891,99934372280416,0), (1063975500,4506075480617,0), (1076563991,72747132575791,1),
  (1081156691,21648224215291,0), (1085749391,96658801231666,0), (1099527491,69471561527041,1), (1102248000,31802500886867,1), (1108712891,93383230182916,0), (1122490991,66195990478291,0),
  (1125211500,48180356130617,1), (1127083691,15097082117791,0), (1131676391,90107659134166,0), (1132866000,53639641211867,0), (1148175000,64558211374367,1), (1154639891,86832088085416,1),
  (1155829500,70017496455617,1), (1163484000,75476781536867,1), (1171138500,80936066618117,1), (1178793000,86395351699367,0), (1186447500,91854636780617,1), (1195974191,5270368971541,0),
  (1200566891,80280945987916,0), (1214344991,53093706283291,0), (1217065500,113691777105617,1), (1223530391,77005374939166,0), (1224720000,119151062186867,1), (1232374500,124610347268117,1),
  (1237308491,49818135234541,1), (1240029000,3960146972492,1), (1246493891,73729803890416,0), (1262992500,20338002216242,1), (1269457391,70454232841666,1), (1270647000,25797287297492,1),
  (1285956000,36715857459992,0), (1287828191,118277570153416,0), (1292420891,67178661792916,0), (1293610500,42175142541242,1), (1306198991,39991422088291,1), (1308919500,53093712703742,1),
  (1310791691,115001999104666,0), (1315384391,63903090744166,0), (1316574000,58552997784992,0), (1324228500,64012282866242,1), (1331883000,69471567947492,1), (1333755191,111726428055916,1),
  (1339537500,74930853028742,0), (1352125991,33440279990791,0), (1354846500,85849423191242,1), (1356718691,108450857007166,1), (1361311391,57351948646666,1), (1370155500,96767993353742,0),
  (1377810000,102227278434992,0), (1384274891,54076377597916,0), (1385464500,107686563516242,1), (1393119000,113145848597492,1), (1398052991,26889137893291,1), (1400773500,118605133678742,1),
  (1416082500,3414218464367,0), (1423737000,8873503545617,1), (1431391500,14332788626867,0), (1446700500,25251358789367,1), (1453165391,44249664451666,1), (1454355000,30710643870617,0),
  (1466943491,17062424747041,1), (1469664000,41629214033117,1), (1471536191,92073001763416,1), (1476128891,40974093402916,1), (1477318500,47088499114367,0), (1484973000,52547784195617,1),
  (1489906991,13786853698291,1), (1492627500,58007069276867,0), (1494499691,88797430714666,1), (1500282000,63466354358117,1), (1515591000,74384924520617,0), (1517463191,85521859665916,1),
  (1522055891,34422951305416,0), (1530900000,85303494683117,0), (1545019391,31147380256666,0), (1546209000,96222064845617,0), (1558797491,3960140552041,1), (1563390191,78970717568416,1),
  (1584481500,123518490251867,0), (1590946391,24596238159166,1), (1604724491,123518483831416,0), (1613909891,21320667110416,0), (1615099500,19246145199992,0), (1630408500,30164715362492,1),
  (1632280691,69144004422166,1), (1636873391,18045096061666,0), (1638063000,35624000443742,1), (1645717500,41083285524992,1), (1650651491,116967341733916,1), (1668681000,57461140768742,1),
  (1673614991,113691770685166,1), (1676335500,62920425849992,0), (1678207691,62592862324666,1), (1691644500,73838996012492,0), (1696578491,110416199636416,0), (1699299000,79298281093742,0),
  (1701171191,59317291275916,0), (1705763891,8218382915416,0), (1706953500,84757566174992,0), (1714608000,90216851256242,0), (1719541991,107140628587666,1), (1737571500,106594706499992,0),
  (1745226000,112053991581242,1), (1751690891,1667240817916,1), (1752880500,117513276662492,0), (1765468991,100589486490166,1), (1768189500,2322361448117,0)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (238206805711875, 777596807513, [
  (1360800,12739497007763,1), (2552591,173152359532324,1), (3402000,30682347308138,1), (4253591,66938935340449,0), (4593791,236261695071574,1), (5783400,170719075514513,1),
  (7655591,92718892668574,1), (8164800,72548998009013,1), (8505000,194642875915013,1), (9185400,200623826015138,0), (9696791,155828228207824,0), (10717391,187382895977449,0),
  (10886400,96472798409513,1), (11907000,224547626415638,1), (12758591,12285425804824,0), (13608000,120396598810013,1), (14119391,213162853305574,0), (14799791,75394761344074,0),
  (16160591,38065383132949,0), (16500791,207388142864074,0), (17690400,156282299410763,0), (18201791,101174718672199,0), (18711000,46150321705013,1), (19902791,233168100192199,1),
  (22964591,89625297789199,0), (26875800,117921722906513,1), (27216000,1808795100638,0), (27727391,78075876906199,1), (27896400,7789745200763,1), (31298400,37694495701388,1),
  (32830391,235849215754324,0), (34020000,61618296101888,0), (34871591,60751745581699,1), (35721000,195674074208138,1), (37081800,207635974408388,0), (39123000,225578824708763,0),
  (39974591,218525084429824,1), (40314791,149641038449074,1), (42525000,17276769497513,0), (43885800,29238669697763,1), (44226000,151332547603763,1), (44906400,157313497703888,0),
  (45077591,138091617566074,0), (45586800,163294447804013,0), (46438391,100762239354949,1), (47628000,181237298104388,1), (48308400,187218248204513,1), (48479591,163871574894199,1),
  (50180591,57658150702324,1), (51710400,217122998705138,1), (52221791,120767486241574,0), (53411400,112971971099513,0), (54432000,2839993393763,0), (55792800,14801893594013,0),
  (56644391,178102111339324,1), (58685591,3004641166699,0), (60895800,178762422200888,1), (63448391,229662025995574,1), (65829791,223887315554074,0), (65998800,104516145095888,1),
  (67019400,232590973102013,0), (67530791,117673891362199,0), (68551391,149228559131824,0), (68720400,128439945496388,0), (69231791,11460467170324,1), (70252391,43015134939949,0),
  (70592591,212337894671074,0), (70932791,143453848690324,0), (72802800,164325646097138,0), (73654391,68795092268074,1), (74844000,182268496397513,1), (75695591,131904427807324,1),
  (76204800,194230396597763,1), (77225400,84098418892013,0), (78757391,226568431116199,0), (79097591,157684385135449,1), (79947000,108022219292513,1), (82159391,14141582732449,0),
  (82328400,9852141787013,1), (84029400,143907919893263,1), (85561391,39921540060574,1), (85901591,209244299791699,0), (86410800,45737842387763,1), (87431400,173812670393888,1),
  (87942791,34146829619074,1), (89132400,69661642788263,0), (89812800,75642592888388,1), (90153000,197736470794388,0), (91513800,209698370994638,0), (92365391,91481454716824,1),
  (96447791,217700125795324,0), (96616800,135452093889638,0), (97468391,11047987853074,1), (98317800,31301066284013,1), (99338400,159375894290138,0), (102740400,189280644790763,0),
  (103251791,31053234739699,0), (104272391,62607902509324,1), (104952791,163046616259699,1), (105462000,213204445191263,0), (106653791,56833192067824,1), (107163000,109053417585638,0),
  (108523800,121015317785888,1), (109375391,220381241357449,1), (109715591,151497195376699,1), (110565000,138958168086263,0), (111756791,214606530915949,0), (112946400,40788090580763,0),
  (114478391,139947774493699,0), (114818591,71063728512949,1), (115668000,64711890981263,0), (116348400,70692841081388,1), (118049400,204748619187638,1), (119070000,94616641481888,0),
  (119921591,228837067361074,0), (121282391,191507689149949,0), (123152400,130502342082638,0), (124684391,217287646478074,1), (125533800,32332264577138,0), (127234800,166388042683388,1),
  (128086391,4860798094324,0), (134038800,226197543684638,1), (134379000,110084615878763,1), (134890391,56420712750574,1), (135059400,116065565978888,0), (138972791,182639383829074,0),
  (139993391,214194051598699,0), (140673791,76425959637199,1), (141183000,169894116880013,0), (141694391,107980627406824,1), (142374791,208419341157199,1), (142884000,65743089274388,0),
  (146286000,95647839775013,1), (147646800,107609739975263,1), (148667400,235684567981388,0), (150199391,53327117871199,0), (152240591,116436453410449,1), (152749800,33363462870263,0),
  (153770400,161438290876388,0), (155642591,142216410738574,0), (156492000,185362091276888,1), (157343591,36002986546699,0), (157683791,205325746277824,1), (157852800,197323991477138,1),
  (158704391,236880414047449,1), (159044591,167996368066699,0), (160405391,130666989855574,0), (161085791,231105703605949,1), (161595000,111115814171888,1), (162786791,124892279414074,1),
  (164997000,141020564672513,1), (165848591,219556282722949,0), (170611391,208006861839949,0), (170780400,72755237667638,0), (173161800,212791965874013,0), (174182400,102659988168263,0),
  (174693791,96018727206574,1), (176394791,228012108726574,1), (176904000,126583788568763,0), (177415391,21359970784324,0), (177755591,190682730515449,0), (178264800,138545688769013,1),
  (179965800,34394661163388,1), (180817391,47139928112449,0), (182007000,52337511463763,1), (183198791,41365217670949,1), (183367800,64299411664013,1), (184388400,192374239670138,1),
  (185409000,82242261964388,0), (186260591,136029220979824,1), (187110000,216298040070638,0), (188301791,199138556519074,0), (188470800,228259940270888,1), (188811000,112147012465013,1),
  (189322391,230693224288699,0), (189491400,118127962565138,1), (190512000,7995984859388,1), (191363591,55595754116074,0), (192213000,142051762965638,0), (194425391,150259757424949,1),
  (196126391,44046333233074,1), (196295400,177937463566388,0), (196806791,144485046983449,1), (196975800,183918413666513,1), (197316000,67805485860638,0), (200718000,97710236361263,0),
  (201569591,132935626100449,0), (203610791,196044961639699,0), (205480800,139576887062138,0), (205821000,23463959256263,0), (208713791,115611494775949,1), (208882800,169481637562763,1),
  (210414791,9398070584074,1), (211604400,193405437963263,0), (212625000,83273460257513,1), (213816791,35178027912199,0), (213985800,95235360457763,1), (214326000,217329238363763,1),
  (215686800,229291138564013,1), (216538391,198726077201824,1), (216878591,129842031221074,1), (217728000,9027183152513,0), (218579591,23628607029199,0), (219088800,20989083352763,1),
  (220109400,149063911358888,0), (221130000,38931933653138,0), (221641391,118292610338074,0), (222831000,172987711759388,1), (223682591,181401945877324,1), (224191800,184949611959638,1),
  (224532000,68836684153763,1), (226233000,202892462260013,0), (226913400,208873412360138,1), (227084591,207181903205449,1), (229125791,32084433032824,0), (230146391,63639100802449,1),
  (230486591,232961860533574,1), (231847391,195632482322449,1), (232016400,134627135255138,0), (232696800,140608085355263,1), (237290591,46314969477949,0), (240352391,140978972786824,0),
  (241201800,96266558750888,1), (241542000,218360436656888,0), (242053391,34765548594949,1), (245624400,16039331545763,1), (246135791,160984219673449,0), (247325400,150095109652013,1),
  (248857391,86325463251199,0), (249197591,17441417270449,0), (251407800,185980810252763,1), (252259391,112105420579324,1), (253449000,203923660553138,1), (255830400,105753583047638,0),
  (258211800,7583505542138,1), (259232400,135658333548263,1), (260253000,25526355842513,0), (260764391,57451911043699,1), (260933400,31507305942638,0), (261954000,159582133948763,1),
  (262805591,120561246582949,0), (264166391,83231868371824,1), (266207591,146341203911074,0), (267568391,109011825699949,0), (268248791,209450539450324,0), (268758000,219391634950013,1),
  (270118800,231353535150263,1), (270970391,134791783028074,0), (273011591,197901118567324,0), (277774391,186351697684324,1), (280155791,180576987242824,1), (282877391,105918230820574,1),
  (284067000,234859609346888,0), (284578391,237911612340574,1), (285427800,8614703835263,0), (287128800,142670481941513,1), (287980391,25484763956824,0), (290530800,172575232442138,1),
  (291551400,62443254736388,0), (293083391,183258102804949,1), (293423591,114374056824199,0), (294273000,86367055136888,1), (294953400,92348005237013,0), (295974000,220422833243138,1),
  (297675000,116271805637513,0), (298355400,122252755737638,0), (299376000,12120778031888,0), (300227591,165933971480449,0), (300567791,97049925499699,0), (300736800,24082678232138,1),
  (301588391,128604593269324,0), (302268791,229043307019699,0), (303289391,22391169077449,1), (304138800,53987428732763,0), (308732591,111280461944824,0), (310773791,174389797484074,0),
  (310942800,113796929734013,1), (312643800,9645902128388,1), (313495391,99731041061824,1), (313664400,137720730134513,0), (317066400,167625480635138,1), (317577791,225949712140324,1),
  (320299391,151290955718074,1), (320639591,82406909737324,0), (321148800,203511181235888,1), (323701391,177070913046199,1), (324891000,117303003930638,1), (326082791,171296202604699,1),
  (328293000,147207754431263,1), (329144591,27753400201699,1), (329994000,43056726825638,1), (330674400,49037676925763,1), (331185791,90862735740949,1), (331354800,55018627025888,0),
  (332206391,122417403510574,1), (335948591,79313314857949,1), (336288791,10429268877199,0), (336457800,218979155632763,0), (337649591,211306696377949,1), (337989791,142422650397199,0),
  (339010391,173977318166824,1), (341391791,168202607725324,0), (341560800,144732878527763,0), (342412391,199757275494949,1), (344453591,24659805322324,1), (346494791,87769140861574,1),
  (349216391,13110384439324,1), (351597791,7335673997824,0), (351766800,234447130029638,0), (354319391,170883723287449,1), (354488400,20164124718263,0), (354999791,33115631325949,0),
  (356700791,165109012845949,1), (356869800,160200852924638,0), (357210000,44087925118763,1), (359762591,21566210442949,0), (362993400,214029403825763,0), (364014000,103897426120013,1),
  (365374800,115859326320263,1), (366566591,73126125099199,0), (366906791,4242079118449,1), (367075800,11708298714638,1), (367416000,133802176620638,0), (367927391,35796746888074,0),
  (368096400,139783126720763,1), (370818000,163706927121263,0), (371329391,61576704216199,1), (371669591,230899463947324,1), (372009791,162015417966574,0), (372178800,175668827321513,0),
  (373030391,193570085736199,0), (373199400,65536849615763,1), (373370591,124686039755449,0), (373710791,55801993774699,1), (374731391,87356661544324,0), (374900400,199592627722013,0),
  (375580800,205573577822138,0), (375921000,89460650016263,0), (380174591,176245954411699,0), (382215791,1148484239074,1), (384426000,45119123411888,1), (384937391,164696533528699,0),
  (385106400,51100073512013,1), (387318791,158921823087199,1), (389019791,52708398895324,1), (390040391,84263066664949,1), (390720791,184701780415324,1), (391230000,104928624413138,1),
  (392081591,147372402204199,0), (392421791,78488356223449,1), (392590800,116890524613388,0), (392931000,777596807513,0)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (2143861251406875, 1, [
  (17181191,561182116522073,1), (20242991,1994135264648573,1), (47799191,2027546089345823,1), (50860991,1316637986065448,1), (75355391,2060956914043073,1), (93726191,2083230797174573,0),
  (105973391,1383459635459948,0), (136591391,705962356876823,0), (158023991,17328136727948,1), (173332991,750510123139823,0), (188641991,1483692109551698,0), (213136391,84149786122448,0),
  (231507191,106423669253948,1), (246816191,839605655665823,1), (249877991,128697552385448,1), (274372391,873016480363073,0), (295804991,184382260214198,0), (323361191,217793084911448,0),
  (338670191,950975071323323,1), (341731991,240066968042948,0), (366226391,984385896020573,0), (415215191,329162500568948,1), (427462391,1773252590261198,0), (433585991,351436383700448,0),
  (458080391,1095755311678073,0), (488698391,418258033094948,0), (504007391,1151440019506823,0), (534625391,473942740923698,1), (549934391,1207124727335573,1), (552996191,496216624055198,1),
  (571366991,518490507186698,1), (611170391,1995991421576198,0), (614232191,1285083318295823,0), (632602991,1307357201427323,1), (687715391,1374178850821823,0), (693838991,2096223895667948,1),
  (709147991,685544630672948,0), (721395191,2129634720365198,0), (755074991,741229338501698,0), (764260391,752366280067448,0), (816310991,1530096032742323,1), (843867191,1563506857439573,0),
  (846928991,852598754159198,0), (871423391,1596917682136823,0), (874485191,886009578856448,0), (917350391,1652602389965573,0), (981648191,1730560980925823,1), (1009204391,1763971805623073,1),
  (1058193191,1108748410171448,1), (1076563991,1131022293302948,0), (1085749391,1142159234868698,1), (1137799991,1919888987543573,0), (1146985391,1931025929109323,1), (1165356191,1953299812240823,0),
  (1177603391,1253528650526198,1), (1195974191,1275802533657698,0), (1214344991,1298076416789198,1), (1238839391,2042395344766823,0), (1254148391,631716079771823,1), (1257210191,2064669227898323,1),
  (1275580991,2086943111029823,1), (1287828191,1387171949315198,0), (1303137191,2120353935727073,0), (1330693391,9903509017448,0), (1333755191,1442856657143948,0), (1336816991,731948553863573,0),
  (1364373191,765359378560823,0), (1422547391,121272924674948,1), (1459288991,165820690937948,0), (1486845191,199231515635198,1), (1489906991,1632184663761698,0), (1499092391,1643321605327448,1),
  (1514401391,232642340332448,1), (1517463191,1665595488458948,0), (1535833991,1687869371590448,1), (1560328391,288327048161198,1), (1578699191,310600931292698,1), (1581760991,1743554079419198,1),
  (1609317191,1776964904116448,0), (1652182391,399696463818698,0), (1655244191,1832649611945198,0), (1673614991,1854923495076698,0), (1685862191,1155152333362073,1), (1713418391,1188563158059323,1),
  (1719541991,1910608202905448,1), (1728727391,1921745144471198,1), (1774654391,1977429852299948,0), (1796086991,1288795632151073,0), (1811395991,2021977618562948,0), (1820581391,2033114560128698,0),
  (1835890391,622435295133698,1), (1838952191,2055388443260198,0), (1881817391,678120002962448,0), (1900188191,700393886093948,1), (1903249991,2133347034220448,1), (1918558991,722667769225448,1),
  (1930806191,22896607510823,0), (1949176991,45170490642323,0), (1973671391,789489418619948,1), (1995103991,100855198471073,1), (2022660191,134266023168323,0), (2050216391,167676847865573,1),
  (2102266991,945406600540448,1), (2111452391,956543542106198,1), (2129823191,978817425237698,0), (2157379391,1012228249934948,0), (2175750191,1034502133066448,1), (2178811991,323594029786073,0),
  (2218615391,1801094944175573,1), (2252295191,412689562312073,1), (2267604191,1145871548723948,1), (2270665991,434963445443573,0), (2328840191,1934738242964573,1), (2356396391,1968149067661823,0),
  (2371705391,557469802666823,0), (2408446991,602017568929823,1), (2417632391,613154510495573,0), (2423755991,1335199555341698,1), (2432941391,1346336496907448,0), (2451312191,1368610380038948,0),
  (2463559391,668839218324323,1), (2481930191,691113101455823,0), (2497239191,1424295087867698,1), (2524795391,1457705912564948,1), (2561536991,1502253678827948,0), (2573784191,802482517113323,0),
  (2616649391,1569075328222448,0), (2619711191,858167224942073,0), (2622772991,147259121661698,1), (2647267391,891578049639323,0), (2650329191,180669946358948,1), (2677885391,214080771056198,1),
  (2708503391,1680444743879948,1), (2729935991,991810523731073,1), (2739121391,1002947465296823,0), (2745244991,1724992510142948,1), (2754430391,1736129451708698,1), (2760553991,314313245147948,0),
  (2775862991,1047495231559823,1), (2800357391,1791814159537448,0), (2821789991,1103179939388573,1), (2846284391,1847498867366198,1), (2861593391,436819602371198,0), (2867716991,1158864647217323,0),
  (2913643991,1214549355046073,0), (2941200191,1247960179743323,0), (2944261991,537052076462948,1), (2971818191,570462901160198,1), (3005497991,1325918770703573,0), (3051424991,1381603478532323,1),
  (3060610391,1392740420098073,1), (3075919391,2125922406509948,0), (3082042991,704106199949198,0), (3094290191,4335038234573,0), (3097351991,1437288186361073,1), (3124908191,1470699011058323,0),
  (3167773391,93430570760573,0), (3183082391,826612557172448,0), (3189205991,1548657602018573,0), (3204514991,137978337023573,0), (3216762191,1582068426715823,1), (3232071191,171389161720823,1),
  (3259627391,204799986418073,0), (3262689191,1637753134544573,0), (3265750991,926845031264198,1), (3320863391,993666680658698,0), (3326986991,1715711725504823,1), (3351481391,316169402075573,1),
  (3388222991,360717168338573,0), (3397408391,371854109904323,1), (3428026391,1838218082728073,1), (3443335391,427538817733073,0), (3446397191,1860491965859573,1), (3461706191,449812700864573,0),
  (3489262391,483223525561823,0), (3526003991,527771291824823,0), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (2143861251406875, 8297246436371, [
  (14119391,1241841245190583,0), (23304791,1754140557215083,1), (30618000,1474661219260121,1), (32490191,122578617832708,0), (42865200,2061206808389621,1), (47799191,976410804540208,0),
  (61236000,797163940676996,0), (78417191,540213926548333,1), (82668600,1823618721653621,1), (91854000,119666662093871,0), (104101200,706212251223371,1), (107163000,852848648505746,0),
  (151900391,350885919930583,0), (153090000,908533356334496,0), (154962191,521652357272083,0), (176394791,1717017418662583,0), (182518391,2058550293345583,1), (185580191,85455479280208,0),
  (189831600,524308872316121,1), (197827391,768521228646208,1), (199017000,964218064163246,1), (214326000,1697400050575121,1), (226573200,140084388297746,0), (235758600,579993580144871,1),
  (257191200,1606448361121496,1), (277434191,920726096711458,0), (303118200,1662133068950246,0), (312303600,2102042260797371,0), (327612600,691362995802371,1), (335608391,2021427154793083,0),
  (349045200,1717817776778996,0), (350917391,731398090093708,0), (353979191,902164527435208,1), (381535391,295201212101833,0), (388848600,1480229690042996,1), (390720791,807500524126333,0),
  (399906191,1319799836150833,1), (406029791,1661332710833833,1), (413343000,509459616895121,0), (428652000,1242641603306996,1), (440899200,1829187192436496,0), (451956791,2078968019549458,1),
  (458080391,276639642825583,1), (461142191,447406080167083,1), (467265791,788938954850083,0), (473389391,1130471829533083,1), (476451191,1301238266874583,0), (486826200,1884871900265246,1),
  (511320600,914101827117371,1), (519316391,1548107138248708,0), (520506000,1354011018964496,0), (535815000,2087193005376371,0), (541938600,236604548534246,0), (557247600,969786534946121,1),
  (563371200,1263059329510871,1), (574428791,334180507581958,1), (578680200,1996241315922746,0), (611170391,239516504273083,0), (612360000,1465380434621996,1), (633792600,347973964191746,1),
  (635664791,1605648003005083,0), (657097391,657151812988708,1), (666282791,1169451125013208,1), (670534200,2107610731580246,1), (672406391,1510983999696208,1), (673596000,110385877455746,1),
  (679719600,403658672020496,1), (685843200,696931466585246,1), (690777191,391721372338333,1), (703024391,1074787121704333,0), (704214000,1576749850279496,0), (710337600,1870022644844246,1),
  (712209791,1587086433728833,1), (716461200,19434188002121,1), (721395191,2099385745753333,1), (727518791,297057369029458,0), (750141000,1632434558108246,0), (752013191,1663188867761458,0),
  (762388200,75118895830871,1), (773445791,714692677745083,0), (779569391,1056225552428083,1), (780759000,954937279525121,0), (782631191,1226991989769583,0), (788754791,1568524864452583,0),
  (794878391,1910057739135583,1), (796068000,1688119265936996,1), (810187391,620028674436208,1), (841995000,1743803973765746,0), (869551200,919670297900246,0), (874485191,2062262607200833,0),
  (902041391,1455299291867458,0), (920412191,336036664509583,1), (946096200,297857727145871,0), (957153791,241372661200708,1), (964467000,1177676110840121,1), (966339191,753671973225208,0),
  (987771791,1949037034615708,0), (993895391,146708657891833,0), (995085000,500178832256996,0), (1001208600,793451626821746,1), (1024513391,1854373031306833,1), (1025703000,1966542805080746,0),
  (1031826600,115954348238621,0), (1033698791,222811091924458,1), (1037950200,409227142803371,0), (1039822391,564343966607458,1), (1042884191,735110403948958,1), (1049007791,1076643278631958,1),
  (1058193191,1588942590656458,1), (1094934791,1494278587347583,1), (1101058391,1835811462030583,1), (1102248000,1344730234326371,0), (1116367391,545782397331208,1), (1119429191,716548834672708,0),
  (1154298600,1693687736719871,1), (1162294391,963417706046833,0), (1163484000,2133596928566996,0), (1175731200,576281266289621,0), (1184916600,1016190458136746,1), (1191040200,1309463252701496,0),
  (1195974191,697987265396458,1), (1217406791,1893352326786958,1), (1241901191,1115622574112083,0), (1255338000,101105092817621,0), (1276770600,1127559873794246,1), (1278642791,1020958570803208,1),
  (1292079600,1860741860206121,1), (1300075391,72462380786833,0), (1315384391,926294567494333,0), (1316574000,889971787058246,1), (1318446191,1097061004835833,1), (1322697600,1183244581622996,1),
  (1328821200,1476517376187746,1), (1333755191,1950893191543333,1), (1347192000,212474508475121,0), (1370496791,1856229188234458,1), (1377810000,1678838481298871,1), (1390057200,121522819021496,0),
  (1393119000,268159216303871,0), (1394991191,1078499435559583,0), (1416423791,130003245543208,1), (1423737000,1734523189127621,0), (1425609191,642302557567708,1), (1431732791,983835432250708,0),
  (1437856391,1325368306933708,0), (1439046000,323843924132621,1), (1440918191,1496134744275208,1), (1447041791,1837667618958208,0), (1453165391,35339242234333,1), (1497220200,966074221090871,1),
  (1500282000,1112710618373246,1), (1506405600,1405983412937996,0), (1512529200,1699256207502746,1), (1521714600,2139165399349871,1), (1527838200,288576942507746,1), (1543147200,1021758928919621,0),
  (1575637391,434412981673708,1), (1576827000,490898047618871,1), (1589074200,1077443636748371,1), (1609317191,168982541023333,1), (1613568600,106673563600496,1), (1621564391,852048290389333,0),
  (1630749791,1364347602413833,0), (1635001200,1133128344577121,0), (1639935191,1876646914438333,0), (1644186600,1573037536424246,0), (1653372000,2012946728271371,1), (1667491391,1269683599104958,1),
  (1680928200,1188813052405871,0), (1685862191,150420971747083,1), (1690113600,1628722244252996,0), (1691985791,491953846430083,0), (1711546200,511315773822746,0), (1737912791,909589155145708,0),
  (1744036391,1251122029828708,0), (1747098191,1421888467170208,1), (1760535000,713636878933871,0), (1762407191,131859402470833,0), (1772782200,1300182468063371,0), (1783839791,1327224463861333,0),
  (1789963391,1668757338544333,1), (1805272391,378728273844958,1), (1806462000,769321586762621,0), (1818709200,1355867175892121,1), (1827894600,1795776367739246,1), (1838952191,113297833194583,0),
  (1843203600,385097102744246,1), (1849327200,678369897308996,0), (1860384791,1308662894585083,1), (1864636200,1411551883720871,1), (1866508391,1650195769268083,0), (1884879191,530933141910208,0),
  (1897126391,1213998891276208,1), (1898316000,880691002420121,0), (1919748600,1907145783396746,1), (1921620791,436269138601333,0), (1930806191,948568450625833,1), (1935057600,496466518401746,0),
  (1956490200,1522921299378371,1), (1958362391,341605135292458,0), (1971799200,112242034383371,0), (1974861000,258878431665746,1), (1988980391,2049269508707458,1), (2007351191,930006881349583,1),
  (2011602600,2018515199054246,0), (2033035200,901108728623996,1), (2036097000,1047745125906371,0), (2059401791,1689175064748208,0), (2065525391,2030707939431208,1), (2066715000,370247847323246,1),
  (2090019791,1252978186756333,1), (2094271200,1689975422864621,0), (2096143391,1594511061439333,0), (2105328791,2106810373463833,0), (2111452391,304481996739958,0), (2114514191,475248434081458,1),
  (2127951000,1159114541563871,0), (2143260000,1892296527975746,1), (2149383600,41708071133621,0), (2155507200,334980865698371,1), (2187997391,285920427463708,1), (2206368191,1310519051512708,0),
  (2210619600,830574765374246,0), (2218615391,1993584800878708,1), (2219805000,1270483957221371,0), (2243109791,1215855048203833,1), (2264542391,267358858187458,1), (2273727791,779658170211958,0),
  (2279851391,1121191044894958,0), (2282913191,1291957482236458,0), (2293288200,502034989184621,1), (2311659000,1381853372878871,1), (2317782600,1675126167443621,1), (2319654791,1197293478927583,0),
  (2323906200,1968398962008371,0), (2344149191,419563726252708,1), (2354524200,1290901683425246,0), (2359458191,1273395912960208,1), (2388204000,760040802124496,1), (2390076191,837199034968333,0),
  (2402323391,1520264784334333,1), (2403513000,1493222788536371,1), (2405385191,1691031221675833,0), (2411508791,2032564096358833,1), (2417632391,230235719634958,1), (2426817791,742535031659458,1),
  (2440254600,1108998304517996,1), (2449440000,1548907496365121,1), (2461687200,2135453085494621,1), (2470872600,431501025934871,1), (2476996200,724773820499621,0), (2492305200,1457955806911496,0),
  (2541294000,1660276912022621,1), (2553541200,102961249745246,1), (2564598791,1995440957806333,1), (2573784191,363879018423958,1), (2578035600,1276052428004246,1), (2586031391,1046944767789958,1),
  (2595216791,1559244079814458,0), (2599468200,158645957573996,0), (2602530000,305282354856371,1), (2604402191,2071543391838958,0), (2617839000,1038464341268246,1), (2619711191,781514327139583,1),
  (2631958391,1464580076505583,1), (2645395200,214330665402746,1), (2647267391,174551011806208,0), (2650329191,345317449147708,0), (2654580600,654239857249871,0), (2663766000,1094149049096996,0),
  (2665638191,1199149635855208,0), (2680947191,2052981822562708,0), (2702379791,1104485632546333,1), (2708503391,1446018507229333,1), (2709693000,1149833756925746,1), (2717688791,1958317819253833,0),
  (2723812391,155989442529958,1), (2725002000,1883015743337621,1), (2737249200,325700081060246,0), (2757492191,2034420253286458,1), (2761743600,1498791259319246,0), (2769739391,573624751245583,0),
  (2770929000,1938700451166371,1), (2792361600,821293980736121,0), (2803419191,308194310595208,1), (2824851791,1503559371985708,0), (2830975391,1845092246668708,1), (2853597600,1610160674976746,1),
  (2861593391,1408895368676833,1), (2862783000,2050069866823871,0), (2875030200,492754204546496,0), (2884215600,932663396393621,1), (2895273191,1143464928026458,1), (2899524600,1665845382805496,0),
  (2907520391,1826530677392458,1), (2930142600,988348104222371,1), (2936266200,1281620898787121,0), (2939328000,1428257296069496,1), (2953447391,100304734701208,1), (2960760600,310850825639246,1),
  (2962632791,612604046725708,0), (2971818191,1124903358750208,0), (2987127191,1978735545457708,0), (2997502200,2070487593027746,0), (3000564000,73262738903246,0), (3012811200,659808328032746,0),
  (3023868791,1884071542148833,0), (3039177791,594042477449458,1), (3045301391,935575352132458,1), (3046491000,128947446731996,0), (3054486791,1447874664156958,1), (3058738200,715493035861496,1),
  (3060610391,1789407538839958,1), (3075919391,499378474140583,1), (3083232600,1888584214120496,0), (3107727000,917814140972621,0), (3113850600,1211086935537371,0), (3119974200,1504359730102121,0),
  (3124908191,1087780220197708,0), (3150592200,826862451518996,1), (3170835191,1505415528913333,0), (3175086600,1999953629777996,0), (3183082391,44620026872458,1), (3205704600,1322456351194871,0),
  (3207576791,1410751525604458,0), (3244318391,1316087522295583,0), (3245508000,1084868264458871,0), (3251631600,1378141059023621,1), (3260817000,1818050250870746,0), (3282249600,700643780440496,1),
  (3284121791,1392189956328208,1), (3299430791,102160891628833,1), (3306744000,1873734958699496,1), (3308616191,614460203653333,0), (3322053000,463055693704496,0), (3345357791,519796200344458,0),
  (3352671000,1929419666528246,1), (3360666791,1373628387051958,1), (3366790391,1715161261734958,1), (3380227200,1105285990662746,1), (3397408391,1278964383743083,1), (3413907000,574425109361996,0),
  (3435339600,1600879890338621,0), (3441463200,1894152684903371,1), (3446397191,1867366129800208,1), (3473953391,1260402814466833,1), (3496575600,245885333172371,0), (3504571391,824205936474958,0),
  (3505761000,685794525019496,1), (3518008200,1272340114148996,1), (3527193600,1712249305996121,0), (3536379000,8297246436371,1)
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

private def orbList_13 : List Orbit := [orb26]
private lemma orbList_13_ok : ∀ o ∈ orbList_13, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13)))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (forall_append orbList_12_ok (orbList_13_ok)))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [6247, 15697, 23257, 28927, 32707, 42157, 53497, 76177, 91297, 104527, 155557, 165007, 170677, 176347, 189577, 195247, 212257, 214147, 233047, 251947, 261397, 268957] [
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,61,25),(20,92,126),(10,72,92),(18,172,178),(21,90,95),(16,83,94),(5,19,68),(4,82,135),(12,217,224),(11,204,210),(22,186,189),(23,252,257),(14,296,26),(13,125,158),(19,123,127),(24,258,276),(26,235,236),(25,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,46,57),(20,170,36),(10,87,147),(18,164,183),(21,184,195),(16,20,38),(8,32,22),(7,35,21),(12,179,200),(11,70,93),(22,193,205),(23,256,263),(14,31,112),(13,113,190),(19,247,260),(24,87,128),(26,237,243),(25,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,52,65),(20,10,140),(10,19,97),(18,201,7),(21,199,213),(15,24,57),(5,34,53),(4,121,150),(12,49,79),(11,156,189),(22,18,29),(23,94,106),(14,176,292),(13,101,220),(19,107,124),(24,151,222),(26,95,106),(25,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,77,49),(20,59,210),(10,69,178),(18,66,102),(21,129,147),(17,66,94),(5,89,157),(4,137,47),(12,74,112),(11,234,20),(22,276,293),(23,39,52),(14,138,279),(13,95,244),(19,302,21),(24,117,201),(26,171,180),(25,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,37,9),(20,88,45),(10,35,153),(18,196,10),(21,291,314),(15,81,115),(8,36,18),(7,49,26),(12,7,59),(11,26,72),(22,26,47),(23,96,114),(14,210,72),(13,88,258),(19,228,256),(24,315,66),(26,99,111),(25,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,22,41),(20,165,173),(10,52,203),(18,191,16),(21,80,102),(15,7,65),(3,134,7),(6,12,22),(12,221,31),(11,138,201),(22,31,56),(23,99,120),(14,236,149),(13,74,286),(19,53,89),(24,141,260),(26,102,116),(25,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,75,9),(20,40,108),(10,162,133),(18,141,202),(21,255,284),(16,1,57),(3,95,49),(6,33,119),(12,25,101),(11,29,106),(22,229,263),(23,267,15),(14,163,131),(13,58,19),(19,139,182),(24,69,227),(26,251,268),(25,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,5,33),(20,1,195),(10,158,212),(18,35,132),(21,297,28),(17,93,61),(3,16,125),(6,80,47),(12,131,245),(11,58,160),(22,0,45),(23,51,90),(14,3,84),(13,25,104),(19,13,82),(24,266,137),(26,187,211),(25,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,15,49),(20,127,181),(10,11,118),(18,118,5),(21,12,66),(16,93,70),(5,84,8),(4,112,43),(12,121,258),(11,251,118),(22,266,3),(23,0,46),(14,302,146),(13,3,161),(19,30,110),(24,54,308),(26,260,293),(25,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,47,41),(20,15,145),(10,207,146),(18,15,150),(21,273,18),(17,28,21),(3,130,13),(6,131,17),(12,19,165),(11,152,50),(22,25,79),(23,57,113),(14,111,25),(13,291,209),(19,88,174),(24,86,33),(26,198,228),(25,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,20,73),(20,206,176),(10,39,163),(18,124,90),(21,289,68),(15,68,112),(3,26,121),(6,94,54),(12,14,232),(11,30,253),(22,130,220),(23,129,206),(14,52,217),(13,225,90),(19,29,162),(24,100,200),(26,139,193),(25,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,6,17),(20,71,87),(10,55,211),(18,117,95),(21,78,167),(15,116,61),(5,37,62),(4,126,154),(12,230,207),(11,144,121),(22,138,232),(23,131,215),(14,86,301),(13,208,124),(19,157,292),(24,265,45),(26,142,200),(25,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,31,2),(20,114,164),(10,103,65),(18,199,186),(21,3,106),(17,42,102),(5,94,5),(4,141,53),(12,3,248),(11,220,202),(22,77,174),(23,75,162),(14,47,286),(13,203,147),(19,49,188),(24,234,25),(26,219,273),(25,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,58,73),(20,162,20),(10,165,142),(18,65,57),(21,254,42),(16,102,52),(5,152,105),(4,152,101),(12,37,24),(11,38,28),(22,24,120),(23,19,111),(14,0,273),(13,192,165),(19,244,91),(24,197,350),(26,291,345),(25,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,3,65),(20,48,197),(10,143,173),(18,189,197),(21,203,310),(17,31,5),(3,54,104),(6,24,78),(12,182,194),(11,198,209),(22,96,204),(23,82,176),(14,117,145),(13,176,217),(19,297,154),(24,228,72),(26,223,286),(25,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,28,49),(20,96,60),(10,196,25),(18,52,71),(21,133,245),(16,84,59),(3,100,58),(6,36,124),(12,210,226),(11,17,37),(22,38,148),(23,26,125),(14,71,139),(13,168,237),(19,189,51),(24,189,51),(26,297,4),(25,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,19,2),(20,14,73),(10,139,29),(18,88,126),(21,243,51),(15,26,17),(3,110,43),(6,66,136),(12,43,80),(11,231,18),(22,175,306),(23,142,248),(14,247,107),(13,146,294),(19,175,46),(24,77,335),(26,158,227),(25,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,0,25),(20,30,95),(10,14,127),(18,41,81),(21,9,135),(16,73,66),(8,13,44),(7,24,8),(12,129,178),(11,260,45),(22,55,173),(23,30,141),(14,140,299),(13,144,299),(19,137,11),(24,184,99),(26,304,15),(25,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,56,2),(20,182,133),(10,47,13),(18,27,92),(21,208,22),(16,60,76),(5,88,13),(4,115,45),(12,60,123),(11,236,52),(22,72,203),(23,35,154),(14,206,158),(13,115,63),(19,86,275),(24,173,143),(26,312,26),(25,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,27,65),(20,120,169),(10,78,110),(18,14,106),(21,86,227),(16,51,87),(3,47,109),(6,7,73),(12,231,76),(11,212,59),(22,82,231),(23,41,168),(14,269,20),(13,87,136),(19,27,239),(24,163,193),(26,318,37),(25,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,12,9),(20,193,80),(10,93,167),(18,9,112),(21,179,15),(16,109,32),(5,56,45),(4,31,20),(12,195,56),(11,81,185),(22,95,246),(23,43,174),(14,6,106),(13,72,170),(19,155,74),(24,330,38),(26,320,44),(25,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,18,17),(20,38,178),(10,24,116),(18,51,159),(21,197,34),(15,108,47),(3,61,101),(6,42,87),(12,63,184),(11,170,41),(22,227,70),(23,157,13),(14,151,284),(13,62,195),(19,10,235),(24,53,127),(26,177,265),(25,0,44),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [302977, 335107, 354007, 359677, 363457, 369127, 374797, 382357, 388027, 393697, 397477, 410707, 412597, 439057, 450397, 459847, 467407, 488197, 510877, 516547, 520327, 533557] [
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,1,9),(20,94,198),(10,128,126),(18,122,45),(21,104,276),(17,74,47),(3,80,78),(6,106,105),(12,225,138),(11,91,4),(22,191,54),(23,110,261),(14,214,213),(13,11,9),(19,278,224),(24,182,349),(26,257,2),(25,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,3,65),(20,138,197),(10,143,40),(18,8,197),(21,242,118),(15,0,13),(5,10,100),(4,34,125),(12,49,5),(11,238,189),(22,290,162),(23,172,66),(14,95,242),(13,276,131),(19,277,252),(24,206,121),(26,202,313),(25,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,60,41),(20,74,19),(10,179,140),(18,216,207),(21,119,7),(15,117,25),(3,114,50),(6,69,1),(12,221,211),(11,213,201),(22,307,188),(23,178,81),(14,157,114),(13,254,201),(19,221,211),(24,195,164),(26,207,323),(25,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,0,25),(20,118,95),(10,14,216),(18,86,81),(21,54,260),(17,43,73),(3,25,137),(6,84,53),(12,256,249),(11,32,27),(22,243,135),(23,124,27),(14,125,102),(13,247,224),(19,118,115),(24,154,142),(26,281,36),(25,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,45,73),(20,149,148),(10,193,192),(18,212,211),(21,220,110),(15,56,91),(5,138,133),(4,94,91),(12,186,185),(11,83,82),(22,315,202),(23,179,88),(14,196,191),(13,241,238),(19,45,44),(24,14,12),(26,210,326),(25,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,71,57),(20,191,2),(10,28,48),(18,80,87),(21,152,49),(17,89,24),(5,36,76),(4,104,153),(12,212,220),(11,147,151),(22,251,147),(23,126,36),(14,148,178),(13,233,261),(19,241,246),(24,317,339),(26,284,42),(25,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,10,41),(20,21,82),(10,81,122),(18,168,180),(21,85,296),(16,33,81),(5,93,20),(4,119,51),(12,243,260),(11,223,240),(22,190,94),(23,72,259),(14,119,165),(13,223,275),(19,134,144),(24,285,313),(26,350,121),(25,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,15,49),(20,83,181),(10,11,73),(18,203,5),(21,99,318),(15,39,98),(3,88,76),(6,123,114),(12,107,130),(11,61,88),(22,15,230),(23,184,102),(14,254,54),(13,211,300),(19,295,6),(24,3,58),(26,217,339),(25,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,42,33),(20,129,41),(10,63,150),(18,70,99),(21,30,252),(17,77,33),(3,0,27),(6,135,28),(12,131,169),(11,125,160),(22,270,172),(23,133,50),(14,218,43),(13,204,15),(19,187,205),(24,311,37),(26,288,56),(25,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,68,17),(20,174,119),(10,115,8),(18,156,190),(21,275,191),(16,21,95),(3,53,115),(6,11,77),(12,161,204),(11,200,247),(22,209,119),(23,78,274),(14,181,27),(13,193,37),(19,85,108),(24,278,20),(26,5,131),(25,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,27,65),(20,200,169),(10,78,200),(18,62,106),(21,125,41),(17,20,88),(5,4,111),(4,19,116),(12,97,142),(11,254,43),(22,280,187),(23,134,56),(14,249,127),(13,187,53),(19,8,35),(24,139,241),(26,292,61),(25,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,59,57),(20,93,130),(10,61,12),(18,187,19),(21,75,308),(15,83,58),(3,65,106),(6,43,89),(12,251,61),(11,154,227),(22,36,277),(23,191,123),(14,60,294),(13,172,100),(19,69,104),(24,171,301),(26,225,1),(25,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,38,80),(20,109,156),(10,152,102),(18,145,200),(21,156,82),(16,12,108),(8,47,16),(7,17,38),(12,85,151),(11,180,257),(22,224,146),(23,83,11),(14,241,189),(13,169,106),(19,25,72),(24,274,65),(26,11,147),(25,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,14,65),(20,104,77),(10,107,166),(18,175,39),(21,48,300),(15,122,127),(3,31,133),(6,99,60),(12,128,236),(11,6,109),(22,60,1),(23,198,145),(14,161,229),(13,130,206),(19,133,193),(24,326,207),(26,232,20),(25,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,67,33),(20,196,9),(10,4,88),(18,121,2),(21,224,169),(16,110,4),(3,132,32),(6,117,21),(12,187,58),(11,141,14),(22,260,201),(23,92,42),(14,85,211),(13,116,250),(19,218,294),(24,256,157),(26,23,170),(25,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,52,65),(20,57,140),(10,19,144),(18,115,7),(21,6,272),(16,40,62),(5,0,119),(4,0,110),(12,148,30),(11,10,139),(22,268,218),(23,94,48),(14,123,292),(13,101,279),(19,42,124),(24,83,5),(26,25,176),(25,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,58,73),(20,117,20),(10,165,94),(18,155,57),(21,20,288),(15,45,80),(3,6,21),(6,15,35),(12,14,156),(11,104,253),(22,80,43),(23,207,166),(14,259,175),(13,93,304),(19,202,289),(24,149,98),(26,242,34),(25,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,8,73),(20,70,84),(10,67,77),(18,97,21),(21,298,264),(16,78,19),(5,126,154),(4,61,81),(12,37,205),(11,108,28),(22,295,259),(23,100,71),(14,216,227),(13,61,77),(19,117,215),(24,247,251),(26,31,197),(25,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,24,9),(20,32,171),(10,64,160),(18,210,176),(21,27,4),(17,63,30),(5,39,83),(4,106,1),(12,139,95),(11,131,90),(22,58,42),(23,161,144),(14,58,187),(13,29,160),(19,291,112),(24,96,170),(26,328,136),(25,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,51,80),(20,81,29),(10,119,16),(18,79,43),(21,274,256),(16,7,92),(5,98,29),(4,124,57),(12,170,127),(11,206,162),(22,4,304),(23,108,93),(14,19,174),(13,18,180),(19,184,9),(24,57,150),(26,41,216),(25,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,10,41),(20,107,82),(10,81,209),(18,206,180),(21,122,107),(17,8,85),(8,38,27),(7,45,28),(12,105,69),(11,0,218),(22,69,53),(23,164,152),(14,97,262),(13,12,194),(19,116,243),(24,263,19),(26,330,144),(25,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,42,33),(20,212,41),(10,63,20),(18,114,99),(21,73,63),(15,70,54),(5,110,15),(4,8,66),(12,259,239),(11,161,143),(22,140,134),(23,224,218),(14,201,141),(13,301,248),(19,169,5),(24,289,90),(26,263,87),(25,0,86),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [554347, 561907, 567577, 580807, 586477, 592147, 595927, 601597, 609157, 624277, 648847, 665857, 671527, 684757, 699877, 718777, 732007, 743347, 750907, 756577, 760357, 766027] [
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,78,33),(20,167,103),(10,188,3),(18,55,67),(21,33,36),(16,104,112),(8,48,19),(7,18,39),(12,15,32),(11,166,178),(22,34,41),(23,118,122),(14,150,198),(13,272,7),(19,83,236),(24,40,245),(26,55,238),(25,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,84,41),(20,7,201),(10,111,175),(18,96,116),(21,47,56),(15,103,123),(5,78,46),(4,67,38),(12,135,157),(11,12,33),(22,164,171),(23,230,241),(14,306,83),(13,266,38),(19,238,103),(24,114,324),(26,275,98),(25,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,23,25),(20,55,66),(10,171,26),(18,182,205),(21,290,306),(17,32,50),(5,137,150),(4,78,90),(12,166,197),(11,85,111),(22,107,117),(23,175,186),(14,257,67),(13,262,59),(19,131,303),(24,74,305),(26,343,174),(25,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,55,17),(20,163,24),(10,148,56),(18,84,130),(21,239,259),(15,95,4),(3,37,2),(6,100,64),(12,63,109),(11,249,41),(22,180,200),(23,238,250),(14,66,235),(13,243,108),(19,183,68),(24,106,28),(26,283,113),(25,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,81,2),(20,203,101),(10,202,130),(18,173,213),(21,170,198),(17,22,59),(3,87,91),(6,109,113),(12,89,145),(11,63,116),(22,121,145),(23,181,200),(14,30,225),(13,234,129),(19,81,262),(24,64,4),(26,347,189),(25,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,20,73),(20,37,176),(10,39,204),(18,30,90),(21,105,130),(16,74,10),(3,138,41),(6,120,27),(12,115,183),(11,126,194),(22,68,93),(23,129,150),(14,289,217),(13,225,151),(19,274,162),(24,26,334),(26,68,262),(25,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,67,33),(20,68,9),(10,4,183),(18,165,2),(21,267,295),(17,68,14),(5,104,24),(4,147,62),(12,55,118),(11,175,255),(22,131,161),(23,183,210),(14,61,10),(13,219,164),(19,199,97),(24,239,214),(26,351,196),(25,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,6,17),(20,112,87),(10,55,38),(18,23,95),(21,204,229),(16,13,68),(5,3,124),(4,2,114),(12,78,152),(11,256,75),(22,74,106),(23,131,158),(14,24,301),(13,208,184),(19,100,292),(24,204,188),(26,74,271),(25,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,11,25),(20,172,187),(10,198,208),(18,68,147),(21,218,250),(15,9,87),(3,8,29),(6,16,37),(12,199,40),(11,94,174),(22,207,244),(23,244,272),(14,170,185),(13,198,214),(19,255,158),(24,262,273),(26,290,128),(25,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,22,41),(20,79,173),(10,52,113),(18,149,16),(21,244,286),(17,2,75),(5,72,54),(4,50,33),(12,190,46),(11,24,128),(22,155,199),(23,189,231),(14,162,248),(13,178,268),(19,272,186),(24,50,105),(26,9,214),(25,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,19,2),(20,61,73),(10,139,71),(18,214,126),(21,55,112),(16,42,34),(3,82,96),(6,96,108),(12,136,33),(11,78,222),(22,112,170),(23,142,193),(14,195,107),(13,146,50),(19,113,46),(24,1,126),(26,89,302),(25,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,10,41),(20,194,82),(10,81,76),(18,29,180),(21,165,231),(15,99,109),(3,94,86),(6,128,118),(12,221,133),(11,35,201),(22,258,14),(23,255,40),(14,74,65),(13,119,114),(19,99,40),(24,246,63),(26,310,168),(25,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,36,25),(20,23,159),(10,137,154),(18,119,48),(21,101,168),(17,29,44),(3,5,38),(6,0,34),(12,256,171),(11,105,27),(22,194,275),(23,202,265),(14,35,57),(13,111,135),(19,288,242),(24,213,43),(26,24,244),(25,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,68,17),(20,132,119),(10,115,182),(18,17,190),(21,45,123),(15,88,120),(8,10,3),(7,11,6),(12,146,86),(11,16,207),(22,278,39),(23,258,53),(14,142,222),(13,94,182),(19,38,4),(24,237,116),(26,316,181),(25,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,78,33),(20,35,103),(10,188,84),(18,101,67),(21,77,163),(17,65,4),(3,116,69),(6,57,4),(12,131,96),(11,203,160),(22,222,318),(23,211,10),(14,135,297),(13,69,242),(19,61,32),(24,21,284),(26,29,259),(25,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,50,9),(20,186,142),(10,7,190),(18,89,78),(21,265,52),(17,51,10),(8,21,52),(7,33,14),(12,62,48),(11,182,169),(22,239,27),(23,216,24),(14,203,156),(13,43,303),(19,3,300),(24,10,333),(26,35,276),(25,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,81,2),(20,78,101),(10,202,1),(18,209,213),(21,217,1),(15,118,86),(5,51,85),(4,134,16),(12,209,214),(11,98,103),(22,2,105),(23,271,91),(14,8,32),(13,24,46),(19,60,66),(24,39,55),(26,329,213),(25,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,46,57),(20,170,36),(10,87,147),(18,164,183),(21,83,195),(16,105,75),(5,9,131),(4,5,123),(12,9,36),(11,241,7),(22,193,317),(23,165,263),(14,224,5),(13,5,91),(19,148,161),(24,309,11),(26,118,6),(25,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,52,65),(20,10,140),(10,19,97),(18,201,7),(21,96,213),(15,104,93),(3,12,33),(6,18,41),(12,128,162),(11,79,109),(22,18,133),(23,2,106),(14,78,194),(13,302,117),(19,2,22),(24,32,104),(26,335,224),(25,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,77,49),(20,59,210),(10,69,178),(18,66,102),(21,23,147),(17,34,27),(3,68,122),(6,31,92),(12,153,198),(11,142,184),(22,276,76),(23,225,52),(14,39,180),(13,295,141),(19,197,220),(24,343,82),(26,49,301),(25,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,37,9),(20,88,45),(10,35,153),(18,196,10),(21,193,314),(15,41,37),(5,23,120),(4,40,140),(12,92,134),(11,190,244),(22,26,144),(23,3,114),(14,116,267),(13,289,152),(19,128,156),(24,212,295),(26,337,229),(25,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,63,80),(20,136,124),(10,85,10),(18,58,110),(21,120,248),(17,79,81),(5,77,63),(4,55,37),(12,117,174),(11,13,67),(22,285,91),(23,226,61),(14,69,255),(13,284,173),(19,20,55),(24,168,275),(26,53,307),(25,0,122),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [779257, 790597, 794377, 807607, 809497, 817057, 826507, 835957, 845407, 847297, 856747, 864307, 883207, 885097, 907777, 917227, 941797, 949357, 951247, 955027, 964477, 977707] [
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,8,73),(20,22,84),(10,67,36),(18,185,21),(21,69,206),(15,28,44),(3,124,67),(6,76,13),(12,14,88),(11,173,253),(22,44,169),(23,8,128),(14,177,134),(13,267,222),(19,80,119),(24,202,342),(26,342,241),(25,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,60,41),(20,116,19),(10,179,186),(18,136,207),(21,247,76),(16,14,41),(3,85,105),(6,97,112),(12,72,154),(11,65,148),(22,237,67),(23,178,22),(14,103,114),(13,254,265),(19,167,211),(24,122,300),(26,133,33),(25,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,19,2),(20,147,73),(10,139,164),(18,42,126),(21,100,241),(17,12,41),(5,47,97),(4,109,10),(12,3,99),(11,110,202),(22,309,132),(23,236,84),(14,172,204),(13,249,273),(19,96,151),(24,325,178),(26,60,325),(25,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,51,80),(20,34,29),(10,119,189),(18,171,43),(21,43,196),(15,73,119),(3,98,93),(6,129,122),(12,150,11),(11,22,127),(22,66,216),(23,14,148),(14,278,77),(13,230,13),(19,146,207),(24,9,244),(26,349,258),(25,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,30,17),(20,50,56),(10,210,66),(18,125,215),(21,126,277),(16,2,48),(8,6,9),(7,51,1),(12,252,108),(11,47,153),(22,256,90),(23,182,38),(14,164,266),(13,226,20),(19,111,180),(24,119,347),(26,138,47),(25,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,36,25),(20,110,159),(10,137,23),(18,163,48),(21,142,293),(15,124,69),(5,118,30),(4,12,74),(12,113,244),(11,133,11),(22,73,228),(23,16,156),(14,11,152),(13,216,51),(19,269,39),(24,186,93),(26,0,267),(25,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,21,57),(20,185,69),(10,156,70),(18,158,54),(21,235,87),(15,62,130),(8,11,5),(7,12,7),(12,77,215),(11,2,134),(22,78,242),(23,17,163),(14,49,230),(13,199,86),(19,95,176),(24,0,283),(26,3,274),(25,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,7,2),(20,44,192),(10,174,124),(18,153,59),(21,17,187),(15,110,74),(3,71,120),(6,50,98),(12,43,191),(11,117,18),(22,86,257),(23,21,170),(14,82,14),(13,185,121),(19,213,1),(24,179,136),(26,7,282),(25,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,78,33),(20,123,103),(10,188,177),(18,148,67),(21,114,285),(15,46,10),(5,86,59),(4,71,44),(12,259,164),(11,242,143),(22,97,274),(23,23,177),(14,120,100),(13,175,155),(19,36,136),(24,341,331),(26,10,287),(25,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,59,57),(20,141,130),(10,61,54),(18,100,19),(21,200,58),(16,96,63),(3,30,19),(6,70,58),(12,94,6),(11,8,171),(22,291,143),(23,191,68),(14,305,294),(13,172,162),(19,0,104),(24,103,97),(26,153,75),(25,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,44,2),(20,211,39),(10,75,100),(18,94,25),(21,292,160),(16,26,15),(5,41,102),(4,95,4),(12,60,235),(11,120,52),(22,298,158),(23,194,74),(14,37,75),(13,159,196),(19,125,233),(24,270,288),(26,156,83),(25,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,50,9),(20,58,142),(10,7,59),(18,135,78),(21,309,173),(15,34,22),(3,46,10),(6,103,72),(12,177,111),(11,219,150),(22,111,302),(23,29,190),(14,183,253),(13,149,227),(19,287,101),(24,338,31),(26,14,299),(25,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,20,73),(20,206,176),(10,39,163),(18,124,90),(21,190,68),(15,18,32),(8,45,30),(7,0,36),(12,103,64),(11,197,158),(22,130,12),(23,33,206),(14,244,126),(13,120,290),(19,232,64),(24,323,81),(26,22,314),(25,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,1,9),(20,6,198),(10,128,41),(18,77,45),(21,271,154),(16,67,79),(5,12,139),(4,7,128),(12,195,155),(11,226,185),(22,10,197),(23,199,97),(14,137,13),(13,118,297),(19,196,24),(24,89,191),(26,164,96),(25,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,16,33),(20,189,75),(10,125,117),(18,194,193),(21,315,209),(17,52,87),(5,82,71),(4,56,42),(12,55,52),(11,259,255),(22,83,301),(23,260,169),(14,276,263),(13,85,76),(19,77,217),(24,281,110),(26,100,38),(25,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,3,65),(20,48,197),(10,143,173),(18,189,197),(21,98,310),(17,103,38),(8,1,23),(7,23,47),(12,13,22),(11,113,122),(22,96,316),(23,262,176),(14,9,51),(13,71,112),(19,195,54),(24,112,299),(26,103,45),(25,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,0,25),(20,30,95),(10,14,127),(18,41,81),(21,222,135),(16,36,115),(5,109,42),(4,131,65),(12,217,8),(11,163,210),(22,55,287),(23,217,141),(14,42,200),(13,36,202),(19,34,210),(24,60,321),(26,184,134),(25,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,5,33),(20,91,195),(10,158,79),(18,82,132),(21,232,155),(15,42,125),(3,103,97),(6,130,127),(12,83,137),(11,9,66),(22,185,104),(23,51,254),(14,186,84),(13,25,232),(19,194,82),(24,129,70),(26,40,348),(25,0,152),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,71,57),(20,106,2),(10,28,180),(18,34,87),(21,0,236),(16,88,55),(8,7,12),(7,52,3),(12,179,238),(11,31,93),(22,63,300),(23,220,146),(14,73,277),(13,21,239),(19,163,41),(24,235,183),(26,188,140),(25,0,153),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,30,17),(20,139,56),(10,210,157),(18,169,215),(21,166,94),(17,80,53),(3,11,52),(6,3,40),(12,110,176),(11,80,136),(22,128,51),(23,273,205),(14,143,70),(13,16,253),(19,92,279),(24,95,49),(26,115,73),(25,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,15,49),(20,209,181),(10,11,206),(18,161,5),(21,263,194),(17,23,7),(5,22,135),(4,28,139),(12,74,149),(11,192,20),(22,137,65),(23,0,214),(14,179,146),(13,3,282),(19,209,110),(24,259,249),(26,119,80),(25,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,47,41),(20,102,145),(10,207,18),(18,64,150),(21,214,145),(15,85,78),(3,75,126),(6,51,101),(12,221,65),(11,107,201),(22,211,142),(23,57,1),(14,285,25),(13,291,22),(19,267,174),(24,287,307),(26,51,13),(25,0,157),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [989047, 992827, 1006057, 1007947, 1024957, 1026847, 1034407, 1045747, 1062757, 1068427, 1096777, 1106227, 1140247, 1149697, 1157257, 1162927, 1168597, 1176157, 1191277, 1196947, 1204507, 1219627] [
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,12,9),(20,193,80),(10,93,167),(18,9,112),(21,79,15),(16,61,69),(3,36,28),(6,74,63),(12,25,132),(11,252,106),(22,95,37),(23,228,174),(14,209,304),(13,278,65),(19,56,270),(24,223,272),(26,201,165),(25,0,160),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,59,57),(20,4,130),(10,61,141),(18,146,19),(21,240,185),(17,56,69),(5,149,11),(4,84,100),(12,212,75),(11,42,151),(22,160,103),(23,6,237),(14,280,98),(13,270,80),(19,285,200),(24,79,140),(26,125,94),(25,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,4,49),(20,113,89),(10,42,172),(18,46,166),(21,188,136),(15,126,31),(3,51,14),(6,104,75),(12,107,247),(11,205,88),(22,235,184),(23,67,20),(14,91,261),(13,259,128),(19,33,266),(24,111,218),(26,59,30),(25,0,163),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,70,73),(20,131,115),(10,132,49),(18,0,123),(21,268,221),(16,53,77),(8,42,33),(7,40,32),(12,201,84),(11,232,112),(22,110,64),(23,234,188),(14,272,160),(13,255,137),(19,305,230),(24,220,312),(26,206,178),(25,0,165),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,61,25),(20,47,126),(10,72,53),(18,33,178),(21,65,26),(15,111,40),(8,46,31),(7,2,37),(12,35,193),(11,183,96),(22,252,214),(23,70,37),(14,154,130),(13,231,197),(19,284,226),(24,102,254),(26,66,43),(25,0,166),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,40,49),(20,67,153),(10,168,151),(18,208,134),(21,149,108),(16,44,90),(5,17,145),(4,9,133),(12,121,39),(11,208,118),(22,126,88),(23,239,203),(14,46,23),(13,228,207),(19,248,190),(24,210,18),(26,212,192),(25,0,167),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,46,57),(20,125,36),(10,87,99),(18,26,183),(21,162,128),(15,48,102),(3,18,48),(6,23,49),(12,251,167),(11,51,227),(22,262,226),(23,73,45),(14,190,208),(13,218,235),(19,109,62),(24,267,109),(26,71,50),(25,0,168),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,11,25),(20,214,187),(10,198,34),(18,198,147),(21,25,316),(16,28,103),(3,119,83),(6,46,10),(12,50,240),(11,186,124),(22,141,116),(23,244,221),(14,115,185),(13,198,271),(19,191,158),(24,199,62),(26,220,204),(25,0,169),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,3,65),(20,138,197),(10,143,40),(18,8,197),(21,137,118),(15,89,60),(3,131,74),(6,82,20),(12,128,90),(11,146,109),(22,290,273),(23,82,66),(14,291,145),(13,176,27),(19,179,154),(24,88,346),(26,86,70),(25,0,172),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,28,49),(20,180,60),(10,196,109),(18,98,71),(21,72,57),(17,17,101),(3,45,23),(6,91,71),(12,153,122),(11,221,184),(22,225,213),(23,26,12),(14,246,139),(13,168,49),(19,75,51),(24,47,320),(26,154,148),(25,0,174),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,71,57),(20,191,2),(10,28,48),(18,80,87),(21,46,49),(17,54,57),(3,15,59),(6,6,45),(12,45,54),(11,68,74),(22,251,255),(23,32,36),(14,55,81),(13,126,153),(19,140,145),(24,219,230),(26,161,163),(25,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,56,2),(20,52,133),(10,47,95),(18,75,92),(21,143,153),(17,0,11),(5,27,142),(4,29,145),(12,3,27),(11,179,202),(22,261,272),(23,35,44),(14,89,158),(13,115,186),(19,263,275),(24,30,76),(26,166,172),(25,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,38,80),(20,109,156),(10,152,102),(18,145,200),(21,50,82),(16,89,23),(5,50,116),(4,97,14),(12,170,242),(11,99,162),(22,224,254),(23,264,11),(14,144,92),(13,64,2),(19,227,268),(24,155,293),(26,249,264),(25,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,23,25),(20,184,66),(10,171,161),(18,139,205),(21,146,178),(16,24,86),(8,43,37),(7,42,34),(12,129,213),(11,214,45),(22,233,271),(23,268,18),(14,182,169),(13,52,39),(19,52,102),(24,319,148),(26,252,272),(25,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,29,33),(20,28,166),(10,89,108),(18,179,32),(21,161,201),(15,29,101),(5,66,103),(4,142,27),(12,259,91),(11,56,143),(22,52,87),(23,104,139),(14,29,56),(13,40,66),(19,206,264),(24,46,238),(26,112,129),(25,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,55,17),(20,76,24),(10,148,187),(18,38,130),(21,97,134),(17,70,35),(5,123,48),(4,155,77),(12,29,124),(11,123,229),(22,314,35),(23,49,87),(14,288,45),(13,34,89),(19,105,166),(24,6,221),(26,185,208),(25,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,81,2),(20,122,101),(10,202,44),(18,128,213),(21,24,71),(16,16,99),(5,21,151),(4,11,138),(12,60,160),(11,195,52),(22,250,297),(23,271,34),(14,243,32),(13,24,109),(19,301,66),(24,314,196),(26,254,285),(25,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,1,9),(20,179,198),(10,128,215),(18,167,45),(21,38,92),(15,12,107),(3,22,56),(6,26,52),(12,177,44),(11,39,150),(22,71,114),(23,110,153),(14,99,213),(13,11,138),(19,159,224),(24,36,279),(26,117,145),(25,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,11,25),(20,86,187),(10,198,121),(18,18,147),(21,70,127),(17,3,98),(5,91,80),(4,60,49),(12,166,57),(11,228,111),(22,20,75),(23,55,109),(14,94,282),(13,298,191),(19,178,259),(24,176,115),(26,195,226),(25,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,37,9),(20,134,45),(10,35,195),(18,111,10),(21,317,62),(16,54,50),(5,147,25),(4,70,98),(12,195,87),(11,44,185),(22,279,23),(23,3,54),(14,53,267),(13,289,215),(19,73,156),(24,134,91),(26,266,303),(25,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,43,17),(20,190,150),(10,181,149),(18,151,63),(21,14,84),(15,63,71),(3,136,79),(6,83,25),(12,63,219),(11,130,41),(22,92,156),(23,117,173),(14,199,155),(13,281,245),(19,225,18),(24,208,181),(26,124,162),(25,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,54,33),(20,98,137),(10,31,57),(18,4,162),(21,44,116),(17,39,55),(5,60,114),(4,117,23),(12,55,227),(11,71,255),(22,48,113),(23,64,132),(14,193,221),(13,264,293),(19,245,50),(24,332,2),(26,205,246),(25,0,22),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [1223407, 1225297, 1232857, 1242307, 1261207, 1280107, 1310347, 1314127, 1327357, 1351927, 1361377, 1374607, 1402957, 1418077, 1423747, 1442647, 1478557, 1493677, 1503127, 1512577, 1550377, 1554157] [
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,13,80),(20,128,183),(10,214,32),(18,138,76),(21,210,283),(15,50,76),(8,28,2),(7,44,19),(12,241,168),(11,114,49),(22,108,182),(23,121,187),(14,260,15),(13,260,306),(19,177,283),(24,198,229),(26,130,175),(25,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,79,17),(20,146,208),(10,83,131),(18,91,28),(21,287,53),(16,98,6),(5,117,55),(4,136,73),(12,78,10),(11,135,75),(22,305,62),(23,9,79),(14,147,212),(13,257,4),(19,138,249),(24,294,329),(26,279,321),(25,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,0,25),(20,199,95),(10,14,82),(18,133,81),(21,305,74),(15,100,11),(3,108,107),(6,134,133),(12,199,141),(11,239,174),(22,115,195),(23,124,195),(14,300,102),(13,247,35),(19,299,115),(24,16,75),(26,135,182),(25,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,71,57),(20,64,2),(10,28,135),(18,127,87),(21,91,171),(15,35,84),(5,130,44),(4,18,86),(12,159,116),(11,100,55),(22,123,212),(23,126,201),(14,34,178),(13,233,70),(19,122,246),(24,190,271),(26,137,191),(25,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,42,33),(20,212,41),(10,63,20),(18,114,99),(21,279,63),(15,20,90),(3,81,139),(6,55,107),(12,83,68),(11,84,66),(22,140,240),(23,133,218),(14,105,43),(13,204,145),(19,71,205),(24,185,310),(26,146,203),(25,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,12,9),(20,151,80),(10,93,120),(18,103,112),(21,159,266),(15,2,97),(8,4,26),(7,31,53),(12,7,16),(11,62,72),(22,157,269),(23,137,232),(14,167,202),(13,177,210),(19,12,171),(24,174,17),(26,151,215),(25,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,35,41),(20,177,49),(10,22,155),(18,37,83),(21,219,29),(16,106,107),(5,26,156),(4,15,143),(12,243,42),(11,181,240),(22,57,181),(23,31,143),(14,153,41),(13,134,8),(19,48,229),(24,92,24),(26,306,18),(25,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,81,2),(20,203,101),(10,202,130),(18,173,213),(21,67,198),(17,91,95),(8,15,17),(7,9,10),(12,175,229),(11,233,34),(22,121,253),(23,89,200),(14,223,132),(13,127,26),(19,280,164),(24,292,243),(26,233,308),(25,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,26,80),(20,97,62),(10,185,159),(18,74,140),(21,13,150),(15,43,66),(5,38,146),(4,48,156),(12,70,143),(11,137,216),(22,196,22),(23,147,266),(14,38,307),(13,110,75),(19,28,223),(24,318,304),(26,167,245),(25,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,22,41),(20,79,173),(10,52,113),(18,149,16),(21,140,286),(17,71,9),(3,57,35),(6,93,81),(12,19,126),(11,188,50),(22,155,312),(23,99,231),(14,62,149),(13,74,167),(19,173,89),(24,280,328),(26,247,331),(25,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,8,73),(20,155,84),(10,67,169),(18,142,21),(21,233,81),(17,15,62),(5,65,121),(4,122,26),(12,234,104),(11,57,176),(22,163,11),(23,100,240),(14,101,227),(13,61,200),(19,296,215),(24,108,187),(26,250,336),(25,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,39,65),(20,42,43),(10,50,194),(18,44,170),(21,182,32),(15,75,19),(3,112,113),(6,137,139),(12,128,18),(11,224,109),(22,241,85),(23,160,25),(14,205,110),(13,42,251),(19,47,282),(24,133,250),(26,183,277),(25,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,82,73),(20,54,204),(10,96,129),(18,22,184),(21,158,19),(15,113,96),(3,84,4),(6,56,110),(12,14,196),(11,69,253),(22,267,129),(23,167,47),(14,4,50),(13,307,44),(19,120,79),(24,291,147),(26,194,295),(25,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,7,2),(20,175,192),(10,174,37),(18,109,59),(21,189,61),(17,86,84),(5,2,31),(4,89,113),(12,3,206),(11,1,202),(22,215,84),(23,116,4),(14,303,122),(13,287,99),(19,135,106),(24,84,316),(26,269,16),(25,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,32,73),(20,3,53),(10,9,106),(18,192,154),(21,117,311),(16,29,37),(5,58,127),(4,99,22),(12,37,246),(11,73,28),(22,154,33),(23,60,229),(14,256,109),(13,280,122),(19,26,307),(24,44,297),(26,340,92),(25,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,4,49),(20,160,89),(10,42,213),(18,181,166),(21,313,202),(16,18,46),(3,17,72),(6,132,48),(12,210,192),(11,53,37),(22,167,61),(23,67,245),(14,28,261),(13,259,189),(19,276,266),(24,35,345),(26,344,107),(25,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,52,65),(20,10,140),(10,19,97),(18,201,7),(21,302,213),(15,72,3),(8,39,49),(7,20,29),(12,216,253),(11,250,25),(22,18,238),(23,185,106),(14,275,96),(13,205,10),(19,204,222),(24,264,327),(26,218,341),(25,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,63,80),(20,136,124),(10,85,10),(18,58,110),(21,16,248),(17,45,13),(3,60,42),(6,95,85),(12,203,2),(11,177,237),(22,285,192),(23,136,61),(14,265,159),(13,183,68),(19,219,254),(24,52,161),(26,294,63),(25,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,48,25),(20,207,33),(10,101,60),(18,53,113),(21,111,35),(17,92,67),(5,70,125),(4,127,32),(12,166,233),(11,46,111),(22,292,210),(23,138,69),(14,2,234),(13,171,103),(19,43,87),(24,226,7),(26,296,76),(25,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,34,57),(20,72,161),(10,123,105),(18,47,120),(21,212,138),(17,36,18),(8,50,40),(7,50,41),(12,125,208),(11,157,245),(22,299,223),(23,140,76),(14,40,21),(13,156,143),(19,170,214),(24,42,217),(26,300,84),(25,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,62,9),(20,158,16),(10,191,91),(18,20,143),(21,280,228),(17,16,37),(3,3,99),(6,67,29),(12,225,106),(11,119,4),(22,17,283),(23,149,105),(14,173,48),(13,102,277),(19,67,141),(24,29,296),(26,315,104),(25,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,21,57),(20,185,69),(10,156,70),(18,158,54),(21,132,87),(15,15,49),(5,107,90),(4,79,64),(12,159,47),(11,168,55),(22,78,32),(23,204,163),(14,240,136),(13,96,288),(19,293,78),(24,240,175),(26,239,32),(25,0,72),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_6 : checkRows orbitTable [1559827, 1565497, 1573057, 1578727, 1588177, 1601407, 1620307, 1622197, 1639207, 1650547, 1658107, 1678897, 1707247, 1724257, 1743157, 1748827, 1763947, 1786627, 1792297, 1818757, 1837657, 1839547] [
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,47,41),(20,15,145),(10,207,146),(18,15,150),(21,64,18),(17,58,90),(5,7,35),(4,92,120),(12,190,81),(11,246,128),(22,25,296),(23,151,113),(14,207,129),(13,92,1),(19,185,273),(24,205,152),(26,317,110),(25,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,74,25),(20,63,215),(10,45,6),(18,108,13),(21,312,270),(16,3,45),(5,64,136),(4,102,25),(12,217,114),(11,60,210),(22,284,236),(23,98,59),(14,166,118),(13,82,23),(19,84,172),(24,162,131),(26,27,186),(25,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,78,33),(20,123,103),(10,188,177),(18,148,67),(21,8,285),(15,128,59),(3,66,39),(6,111,90),(12,83,255),(11,149,66),(22,97,59),(23,211,177),(14,12,297),(13,69,54),(19,240,32),(24,233,225),(26,248,46),(25,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,18,17),(20,168,178),(10,24,30),(18,6,159),(21,257,223),(17,48,100),(3,111,128),(6,121,138),(12,110,34),(11,225,136),(22,40,9),(23,157,127),(14,271,284),(13,62,73),(19,132,235),(24,194,203),(26,322,122),(25,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,4,49),(20,26,89),(10,42,80),(18,1,166),(21,39,10),(17,96,49),(5,134,67),(4,3,88),(12,74,4),(11,89,20),(22,50,21),(23,159,135),(14,7,64),(13,48,107),(19,258,70),(24,13,48),(26,324,126),(25,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,35,41),(20,135,49),(10,22,104),(18,131,83),(21,301,278),(15,52,1),(3,34,70),(6,30,61),(12,221,173),(11,258,201),(22,118,101),(23,219,197),(14,121,232),(13,31,157),(19,7,129),(24,41,118),(26,253,62),(25,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,6,17),(20,71,87),(10,55,211),(18,117,95),(21,177,167),(15,38,14),(8,41,53),(7,22,30),(12,146,120),(11,235,207),(22,138,127),(23,223,215),(14,184,104),(13,0,229),(19,257,93),(24,34,160),(26,261,81),(25,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,72,41),(20,85,111),(10,145,86),(18,72,50),(21,261,253),(16,80,65),(5,1,40),(4,75,111),(12,243,218),(11,3,240),(22,16,8),(23,112,103),(14,68,295),(13,305,236),(19,216,58),(24,138,269),(26,48,222),(25,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,63,80),(20,0,124),(10,85,90),(18,107,110),(21,59,60),(15,21,27),(5,16,33),(4,108,132),(12,70,73),(11,211,216),(22,152,153),(23,226,227),(14,245,255),(13,284,292),(19,201,55),(24,27,216),(26,270,91),(25,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,28,49),(20,96,60),(10,196,25),(18,52,71),(21,237,245),(16,9,22),(5,128,73),(4,144,85),(12,121,140),(11,102,118),(22,38,49),(23,119,125),(14,171,231),(13,269,28),(19,290,153),(24,298,166),(26,57,240),(25,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,34,57),(20,157,161),(10,123,197),(18,93,120),(21,251,262),(15,5,36),(3,118,123),(6,2,9),(12,251,21),(11,191,227),(22,166,179),(23,233,243),(14,17,128),(13,263,56),(19,152,14),(24,23,252),(26,278,101),(25,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,71,57),(20,106,2),(10,28,180),(18,34,87),(21,216,236),(16,49,97),(5,99,108),(4,46,58),(12,9,67),(11,199,7),(22,63,81),(23,126,146),(14,268,178),(13,233,133),(19,65,246),(24,120,59),(26,64,256),(25,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,27,65),(20,120,169),(10,78,110),(18,14,106),(21,192,227),(16,91,47),(5,69,143),(4,105,30),(12,148,250),(11,48,139),(22,82,125),(23,134,168),(14,76,127),(13,187,240),(19,130,35),(24,277,302),(26,79,280),(25,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,18,17),(20,38,178),(10,24,116),(18,51,159),(21,299,34),(15,30,129),(5,79,129),(4,151,39),(12,230,100),(11,5,121),(22,227,282),(23,247,13),(14,250,87),(13,166,296),(19,114,31),(24,169,248),(26,298,149),(25,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,76,80),(20,188,213),(10,58,5),(18,40,174),(21,174,238),(15,16,8),(3,40,73),(6,32,65),(12,150,51),(11,243,127),(22,245,311),(23,251,28),(14,22,238),(13,142,60),(19,63,298),(24,159,286),(26,305,157),(25,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,14,65),(20,18,77),(10,107,74),(18,129,39),(21,109,172),(17,60,64),(3,90,20),(6,44,115),(12,182,82),(11,54,209),(22,183,249),(23,198,253),(14,281,229),(13,130,83),(19,253,193),(24,125,268),(26,19,234),(25,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,26,80),(20,143,62),(10,185,201),(18,204,140),(21,141,215),(16,56,72),(5,6,49),(4,76,118),(12,170,93),(11,248,162),(22,136,208),(23,147,212),(14,274,307),(13,110,139),(19,271,223),(24,255,101),(26,93,319),(25,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,43,17),(20,105,150),(10,181,62),(18,105,63),(21,183,269),(17,40,78),(5,75,141),(4,129,36),(12,29,237),(11,19,229),(22,219,310),(23,209,7),(14,124,252),(13,78,221),(19,150,121),(24,113,15),(26,28,255),(25,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,69,2),(20,154,5),(10,17,136),(18,188,157),(21,113,207),(16,100,25),(5,132,81),(4,146,87),(12,60,17),(11,92,52),(22,159,248),(23,155,235),(14,80,237),(13,67,246),(19,37,17),(24,73,340),(26,105,334),(25,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,45,73),(20,149,148),(10,193,192),(18,212,211),(21,5,110),(15,92,55),(8,25,24),(7,16,15),(12,103,102),(11,159,158),(22,315,100),(23,270,88),(14,293,290),(13,32,30),(19,149,147),(24,132,130),(26,327,209),(25,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,15,49),(20,83,181),(10,11,73),(18,203,5),(21,205,318),(15,79,64),(5,115,101),(4,83,72),(12,23,53),(11,140,167),(22,15,124),(23,0,102),(14,59,146),(13,3,98),(19,98,110),(24,123,180),(26,333,221),(25,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,82,73),(20,100,204),(10,96,176),(18,160,184),(21,282,89),(16,11,114),(3,62,63),(6,86,88),(12,115,144),(11,164,194),(22,198,7),(23,167,269),(14,239,50),(13,307,105),(19,59,79),(24,231,282),(26,120,8),(25,0,118),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_7 : checkRows orbitTable [1862227, 1900027, 1909477, 1934047, 1941607, 1943497, 1962397, 1969957, 1990747, 2000197, 2019097, 2036107, 2047447, 2073907, 2075797, 2089027, 2098477, 2140057, 2149507, 2155177, 2168407, 2179747] [
  [(0,0,0),(0,0,1),(1,9,8),(2,8,15),(9,12,9),(20,65,80),(10,93,33),(18,56,112),(21,11,144),(17,1,6),(3,117,1),(6,126,8),(12,225,38),(11,193,4),(22,289,99),(23,228,65),(14,90,304),(13,278,188),(19,234,270),(24,80,209),(26,54,311),(25,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,40,49),(20,152,153),(10,168,21),(18,31,134),(21,88,234),(17,82,19),(5,112,113),(4,68,69),(12,74,188),(11,155,20),(22,5,151),(23,239,95),(14,220,23),(13,228,17),(19,126,190),(24,61,290),(26,67,332),(25,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,26,80),(20,8,62),(10,185,68),(18,24,140),(21,180,21),(17,25,76),(8,8,35),(7,27,4),(12,41,158),(11,23,145),(22,13,165),(23,242,101),(14,251,108),(13,213,55),(19,251,23),(24,236,146),(26,72,338),(25,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,0,11),(9,22,41),(20,205,173),(10,52,27),(18,104,16),(21,307,164),(16,64,35),(5,140,87),(4,148,93),(12,243,147),(11,76,240),(22,288,139),(23,189,63),(14,283,248),(13,178,148),(19,94,186),(24,192,172),(26,150,69),(25,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,28,49),(20,51,60),(10,196,199),(18,144,71),(21,2,181),(15,77,51),(3,127,135),(6,5,14),(12,107,26),(11,165,88),(22,102,281),(23,26,180),(14,133,139),(13,168,174),(19,250,51),(24,253,257),(26,12,289),(25,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,8,73),(20,70,84),(10,67,77),(18,97,21),(21,93,264),(16,5,101),(8,20,29),(7,5,13),(12,201,119),(11,187,112),(22,295,150),(23,192,71),(14,16,36),(13,163,179),(19,212,15),(24,8,22),(26,155,78),(25,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,66,49),(20,216,121),(10,98,184),(18,85,36),(21,281,157),(16,113,111),(5,106,122),(4,52,63),(12,121,71),(11,172,118),(22,313,177),(23,196,86),(14,88,197),(13,140,252),(19,165,281),(24,351,68),(26,159,90),(25,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,71,57),(20,64,2),(10,28,135),(18,127,87),(21,294,171),(15,114,121),(3,102,24),(6,62,125),(12,251,202),(11,15,227),(22,123,6),(23,32,201),(14,226,81),(13,126,274),(19,19,145),(24,71,153),(26,21,309),(25,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,21,57),(20,13,69),(10,156,114),(18,69,54),(21,258,148),(16,30,58),(5,74,155),(4,107,35),(12,9,254),(11,21,7),(22,19,221),(23,204,107),(14,188,136),(13,96,45),(19,231,78),(24,167,306),(26,169,109),(25,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,10,5),(9,7,2),(20,90,192),(10,174,170),(18,61,59),(21,40,249),(16,82,8),(8,0,51),(7,46,43),(12,223,222),(11,132,129),(22,28,234),(23,208,115),(14,219,215),(13,84,79),(19,57,203),(24,337,158),(26,173,114),(25,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,16,19),(9,64,65),(20,25,12),(10,205,51),(18,49,73),(21,230,139),(16,71,17),(5,43,32),(4,24,6),(12,148,172),(11,115,139),(22,46,265),(23,213,130),(14,287,79),(13,57,150),(19,306,168),(24,322,215),(26,179,123),(25,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,55,17),(20,163,24),(10,148,56),(18,84,130),(21,31,259),(15,6,94),(5,57,18),(4,59,21),(12,230,28),(11,77,121),(22,180,98),(23,49,250),(14,168,45),(13,34,212),(19,286,166),(24,224,145),(26,39,346),(25,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,20,73),(20,37,176),(10,39,204),(18,30,90),(21,211,130),(16,0,85),(5,14,61),(4,80,130),(12,37,98),(11,215,28),(22,68,308),(23,222,150),(14,93,18),(13,14,256),(19,76,261),(24,144,107),(26,190,143),(25,0,155),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,18,9),(9,83,57),(20,31,99),(10,0,43),(18,60,152),(21,103,37),(15,105,106),(8,34,14),(7,48,25),(12,77,180),(11,40,134),(22,217,149),(23,58,5),(14,1,63),(13,285,41),(19,181,90),(24,211,242),(26,52,17),(25,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,63,80),(20,46,124),(10,85,138),(18,12,110),(21,186,121),(16,39,43),(5,144,96),(4,149,96),(12,170,20),(11,64,162),(22,89,30),(23,226,171),(14,192,255),(13,284,47),(19,143,55),(24,303,344),(26,199,160),(25,0,159),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,14,7),(9,8,73),(20,155,84),(10,67,169),(18,142,21),(21,131,81),(17,83,97),(3,44,92),(6,19,68),(12,66,189),(11,230,97),(22,163,109),(23,8,240),(14,298,134),(13,267,97),(19,192,119),(24,336,67),(26,127,97),(25,0,162),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,79,17),(20,11,208),(10,83,2),(18,137,28),(21,226,176),(17,26,46),(5,52,28),(4,41,17),(12,29,163),(11,95,229),(22,168,122),(23,9,246),(14,33,212),(13,257,132),(19,16,249),(24,156,261),(26,132,108),(25,0,164),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,6,3),(9,68,17),(20,132,119),(10,115,182),(18,17,190),(21,151,123),(15,131,82),(3,77,64),(6,116,102),(12,63,1),(11,101,41),(22,278,247),(23,78,53),(14,233,27),(13,193,283),(19,142,108),(24,348,232),(26,77,58),(25,0,170),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,20,21),(9,53,49),(20,202,27),(10,134,15),(18,11,195),(21,246,225),(15,67,23),(5,95,148),(4,157,54),(12,23,228),(11,217,167),(22,286,264),(23,80,62),(14,270,113),(13,181,6),(19,265,237),(24,177,78),(26,82,65),(25,0,171),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,2,1),(9,78,33),(20,35,103),(10,188,84),(18,101,67),(21,175,163),(17,99,72),(5,153,92),(4,13,103),(12,55,12),(11,36,255),(22,222,206),(23,23,10),(14,228,100),(13,175,33),(19,160,136),(24,135,56),(26,152,141),(25,0,173),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,4,13),(9,23,25),(20,144,66),(10,171,112),(18,3,205),(21,124,115),(15,53,33),(3,55,89),(6,38,79),(12,199,181),(11,196,174),(22,303,294),(23,85,77),(14,44,264),(13,154,81),(19,208,198),(24,165,124),(26,88,85),(25,0,175),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,12,17),(9,76,80),(20,17,213),(10,58,46),(18,177,174),(21,304,303),(16,31,27),(3,9,129),(6,59,39),(12,0,257),(11,87,86),(22,178,176),(23,251,249),(14,258,238),(13,142,123),(19,304,298),(24,94,85),(26,231,230),(25,0,176),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (forall_append (checkRows_sound orbitTable_ok rowChunk_6) (checkRows_sound orbitTable_ok rowChunk_7)))))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 :=
  A249609OrbitProof.all_rows
