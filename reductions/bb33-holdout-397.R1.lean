import OMAStatements.S_bb33_holdout_397
import Mathlib

-- Reduction bb33-holdout-397.R1 of bb33-holdout-397
-- Credit: @bigdegenenergy

/-!
Reduction of BB(3,3) holdout no. 397 to a 6-symbol Mealy transducer cascade.

Flipping the Turing machine left-to-right separates its dynamics into:
1. `H1` (elementary, proved separately in `bb33-holdout-397.R1.H1.lean`): the left-side
   emitter grows by `[0, 2, 2, 2]` every 6 bounces and returns states `C, A, A, C, B, A`.
2. `H2` (open): a pure 3-state Mealy transducer cascade on `Fin 6` acting on a finite
   right-side tape `List (Fin 3)` driven by `a (a c d e)^∞` never hits `(c, 0)` or `(e, 0)`.

Why `H2` is strictly easier than the original target: `H2` removes the two-way infinite
tape `ℤ → Fin 3`, `Function.update`, `Option Config`, mirror symmetry, and the growing
left-side emitter. It asks only whether iterating an 18-entry Mealy table on `List (Fin 3)`
via a structurally recursive list function ever returns `none`.
-/

open OMA.S_bb33_holdout_397

namespace OMA.R_bb33_holdout_397_R1

private def frule : State → Fin 3 → Option (Fin 3 × ℤ × State)
  | .A, 0 => some (1, -1, .B)
  | .A, 1 => some (1, 1, .B)
  | .A, 2 => some (2, 1, .C)
  | .B, 0 => some (1, 1, .A)
  | .B, 1 => some (2, -1, .B)
  | .B, 2 => some (1, -1, .B)
  | .C, 0 => none
  | .C, 1 => some (0, 1, .A)
  | .C, 2 => some (2, 1, .A)

private def fstep (c : Config) : Option Config :=
  (frule c.state (c.tape c.head)).map fun t =>
    { state := t.2.2
      head := c.head + t.2.1
      tape := Function.update c.tape c.head t.1 }

private def fstepN : ℕ → Config → Option Config
  | 0, c => some c
  | n + 1, c => (fstep c).bind (fstepN n)

private def mkTape (L R : List (Fin 3)) : ℤ → Fin 3 := fun i =>
  if 0 ≤ i then R.getD i.toNat 0
  else L.getD (-i - 1).toNat 0

private def Lblocks : ℕ → List (Fin 3)
  | 0 => [2, 1]
  | k + 1 => 2 :: 2 :: 2 :: 0 :: Lblocks k

private def Lrev (k : ℕ) : List (Fin 3) := 2 :: 2 :: 0 :: Lblocks k

private def bounceLeft (L L' : List (Fin 3)) (q : State) : Prop :=
  ∀ (R : List (Fin 3)),
    ∃ m : ℕ, fstepN m { state := .B, head := -1, tape := mkTape L R } =
      some { state := q, head := 0, tape := mkTape L' R }

private abbrev Sym := Fin 6

private def tStep : Sym → Fin 3 → Option (Fin 3 × Option Sym)
  | 0, 0 => some (1, none)
  | 0, 1 => some (2, some 1)
  | 0, 2 => some (1, some 2)
  | 1, 0 => some (2, some 0)
  | 1, 1 => some (2, none)
  | 1, 2 => some (1, none)
  | 2, 0 => none
  | 2, 1 => some (2, some 3)
  | 2, 2 => some (1, some 0)
  | 3, 0 => some (2, some 1)
  | 3, 1 => some (1, some 5)
  | 3, 2 => some (2, some 4)
  | 4, 0 => none
  | 4, 1 => some (1, some 3)
  | 4, 2 => some (2, some 0)
  | 5, 0 => some (1, some 3)
  | 5, 1 => some (1, some 0)
  | 5, 2 => some (2, some 3)

private def pushList : List (Fin 3) → Sym → Option (List (Fin 3))
  | [], 0 => some [1]
  | [], 1 => some [2, 1]
  | [], 2 => none
  | [], 3 => some [2, 2, 1]
  | [], 4 => none
  | [], 5 => some [1, 2, 2, 1]
  | v :: vs, x =>
    match tStep x v with
    | none => none
    | some (v', none) => some (v' :: vs)
    | some (v', some y) => (pushList vs y).map (v' :: ·)

private def inSym : ℕ → Sym
  | 0 => 0
  | n + 1 => match n % 4 with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | _ => 4

private def pipeRun : ℕ → Option (List (Fin 3))
  | 0 => some []
  | n + 1 => (pipeRun n).bind fun t => pushList t (inSym n)

private def mirrorCfg (c : Config) : Config :=
  { state := c.state, head := -c.head, tape := fun i => c.tape (-i) }

private lemma frule_eq_mirror (q : State) (s : Fin 3) :
    (rule q s).map (fun t => (t.1, -t.2.1, t.2.2)) = frule q s := by
  cases q <;> fin_cases s <;> rfl

private lemma update_comp_neg (f : ℤ → Fin 3) (h : ℤ) (w : Fin 3) :
    (fun i => Function.update f h w (-i)) = Function.update (fun i => f (-i)) (-h) w := by
  funext i
  by_cases hi : i = -h
  · subst hi; simp
  · have : -i ≠ h := fun heq => hi (by omega)
    simp [Function.update, hi, this]

private lemma step_mirror (c : Config) :
    (step c).map mirrorCfg = fstep (mirrorCfg c) := by
  unfold step fstep mirrorCfg
  have hr := frule_eq_mirror c.state (c.tape c.head)
  simp only [neg_neg]
  rw [← hr]
  cases rule c.state (c.tape c.head) with
  | none => rfl
  | some t =>
    simp only [Option.map_some]
    congr 1
    simp only [Config.mk.injEq, true_and]
    refine ⟨by omega, ?_⟩
    exact update_comp_neg c.tape c.head t.1

private def stepN : ℕ → Config → Option Config
  | 0, c => some c
  | n + 1, c => (step c).bind (stepN n)

private lemma stepN_map_mirror (m : ℕ) (c : Config) :
    (stepN m c).map mirrorCfg = fstepN m (mirrorCfg c) := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    unfold stepN fstepN
    rw [← step_mirror c]
    cases step c with
    | none => rfl
    | some c' => exact ih c'

private lemma run_eq_stepN (n : ℕ) : run n = stepN n start := by
  have hadd : ∀ m c, (stepN m c).bind step = stepN (m + 1) c := by
    intro m
    induction m with
    | zero => intro c; simp [stepN]
    | succ m ih =>
      intro c; unfold stepN
      cases step c with
      | none => rfl
      | some c' => exact ih c'
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih, hadd]

private lemma run_map_mirror (n : ℕ) : (run n).map mirrorCfg = fstepN n (mirrorCfg start) := by
  rw [run_eq_stepN, stepN_map_mirror]

private lemma fstepN_add (m n : ℕ) (c : Config) :
    fstepN (m + n) c = (fstepN m c).bind (fstepN n) := by
  induction m generalizing c with
  | zero => simp [fstepN]
  | succ m ih =>
    rw [Nat.succ_add, fstepN, fstepN]
    cases fstep c with
    | none => rfl
    | some c' => exact ih c'

private lemma fstepN_ne_none_of_le {m n : ℕ} {c c' : Config}
    (h : fstepN m c = some c') (hle : n ≤ m) : fstepN n c ≠ none := by
  intro hn
  have hadd : fstepN (n + (m - n)) c = (fstepN n c).bind (fstepN (m - n)) := fstepN_add n (m - n) c
  rw [Nat.add_sub_of_le hle, h, hn] at hadd
  exact absurd hadd (by simp)

private lemma fstepN_trans {m₁ m₂ : ℕ} {c₁ c₂ c₃ : Config}
    (h1 : fstepN m₁ c₁ = some c₂) (h2 : fstepN m₂ c₂ = some c₃) :
    fstepN (m₁ + m₂) c₁ = some c₃ := by
  rw [fstepN_add, h1]; exact h2

private lemma fstepN_one {c c' : Config} (h : fstep c = some c') : fstepN 1 c = some c' := by
  simp [fstepN, h]

private lemma neverHalts_of_chain (c : ℕ → Config)
    (hstep : ∀ k, ∃ m : ℕ, 1 ≤ m ∧ fstepN m (c k) = some (c (k + 1))) :
    ∀ n : ℕ, fstepN n (c 0) ≠ none := by
  have hreach : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ fstepN m (c 0) = some (c k) := by
    intro k
    induction k with
    | zero => exact ⟨0, le_rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨m₁, hm₁, h1⟩
      rcases hstep k with ⟨m₂, hm₂, h2⟩
      exact ⟨m₁ + m₂, by omega, fstepN_trans h1 h2⟩
  intro n
  rcases hreach n with ⟨m, hm, hr⟩
  exact fstepN_ne_none_of_le hr hm

private def shiftTape (d : ℤ) (t : ℤ → Fin 3) : ℤ → Fin 3 := fun i => t (i - d)

private def shiftCfg (d : ℤ) (c : Config) : Config :=
  { state := c.state, head := c.head + d, tape := shiftTape d c.tape }

private lemma fstep_shift (d : ℤ) (c : Config) :
    (fstep c).map (shiftCfg d) = fstep (shiftCfg d c) := by
  unfold fstep shiftCfg shiftTape
  have ht : c.tape (c.head + d - d) = c.tape c.head := by congr 1; omega
  rw [ht]
  cases frule c.state (c.tape c.head) with
  | none => rfl
  | some t =>
    simp only [Option.map_some]
    congr 1
    simp only [Config.mk.injEq, true_and]
    refine ⟨by omega, ?_⟩
    funext i
    by_cases hi : i = c.head + d
    · subst hi; simp
    · have : i - d ≠ c.head := fun heq => hi (by omega)
      simp [Function.update, hi, this]

private lemma fstepN_shift (d : ℤ) (m : ℕ) (c : Config) :
    (fstepN m c).map (shiftCfg d) = fstepN m (shiftCfg d c) := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    unfold fstepN
    rw [← fstep_shift d c]
    cases fstep c with
    | none => rfl
    | some c' => simpa using ih c'

private def entersFrom (R : List (Fin 3)) (q : State) (R' : List (Fin 3)) : Prop :=
  ∀ (t : ℤ → Fin 3), (∀ i : ℕ, t i = R.getD i 0) →
    ∃ m : ℕ, fstepN m { state := q, head := 0, tape := t } =
      some { state := .B, head := -1,
             tape := fun i => if 0 ≤ i then R'.getD i.toNat 0 else t i }

private def entersPair (q1 q2 : State) (R R' : List (Fin 3)) : Prop :=
  ∃ Rm : List (Fin 3), entersFrom R q1 Rm ∧ entersFrom Rm q2 R'

private lemma fstep_at_zero (q q' : State) (v w : Fin 3) (d : ℤ) (t : ℤ → Fin 3)
    (hv : t 0 = v) (hr : frule q v = some (w, d, q')) :
    fstep { state := q, head := 0, tape := t } =
      some { state := q', head := d, tape := Function.update t 0 w } := by
  unfold fstep; dsimp only
  rw [hv, hr]
  simp

private lemma entersFrom_at_one {vs vs' : List (Fin 3)} {q : State}
    (h : entersFrom vs q vs') (t : ℤ → Fin 3) (w : Fin 3)
    (hvs : ∀ i : ℕ, t (i + 1) = vs.getD i 0) :
    ∃ m : ℕ, fstepN m { state := q, head := 1, tape := Function.update t 0 w } =
      some { state := .B, head := 0,
             tape := fun i => if 0 ≤ i then (w :: vs').getD i.toNat 0 else t i } := by
  let t0 : ℤ → Fin 3 := fun j => (Function.update t 0 w) (j + 1)
  have ht0 : ∀ i : ℕ, t0 i = vs.getD i 0 := by
    intro i
    dsimp [t0]
    have hne : (i : ℤ) + 1 ≠ 0 := by omega
    simp [Function.update, hne, hvs i]
  rcases h t0 ht0 with ⟨m, hm⟩
  have hsh := fstepN_shift 1 m { state := q, head := 0, tape := t0 }
  rw [hm] at hsh
  refine ⟨m, ?_⟩
  have hcfg : shiftCfg 1 { state := q, head := 0, tape := t0 } =
      { state := q, head := 1, tape := Function.update t 0 w } := by
    simp only [shiftCfg, Config.mk.injEq, zero_add, true_and]
    funext i; dsimp [shiftTape, t0]; congr 1; omega
  rw [← hcfg, ← hsh]
  simp only [Option.map_some, Option.some.injEq, shiftCfg, Config.mk.injEq, neg_add_cancel, true_and]
  funext i
  dsimp [shiftTape, t0]
  by_cases hi : i < 0
  · have h1' : ¬ 1 ≤ i := by omega
    have h0' : i ≠ 0 := by omega
    have h2 : ¬ 0 ≤ i := by omega
    simp [h1', h0', h2, Function.update]
  · by_cases hi0 : i = 0
    · subst hi0; simp
    · have h1 : 0 ≤ i - 1 := by omega
      have h2 : 0 ≤ i := by omega
      simp only [h1, h2, ite_true]
      have hnat : i.toNat = (i - 1).toNat + 1 := by omega
      rw [hnat]
      rfl

private lemma entersFrom_left {vs : List (Fin 3)} {q : State} {v w : Fin 3}
    (hr : frule q v = some (w, -1, .B)) :
    entersFrom (v :: vs) q (w :: vs) := by
  intro t ht
  refine ⟨1, ?_⟩
  rw [fstepN_one (fstep_at_zero q .B v w (-1) t (by simpa using ht 0) hr)]
  congr 1; simp only [Config.mk.injEq, true_and]
  funext i
  by_cases hi : i < 0
  · have hne : i ≠ 0 := by omega
    have hn : ¬ 0 ≤ i := by omega
    simp [Function.update, hne, hn]
  · by_cases hi0 : i = 0
    · subst hi0; simp
    · have hp : 0 ≤ i := by omega
      have hne : i ≠ 0 := by omega
      simp only [Function.update, hne, ite_false, hp, ite_true]
      have hnat : i.toNat = (i.toNat - 1) + 1 := by omega
      have hcast' : ((i.toNat - 1 + 1 : ℕ) : ℤ) = i := by omega
      have hti := ht (i.toNat - 1 + 1)
      rw [hcast'] at hti
      rw [hti, hnat]
      rfl

private lemma entersFrom_right {vs vs' : List (Fin 3)} {q qr : State} {v w w' : Fin 3}
    (hr1 : frule q v = some (w, 1, qr))
    (hr2 : frule .B w = some (w', -1, .B))
    (hvs : entersFrom vs qr vs') :
    entersFrom (v :: vs) q (w' :: vs') := by
  intro t ht
  have h1 := fstep_at_zero q qr v w 1 t (by simpa using ht 0) hr1
  have htail : ∀ i : ℕ, t (i + 1) = vs.getD i 0 := by
    intro i; have := ht (i + 1); simpa using this
  rcases entersFrom_at_one hvs t w htail with ⟨m, hm⟩
  have h2 : fstep { state := .B, head := 0,
                    tape := fun i => if 0 ≤ i then (w :: vs').getD i.toNat 0 else t i } =
      some { state := .B, head := -1,
             tape := fun i => if 0 ≤ i then (w' :: vs').getD i.toNat 0 else t i } := by
    rw [fstep_at_zero .B .B w w' (-1) _ (by simp) hr2]
    congr 1; simp only [Config.mk.injEq, zero_add, true_and]
    funext i
    by_cases hi : i < 0
    · have hne : i ≠ 0 := by omega
      have hn : ¬ 0 ≤ i := by omega
      simp [Function.update, hne, hn]
    · by_cases hi0 : i = 0
      · subst hi0; simp
      · have hp : 0 ≤ i := by omega
        have hne : i ≠ 0 := by omega
        simp only [Function.update, hne, ite_false, hp, ite_true]
        have hnat : i.toNat = (i.toNat - 1) + 1 := by omega
        rw [hnat]; rfl
  refine ⟨1 + (m + 1), ?_⟩
  exact fstepN_trans (fstepN_one h1) (fstepN_trans hm (fstepN_one h2))

private lemma entersFrom_C_1 {vs vs' : List (Fin 3)}
    (hvs : entersPair .A .A vs vs') :
    entersFrom (1 :: vs) .C (2 :: vs') := by
  rcases hvs with ⟨vm, h1, h2⟩
  intro t ht
  have hs1 := fstep_at_zero .C .A 1 0 1 t (by simpa using ht 0) rfl
  have htail : ∀ i : ℕ, t (i + 1) = vs.getD i 0 := by
    intro i; have := ht (i + 1); simpa using this
  rcases entersFrom_at_one h1 t 0 htail with ⟨m1, hm1⟩
  let tm : ℤ → Fin 3 := fun i => if 0 ≤ i then (0 :: vm).getD i.toNat 0 else t i
  have hs2 := fstep_at_zero .B .A 0 1 1 tm (by simp [tm]) rfl
  have htail2 : ∀ i : ℕ, tm (i + 1) = vm.getD i 0 := by
    intro i
    dsimp [tm]
    have hp : (0 : ℤ) ≤ (i : ℤ) + 1 := by omega
    simp only [hp, ite_true]
    have hnat : ((i : ℤ) + 1).toNat = i + 1 := by omega
    rfl
  rcases entersFrom_at_one h2 tm 1 htail2 with ⟨m2, hm2⟩
  have hs3 : fstep { state := .B, head := 0,
                     tape := fun i => if 0 ≤ i then (1 :: vs').getD i.toNat 0 else tm i } =
      some { state := .B, head := -1,
             tape := fun i => if 0 ≤ i then (2 :: vs').getD i.toNat 0 else t i } := by
    rw [fstep_at_zero .B .B 1 2 (-1) _ (by simp) rfl]
    congr 1; simp only [Config.mk.injEq, zero_add, true_and]
    funext i
    by_cases hi : i < 0
    · have hne : i ≠ 0 := by omega
      have hn : ¬ 0 ≤ i := by omega
      simp [Function.update, hne, hn, tm]
    · by_cases hi0 : i = 0
      · subst hi0; simp
      · have hp : 0 ≤ i := by omega
        have hne : i ≠ 0 := by omega
        simp only [Function.update, hne, ite_false, hp, ite_true]
        have hnat : i.toNat = (i.toNat - 1) + 1 := by omega
        rw [hnat]; rfl
  refine ⟨1 + (m1 + (1 + (m2 + 1))), ?_⟩
  exact fstepN_trans (fstepN_one hs1)
    (fstepN_trans hm1 (fstepN_trans (fstepN_one hs2) (fstepN_trans hm2 (fstepN_one hs3))))

private def realizes (x : Sym) (R R' : List (Fin 3)) : Prop :=
  match x with
  | 0 => entersFrom R .A R'
  | 1 => entersFrom R .B R'
  | 2 => entersFrom R .C R'
  | 3 => entersPair .A .A R R'
  | 4 => entersPair .C .B R R'
  | 5 => entersPair .B .C R R'

private lemma entersFrom_of_zero {q : State} {R' : List (Fin 3)}
    (h : entersFrom [0] q R') : entersFrom [] q R' := by
  intro t ht
  exact h t (fun i => by have := ht i; cases i <;> simpa using this)

private theorem pushList_sound : ∀ (R : List (Fin 3)) (x : Sym) (R' : List (Fin 3)),
    pushList R x = some R' → realizes x R R' := by
  intro R
  have hA0 : entersFrom [] .A [1] :=
    entersFrom_of_zero (entersFrom_left (vs := []) rfl)
  have hB0 : entersFrom [] .B [2, 1] :=
    entersFrom_of_zero (entersFrom_right (vs := []) (vs' := [1]) rfl rfl hA0)
  have hA1 : entersFrom [1] .A [2, 2, 1] :=
    entersFrom_right (vs := []) (vs' := [2, 1]) rfl rfl hB0
  induction R with
  | nil =>
    intro x R' hp
    fin_cases x <;> simp [pushList] at hp
    · subst hp; exact hA0
    · subst hp; exact hB0
    · subst hp; exact ⟨[1], hA0, hA1⟩
    · subst hp
      refine ⟨[2, 1], hB0, ?_⟩
      exact entersFrom_right (vs := [1]) (vs' := [2, 2, 1]) rfl rfl hA1
  | cons v vs ih =>
    intro x R' hp
    fin_cases x <;> fin_cases v
    · simp [pushList, tStep] at hp; subst hp; exact entersFrom_left rfl
    · simp [pushList, tStep] at hp; rcases hp with ⟨r, hr, rfl⟩
      exact entersFrom_right rfl rfl (ih 1 r hr)
    · simp [pushList, tStep] at hp; rcases hp with ⟨r, hr, rfl⟩
      exact entersFrom_right rfl rfl (ih 2 r hr)
    · simp [pushList, tStep] at hp; rcases hp with ⟨r, hr, rfl⟩
      exact entersFrom_right rfl rfl (ih 0 r hr)
    · simp [pushList, tStep] at hp; subst hp; exact entersFrom_left rfl
    · simp [pushList, tStep] at hp; subst hp; exact entersFrom_left rfl
    · simp [pushList, tStep] at hp
    · simp [pushList, tStep] at hp; rcases hp with ⟨r, hr, rfl⟩
      exact entersFrom_C_1 (ih 3 r hr)
    · simp [pushList, tStep] at hp; rcases hp with ⟨r, hr, rfl⟩
      exact entersFrom_right rfl rfl (ih 0 r hr)
    · simp [pushList, tStep] at hp; rcases hp with ⟨r, hr, rfl⟩
      exact ⟨1 :: vs, entersFrom_left rfl, entersFrom_right rfl rfl (ih 1 r hr)⟩
    · simp [pushList, tStep] at hp; rcases hp with ⟨r, hr, rfl⟩
      rcases ih 5 r hr with ⟨vm, hvm1, hvm2⟩
      exact ⟨2 :: vm, entersFrom_right rfl rfl hvm1, entersFrom_right rfl rfl hvm2⟩
    · simp [pushList, tStep] at hp; rcases hp with ⟨r, hr, rfl⟩
      rcases ih 4 r hr with ⟨vm, hvm1, hvm2⟩
      exact ⟨1 :: vm, entersFrom_right rfl rfl hvm1, entersFrom_right rfl rfl hvm2⟩
    · simp [pushList, tStep] at hp
    · simp [pushList, tStep] at hp; rcases hp with ⟨r, hr, rfl⟩
      exact ⟨2 :: r, entersFrom_C_1 (ih 3 r hr), entersFrom_left rfl⟩
    · simp [pushList, tStep] at hp; rcases hp with ⟨r, hr, rfl⟩
      exact ⟨1 :: r, entersFrom_right rfl rfl (ih 0 r hr), entersFrom_left rfl⟩
    · simp [pushList, tStep] at hp; rcases hp with ⟨r, hr, rfl⟩
      rcases ih 3 r hr with ⟨vm, hvm1, hvm2⟩
      exact ⟨2 :: vm, entersFrom_right rfl rfl hvm1, entersFrom_right rfl rfl hvm2⟩
    · simp [pushList, tStep] at hp; rcases hp with ⟨r, hr, rfl⟩
      exact ⟨2 :: vs, entersFrom_left rfl, entersFrom_right rfl rfl (ih 0 r hr)⟩
    · simp [pushList, tStep] at hp; rcases hp with ⟨r, hr, rfl⟩
      rcases ih 3 r hr with ⟨vm, hvm1, hvm2⟩
      exact ⟨1 :: vs, entersFrom_left rfl, entersFrom_C_1 ⟨vm, hvm1, hvm2⟩⟩

private lemma enters_mkTape {L R R' : List (Fin 3)} {q : State}
    (h : entersFrom R q R') :
    ∃ m : ℕ, fstepN m { state := q, head := 0, tape := mkTape L R } =
      some { state := .B, head := -1, tape := mkTape L R' } := by
  rcases h (mkTape L R) (fun i => by simp [mkTape]) with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [hm]
  congr 1; simp only [Config.mk.injEq, true_and]
  funext i; unfold mkTape
  by_cases hi : 0 ≤ i <;> simp [hi]

private lemma chain_step {L L' R R' : List (Fin 3)} {q q' : State}
    (he : entersFrom R q R') (hb : bounceLeft L L' q') :
    ∃ m : ℕ, 1 ≤ m ∧
      fstepN m { state := q, head := 0, tape := mkTape L R } =
        some { state := q', head := 0, tape := mkTape L' R' } := by
  rcases enters_mkTape (L := L) he with ⟨m1, hm1⟩
  rcases hb R' with ⟨m2, hm2⟩
  refine ⟨m1 + m2, ?_, fstepN_trans hm1 hm2⟩
  cases m1 with
  | zero => simp [fstepN] at hm1
  | succ m1 => omega

private def setList : List (Fin 3) → ℕ → Fin 3 → List (Fin 3)
  | [], 0, w => [w]
  | [], n + 1, w => 0 :: setList [] n w
  | _ :: xs, 0, w => w :: xs
  | x :: xs, n + 1, w => x :: setList xs n w

private lemma getD_setList (L : List (Fin 3)) (n i : ℕ) (w : Fin 3) :
    (setList L n w).getD i 0 = if i = n then w else L.getD i 0 := by
  induction L generalizing n i with
  | nil =>
    induction n generalizing i with
    | zero => cases i <;> simp [setList]
    | succ n ih =>
      cases i with
      | zero => simp [setList]
      | succ i =>
        simp only [setList, List.getD_cons_succ]
        rw [ih i]
        simp
  | cons x xs ih =>
    cases n with
    | zero => cases i <;> simp [setList]
    | succ n =>
      cases i with
      | zero => simp [setList]
      | succ i =>
        simp only [setList, List.getD_cons_succ]
        rw [ih n i]
        simp

private lemma mkTape_update_neg (L R : List (Fin 3)) (p : ℕ) (w : Fin 3) :
    Function.update (mkTape L R) (-(p : ℤ) - 1) w = mkTape (setList L p w) R := by
  funext i
  by_cases hi : 0 ≤ i
  · have hne : i ≠ -(p : ℤ) - 1 := by omega
    simp [Function.update, hne, mkTape, hi]
  · by_cases hp : i = -(p : ℤ) - 1
    · subst hp
      have hnat : (-(-(p : ℤ) - 1) - 1).toNat = p := by omega
      simp only [Function.update_self]
      unfold mkTape; rw [if_neg hi, hnat, getD_setList, if_pos rfl]
    · have hnat : (-i - 1).toNat ≠ p := by omega
      simp only [Function.update_of_ne hp]
      unfold mkTape; rw [if_neg hi, if_neg hi, getD_setList, if_neg hnat]

private def lRun : ℕ → State → ℕ → List (Fin 3) → Option (State × List (Fin 3))
  | 0, _, _, _ => none
  | fuel + 1, q, p, L =>
    match frule q (L.getD p 0) with
    | none => none
    | some (w, d, q') =>
      let L' := setList L p w
      if d = 1 then
        if p = 0 then some (q', L')
        else lRun fuel q' (p - 1) L'
      else if d = -1 then
        lRun fuel q' (p + 1) L'
      else none

private lemma lRun_sound : ∀ fuel q p L q' L' R,
    lRun fuel q p L = some (q', L') →
    ∃ m : ℕ, fstepN m { state := q, head := -(p : ℤ) - 1, tape := mkTape L R } =
      some { state := q', head := 0, tape := mkTape L' R } := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [lRun] at h
  | succ fuel ih =>
    intro q p L q' L' R h
    unfold lRun at h
    have ht : mkTape L R (-(p : ℤ) - 1) = L.getD p 0 := by
      have hn : ¬ 0 ≤ -(p : ℤ) - 1 := by omega
      have hnat : (-(-(p : ℤ) - 1) - 1).toNat = p := by omega
      unfold mkTape; rw [if_neg hn, hnat]
    cases hr : frule q (L.getD p 0) with
    | none => rw [hr] at h; simp at h
    | some t =>
      rcases t with ⟨w, d, q1⟩
      rw [hr] at h
      simp only at h
      have hs : fstep { state := q, head := -(p : ℤ) - 1, tape := mkTape L R } =
          some { state := q1, head := -(p : ℤ) - 1 + d, tape := mkTape (setList L p w) R } := by
        unfold fstep; dsimp only; rw [ht, hr]
        simp only [Option.map_some]
        congr 1; simp only [Config.mk.injEq, true_and]
        exact mkTape_update_neg L R p w
      by_cases hd1 : d = 1
      · subst hd1
        simp only [ite_true] at h
        by_cases hp0 : p = 0
        · subst hp0
          simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨1, fstepN_one (by simpa using hs)⟩
        · simp only [hp0, ite_false] at h
          rcases ih q1 (p - 1) (setList L p w) q' L' R h with ⟨m, hm⟩
          have hhd : -((p - 1 : ℕ) : ℤ) - 1 = -(p : ℤ) - 1 + 1 := by omega
          rw [hhd] at hm
          exact ⟨1 + m, fstepN_trans (fstepN_one hs) hm⟩
      · by_cases hdm1 : d = -1
        · subst hdm1
          simp only [hd1, ite_false, ite_true] at h
          rcases ih q1 (p + 1) (setList L p w) q' L' R h with ⟨m, hm⟩
          have hhd : -((p + 1 : ℕ) : ℤ) - 1 = -(p : ℤ) - 1 + -1 := by omega
          rw [hhd] at hm
          exact ⟨1 + m, fstepN_trans (fstepN_one hs) hm⟩
        · simp [hd1, hdm1] at h

private lemma bounce_of_lRun {L L' : List (Fin 3)} {q : State} (fuel : ℕ)
    (h : lRun fuel .B 0 L = some (q, L')) : bounceLeft L L' q :=
  fun R => lRun_sound fuel .B 0 L q L' R h

private lemma init_reach :
    ∃ m : ℕ, fstepN m (mirrorCfg start) =
      some { state := .A, head := 0,
             tape := mkTape (Lrev 0) [1, 1, 1, 2, 2, 2, 2, 2, 1] } := by
  have hstart : mirrorCfg start = { state := .A, head := 0, tape := mkTape [] [] } := by
    simp only [mirrorCfg, start, Config.mk.injEq, neg_zero, true_and]
    funext i; unfold mkTape; by_cases hi : 0 ≤ i <;> simp [hi]
  rw [hstart]
  have hs0 : entersFrom [] .A [1] := by
    simpa [realizes] using (pushList_sound [] 0 [1] rfl)
  have hs1 : entersFrom [1] .A [2, 2, 1] := by
    simpa [realizes] using (pushList_sound [1] 0 [2, 2, 1] rfl)
  have hs2 : entersFrom [2, 2, 1] .C [1, 1, 2, 2, 2, 1] := by
    simpa [realizes] using (pushList_sound [2, 2, 1] 2 [1, 1, 2, 2, 2, 1] rfl)
  have hs3 : entersPair .A .A [1, 1, 2, 2, 2, 1] [1, 1, 1, 1, 1, 2, 2, 2, 1] := by
    simpa [realizes] using (pushList_sound [1, 1, 2, 2, 2, 1] 3 [1, 1, 1, 1, 1, 2, 2, 2, 1] rfl)
  have hs4 : entersPair .C .B [1, 1, 1, 1, 1, 2, 2, 2, 1] [1, 1, 1, 2, 2, 2, 2, 2, 1] := by
    simpa [realizes] using (pushList_sound [1, 1, 1, 1, 1, 2, 2, 2, 1] 4 [1, 1, 1, 2, 2, 2, 2, 2, 1] rfl)
  rcases hs3 with ⟨Rm3, h3a, h3b⟩
  rcases hs4 with ⟨Rm4, h4a, h4b⟩
  have hb0 : bounceLeft [] [1] .A := bounce_of_lRun 20 rfl
  have hb1 : bounceLeft [1] [2, 1] .C := bounce_of_lRun 20 rfl
  have hb2 : bounceLeft [2, 1] [0, 2, 1] .A := bounce_of_lRun 20 rfl
  have hb3 : bounceLeft [0, 2, 1] [1, 2, 1] .A := bounce_of_lRun 20 rfl
  have hb4 : bounceLeft [1, 2, 1] [2, 0, 2, 1] .C := bounce_of_lRun 20 rfl
  have hb5 : bounceLeft [2, 0, 2, 1] [1, 1, 2, 1] .B := bounce_of_lRun 20 rfl
  have hb6 : bounceLeft [1, 1, 2, 1] (Lrev 0) .A := bounce_of_lRun 20 rfl
  rcases chain_step hs0 hb0 with ⟨m0, _, hm0⟩
  rcases chain_step hs1 hb1 with ⟨m1, _, hm1⟩
  rcases chain_step hs2 hb2 with ⟨m2, _, hm2⟩
  rcases chain_step h3a hb3 with ⟨m3, _, hm3⟩
  rcases chain_step h3b hb4 with ⟨m4, _, hm4⟩
  rcases chain_step h4a hb5 with ⟨m5, _, hm5⟩
  rcases chain_step h4b hb6 with ⟨m6, _, hm6⟩
  exact ⟨m0 + (m1 + (m2 + (m3 + (m4 + (m5 + m6))))),
    fstepN_trans hm0 (fstepN_trans hm1 (fstepN_trans hm2
      (fstepN_trans hm3 (fstepN_trans hm4 (fstepN_trans hm5 hm6)))))⟩

/-- Step 1 (elementary, proved separately): the left side executes a 6-bounce cycle
on `Lrev k`, emitting `C, A, A, C, B, A` and growing to `Lrev (k + 1)`. -/
def H1 : Prop :=
  let blocks : ℕ → List (Fin 3) :=
    Nat.rec [2, 1] fun _ prev => 2 :: 2 :: 2 :: 0 :: prev
  let frule' : State → Fin 3 → Option (Fin 3 × ℤ × State) := fun q s =>
    match q, s with
    | .A, 0 => some (1, -1, .B) | .A, 1 => some (1, 1, .B) | .A, 2 => some (2, 1, .C)
    | .B, 0 => some (1, 1, .A) | .B, 1 => some (2, -1, .B) | .B, 2 => some (1, -1, .B)
    | .C, 0 => none | .C, 1 => some (0, 1, .A) | .C, 2 => some (2, 1, .A)
  let fstep' : Config → Option Config := fun c =>
    (frule' c.state (c.tape c.head)).map fun t =>
      { state := t.2.2, head := c.head + t.2.1, tape := Function.update c.tape c.head t.1 }
  let fstepN' : ℕ → Config → Option Config := fun m c =>
    Nat.rec (some c) (fun _ acc => acc.bind fstep') m
  let mkTape' : List (Fin 3) → List (Fin 3) → ℤ → Fin 3 := fun L R i =>
    if 0 ≤ i then R.getD i.toNat 0 else L.getD (-i - 1).toNat 0
  let bounce : List (Fin 3) → List (Fin 3) → State → Prop := fun L L' q =>
    ∀ R, ∃ m, fstepN' m { state := .B, head := -1, tape := mkTape' L R } =
      some { state := q, head := 0, tape := mkTape' L' R }
  ∀ k : ℕ,
    bounce (2 :: 2 :: 0 :: blocks k) (blocks (k + 1)) .C ∧
    bounce (blocks (k + 1)) (0 :: blocks (k + 1)) .A ∧
    bounce (0 :: blocks (k + 1)) (1 :: blocks (k + 1)) .A ∧
    bounce (1 :: blocks (k + 1)) (2 :: 0 :: blocks (k + 1)) .C ∧
    bounce (2 :: 0 :: blocks (k + 1)) (1 :: 1 :: blocks (k + 1)) .B ∧
    bounce (1 :: 1 :: blocks (k + 1)) (2 :: 2 :: 0 :: blocks (k + 1)) .A

/-- Step 2 (open): the 6-symbol Mealy transducer cascade driven by `a (a c d e)^∞`
never halts. -/
def H2 : Prop :=
  let tStep' : Fin 6 → Fin 3 → Option (Fin 3 × Option (Fin 6)) := fun x v =>
    match x, v with
    | 0, 0 => some (1, none) | 0, 1 => some (2, some 1) | 0, 2 => some (1, some 2)
    | 1, 0 => some (2, some 0) | 1, 1 => some (2, none) | 1, 2 => some (1, none)
    | 2, 0 => none | 2, 1 => some (2, some 3) | 2, 2 => some (1, some 0)
    | 3, 0 => some (2, some 1) | 3, 1 => some (1, some 5) | 3, 2 => some (2, some 4)
    | 4, 0 => none | 4, 1 => some (1, some 3) | 4, 2 => some (2, some 0)
    | 5, 0 => some (1, some 3) | 5, 1 => some (1, some 0) | 5, 2 => some (2, some 3)
  let push : List (Fin 3) → Fin 6 → Option (List (Fin 3)) :=
    List.rec
      (fun x => match x with
        | 0 => some [1] | 1 => some [2, 1] | 2 => none
        | 3 => some [2, 2, 1] | 4 => none | 5 => some [1, 2, 2, 1])
      (fun v vs ih x => match tStep' x v with
        | none => none
        | some (v', none) => some (v' :: vs)
        | some (v', some y) => (ih y).map (v' :: ·))
  let sym : ℕ → Fin 6 := fun n =>
    match n with
    | 0 => 0
    | k + 1 => match k % 4 with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 4
  let prun : ℕ → Option (List (Fin 3)) := fun n =>
    Nat.rec (some []) (fun k acc => acc.bind fun t => push t (sym k)) n
  ∀ n : ℕ, prun n ≠ none

theorem main : H1 → H2 → type_of% @OMA.S_bb33_holdout_397.main := by
  intro h1 h2
  have h1_equiv :
      ∀ k : ℕ,
        bounceLeft (Lrev k) (Lblocks (k + 1)) .C ∧
        bounceLeft (Lblocks (k + 1)) (0 :: Lblocks (k + 1)) .A ∧
        bounceLeft (0 :: Lblocks (k + 1)) (1 :: Lblocks (k + 1)) .A ∧
        bounceLeft (1 :: Lblocks (k + 1)) (2 :: 0 :: Lblocks (k + 1)) .C ∧
        bounceLeft (2 :: 0 :: Lblocks (k + 1)) (1 :: 1 :: Lblocks (k + 1)) .B ∧
        bounceLeft (1 :: 1 :: Lblocks (k + 1)) (Lrev (k + 1)) .A := by
    have hblk : ∀ k, (Nat.rec [2, 1] (fun _ prev => 2 :: 2 :: 2 :: 0 :: prev) k) = Lblocks k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => exact congrArg (fun prev => 2 :: 2 :: 2 :: 0 :: prev) ih
    have hfr_eq : ∀ q s,
        ((match q, s with
        | State.A, (0 : Fin 3) => some (1, -1, State.B)
        | .A, 1 => some (1, 1, .B) | .A, 2 => some (2, 1, .C)
        | .B, 0 => some (1, 1, .A) | .B, 1 => some (2, -1, .B) | .B, 2 => some (1, -1, .B)
        | .C, 0 => none | .C, 1 => some (0, 1, .A) | .C, 2 => some (2, 1, .A)) : Option (Fin 3 × ℤ × State)) = frule q s := by
      intro q s; cases q <;> fin_cases s <;> rfl
    have hf_step : ∀ c : Config,
        Option.map (fun t : Fin 3 × ℤ × State => { state := t.2.2, head := c.head + t.2.1, tape := Function.update c.tape c.head t.1 })
          ((match c.state, c.tape c.head with
          | State.A, (0 : Fin 3) => some (1, -1, State.B)
          | .A, 1 => some (1, 1, .B) | .A, 2 => some (2, 1, .C)
          | .B, 0 => some (1, 1, .A) | .B, 1 => some (2, -1, .B) | .B, 2 => some (1, -1, .B)
          | .C, 0 => none | .C, 1 => some (0, 1, .A) | .C, 2 => some (2, 1, .A)) : Option (Fin 3 × ℤ × State)) = fstep c := by
      intro c; unfold fstep; rw [hfr_eq]
    have hfN : ∀ m c, Nat.rec (some c) (fun _ acc => acc.bind fun d =>
        Option.map (fun t : Fin 3 × ℤ × State => { state := t.2.2, head := d.head + t.2.1, tape := Function.update d.tape d.head t.1 })
          ((match d.state, d.tape d.head with
          | State.A, (0 : Fin 3) => some (1, -1, State.B)
          | .A, 1 => some (1, 1, .B) | .A, 2 => some (2, 1, .C)
          | .B, 0 => some (1, 1, .A) | .B, 1 => some (2, -1, .B) | .B, 2 => some (1, -1, .B)
          | .C, 0 => none | .C, 1 => some (0, 1, .A) | .C, 2 => some (2, 1, .A)) : Option (Fin 3 × ℤ × State))) m = fstepN m c := by
      intro m c
      have hbody : (fun d : Config => Option.map (fun t : Fin 3 × ℤ × State =>
          { state := t.2.2, head := d.head + t.2.1, tape := Function.update d.tape d.head t.1 })
          ((match d.state, d.tape d.head with
          | State.A, (0 : Fin 3) => some (1, -1, State.B)
          | .A, 1 => some (1, 1, .B) | .A, 2 => some (2, 1, .C)
          | .B, 0 => some (1, 1, .A) | .B, 1 => some (2, -1, .B) | .B, 2 => some (1, -1, .B)
          | .C, 0 => none | .C, 1 => some (0, 1, .A) | .C, 2 => some (2, 1, .A)) : Option (Fin 3 × ℤ × State))) = fstep :=
        funext hf_step
      rw [hbody]
      induction m generalizing c with
      | zero => rfl
      | succ m ih =>
        have hcomm : ∀ k d, Nat.rec (motive := fun _ => Option Config) (some d)
            (fun _ acc => acc.bind fstep) (k + 1) =
            (fstep d).bind (fun d' => Nat.rec (motive := fun _ => Option Config)
              (some d') (fun _ acc => acc.bind fstep) k) := by
          intro k
          induction k with
          | zero => intro d; simp
          | succ k ihk =>
            intro d
            change (Nat.rec (motive := fun _ => Option Config) (some d)
              (fun _ acc => acc.bind fstep) (k + 1)).bind fstep = _
            rw [ihk d]
            cases fstep d with | none => rfl | some d' => rfl
        rw [hcomm, fstepN]
        cases fstep c with | none => rfl | some c' => exact ih c'
    intro k
    have hk := h1 k
    dsimp only [H1] at hk
    simp only [hblk, hfN, bounceLeft, Lrev] at hk ⊢
    exact hk
  have h2_equiv : ∀ n : ℕ, pipeRun n ≠ none := by
    intro n
    have h := h2 n
    dsimp only [H2] at h
    have hpr : ∀ m,
        Nat.rec (motive := fun _ => Option (List (Fin 3))) (some [])
          (fun k acc => acc.bind fun t =>
            List.rec (motive := fun _ => Fin 6 → Option (List (Fin 3)))
              (fun x => match x with
                | (0 : Fin 6) => some [1] | 1 => some [2, 1] | 2 => none
                | 3 => some [2, 2, 1] | 4 => none | 5 => some [1, 2, 2, 1])
              (fun v vs ih x => match
                  ((match x, v with
                  | (0 : Fin 6), (0 : Fin 3) => some (1, none) | 0, 1 => some (2, some 1) | 0, 2 => some (1, some 2)
                  | 1, 0 => some (2, some 0) | 1, 1 => some (2, none) | 1, 2 => some (1, none)
                  | 2, 0 => none | 2, 1 => some (2, some 3) | 2, 2 => some (1, some 0)
                  | 3, 0 => some (2, some 1) | 3, 1 => some (1, some 5) | 3, 2 => some (2, some 4)
                  | 4, 0 => none | 4, 1 => some (1, some 3) | 4, 2 => some (2, some 0)
                  | 5, 0 => some (1, some 3) | 5, 1 => some (1, some 0) | 5, 2 => some (2, some 3)) : Option (Fin 3 × Option (Fin 6))) with
                | none => none
                | some (v', none) => some (v' :: vs)
                | some (v', some y) => (ih y).map (v' :: ·))
              t
              (match k with
              | 0 => (0 : Fin 6)
              | k + 1 => match k % 4 with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 4)) m = pipeRun m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        dsimp only [pipeRun]
        rw [← ih]
        cases Nat.rec (motive := fun _ => Option (List (Fin 3))) _ _ m with
        | none => rfl
        | some t =>
          simp only [Option.bind_some]
          have hsym : ∀ k, (match k with | 0 => (0 : Fin 6) | j + 1 => match j % 4 with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 4) = inSym k := by
            intro k; cases k <;> rfl
          rw [hsym m]
          clear hsym ih
          generalize inSym m = x
          induction t generalizing x with
          | nil => fin_cases x <;> rfl
          | cons v vs ihv => fin_cases x <;> fin_cases v <;> simp [pushList, tStep, ihv]
    rwa [hpr n] at h
  have hpipe : ∀ n : ℕ, ∃ R, pipeRun n = some R := by
    intro n; cases hp : pipeRun n with
    | none => exact absurd hp (h2_equiv n)
    | some R => exact ⟨R, rfl⟩
  let Rseq : ℕ → List (Fin 3) := fun n => (hpipe n).choose
  have hRseq : ∀ n, pipeRun n = some (Rseq n) := fun n => (hpipe n).choose_spec
  have hR5 : Rseq 5 = [1, 1, 1, 2, 2, 2, 2, 2, 1] := by
    have h := hRseq 5
    have hcomp : pipeRun 5 = some [1, 1, 1, 2, 2, 2, 2, 2, 1] := rfl
    rw [hcomp] at h
    exact (Option.some.inj h).symm
  have hpush : ∀ n, pushList (Rseq n) (inSym n) = some (Rseq (n + 1)) := by
    intro n
    have := hRseq (n + 1)
    rw [pipeRun, hRseq n] at this
    simpa using this
  let c : ℕ → Config := fun k =>
    { state := .A, head := 0, tape := mkTape (Lrev k) (Rseq (5 + 4 * k)) }
  have hcycle : ∀ k, ∃ m : ℕ, 1 ≤ m ∧ fstepN m (c k) = some (c (k + 1)) := by
    intro k
    rcases h1_equiv k with ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩
    have hi0 : inSym (5 + 4 * k) = 0 := by
      rw [show 5 + 4 * k = (4 + 4 * k) + 1 by omega, inSym]
      have : (4 + 4 * k) % 4 = 0 := by omega
      simp [this]
    have hi1 : inSym (6 + 4 * k) = 2 := by
      rw [show 6 + 4 * k = (5 + 4 * k) + 1 by omega, inSym]
      have : (5 + 4 * k) % 4 = 1 := by omega
      simp [this]
    have hi2 : inSym (7 + 4 * k) = 3 := by
      rw [show 7 + 4 * k = (6 + 4 * k) + 1 by omega, inSym]
      have : (6 + 4 * k) % 4 = 2 := by omega
      simp [this]
    have hi3 : inSym (8 + 4 * k) = 4 := by
      rw [show 8 + 4 * k = (7 + 4 * k) + 1 by omega, inSym]
      have : (7 + 4 * k) % 4 = 3 := by omega
      simp [this]
    have hs0 : realizes 0 (Rseq (5 + 4 * k)) (Rseq (6 + 4 * k)) := by
      apply pushList_sound; rw [← hi0, show 6 + 4 * k = 5 + 4 * k + 1 by omega]; exact hpush (5 + 4 * k)
    have hs1 : realizes 2 (Rseq (6 + 4 * k)) (Rseq (7 + 4 * k)) := by
      apply pushList_sound; rw [← hi1, show 7 + 4 * k = 6 + 4 * k + 1 by omega]; exact hpush (6 + 4 * k)
    have hs2 : realizes 3 (Rseq (7 + 4 * k)) (Rseq (8 + 4 * k)) := by
      apply pushList_sound; rw [← hi2, show 8 + 4 * k = 7 + 4 * k + 1 by omega]; exact hpush (7 + 4 * k)
    have hs3 : realizes 4 (Rseq (8 + 4 * k)) (Rseq (9 + 4 * k)) := by
      apply pushList_sound; rw [← hi3, show 9 + 4 * k = 8 + 4 * k + 1 by omega]; exact hpush (8 + 4 * k)
    rcases hs2 with ⟨Rm2, h2a, h2b⟩
    rcases hs3 with ⟨Rm3, h3a, h3b⟩
    rcases chain_step hs0 hb0 with ⟨m0, hm0_pos, hm0⟩
    rcases chain_step hs1 hb1 with ⟨m1, _, hm1⟩
    rcases chain_step h2a hb2 with ⟨m2, _, hm2⟩
    rcases chain_step h2b hb3 with ⟨m3, _, hm3⟩
    rcases chain_step h3a hb4 with ⟨m4, _, hm4⟩
    rcases chain_step h3b hb5 with ⟨m5, _, hm5⟩
    have hidx : 9 + 4 * k = 5 + 4 * (k + 1) := by omega
    refine ⟨m0 + (m1 + (m2 + (m3 + (m4 + m5)))), by omega, ?_⟩
    have hall := fstepN_trans hm0 (fstepN_trans hm1 (fstepN_trans hm2
      (fstepN_trans hm3 (fstepN_trans hm4 hm5))))
    simpa [c, hidx] using hall
  have hc_never : ∀ n, fstepN n (c 0) ≠ none := neverHalts_of_chain c hcycle
  have hinit : ∃ m : ℕ, fstepN m (mirrorCfg start) = some (c 0) := by
    simpa [c, hR5] using init_reach
  rcases hinit with ⟨m0, hm0⟩
  intro n
  have hfn : fstepN n (mirrorCfg start) ≠ none := by
    by_cases hle : n ≤ m0
    · exact fstepN_ne_none_of_le hm0 hle
    · have hadd := fstepN_add m0 (n - m0) (mirrorCfg start)
      rw [Nat.add_sub_of_le (by omega), hm0] at hadd
      rw [hadd]
      simpa using hc_never (n - m0)
  intro hnone
  have hm := run_map_mirror n
  rw [hnone] at hm
  exact hfn hm.symm

end OMA.R_bb33_holdout_397_R1
