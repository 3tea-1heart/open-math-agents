import OMAStatements.S_quadratic_word_equation_length_equalities_decidable
import Mathlib

/- 
The register machine and Diophantine representation part adapts Hilbert10
by Cameron Freer, copyright (c) 2026 Cameron Freer. All rights reserved.
https://github.com/cameronfreer/hilbert10/tree/53313aa90c6b75c43eb3b16b64ad32fce33042cf
Apache License 2.0 (included below). Selected unary DPRM dependencies,
combined modules, local simp declarations and compatibility edits.

The strict regular equation construction adapts Qiaoshu Li,
Undecidability of strict-regular word equations with linear length constraints,
v1.0, https://doi.org/10.5281/zenodo.24796525
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Selected LengthUD modules, inlined tactics and modified witness interface.

Here we pass from unary Diophantine sets directly to a marked equation,
then eliminate affine rows with fresh length copies and two binary separators.
-/

-- Hilbert10.Internal.RegisterMachine
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
inductive Instr (k : ℕ) where
  | inc (r : Fin k) (j : ℕ)
  | dec (r : Fin k) (jpos jzero : ℕ)
  deriving DecidableEq, Repr
abbrev Program (k : ℕ) := List (Instr k)
structure Config (k : ℕ) where
  pc : ℕ
  regs : Fin k → ℕ
def Instr.exec (i : Instr k) (regs : Fin k → ℕ) : Config k :=
  match i with
  | .inc r j => ⟨j, Function.update regs r (regs r + 1)⟩
  | .dec r jpos jzero =>
      if regs r = 0 then ⟨jzero, regs⟩ else ⟨jpos, Function.update regs r (regs r - 1)⟩
def step (P : Program k) (c : Config k) : Config k :=
  match P[c.pc]? with
  | none => c
  | some i => i.exec c.regs
def Halted (P : Program k) (c : Config k) : Prop := P.length ≤ c.pc
instance (P : Program k) (c : Config k) : Decidable (Halted P c) := Nat.decLe _ _
theorem halted_iff_getElem?_eq_none {P : Program k} {c : Config k} :
    Halted P c ↔ P[c.pc]? = none :=
  List.getElem?_eq_none_iff.symm
@[simp] theorem step_of_halted {P : Program k} {c : Config k} (h : Halted P c) : step P c = c := by
  simp [step, halted_iff_getElem?_eq_none.mp h]
theorem step_of_getElem? {P : Program k} {c : Config k} {i : Instr k} (h : P[c.pc]? = some i) :
    step P c = i.exec c.regs := by
  simp [step, h]
def run (P : Program k) (c : Config k) (n : ℕ) : Config k := (step P)^[n] c
@[simp] theorem run_zero (P : Program k) (c : Config k) : run P c 0 = c := rfl
theorem run_succ (P : Program k) (c : Config k) (n : ℕ) :
    run P c (n + 1) = step P (run P c n) :=
  Function.iterate_succ_apply' _ _ _
theorem run_succ' (P : Program k) (c : Config k) (n : ℕ) :
    run P c (n + 1) = run P (step P c) n :=
  Function.iterate_succ_apply _ _ _
theorem run_add (P : Program k) (c : Config k) (m n : ℕ) :
    run P c (m + n) = run P (run P c m) n := by
  simp [run, Nat.add_comm m n, Function.iterate_add_apply]
theorem run_of_halted {P : Program k} {c : Config k} {n : ℕ} (h : Halted P (run P c n)) (m : ℕ) :
    run P c (n + m) = run P c n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, run_succ, ih, step_of_halted h]
theorem halted_run_of_le {P : Program k} {c : Config k} {n m : ℕ} (h : Halted P (run P c n))
    (hnm : n ≤ m) : Halted P (run P c m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [run_of_halted h]
  exact h
def Halts (P : Program k) (c : Config k) : Prop := ∃ n, Halted P (run P c n)
theorem Halts.of_halted {P : Program k} {c : Config k} (h : Halted P c) : Halts P c :=
  ⟨0, h⟩
theorem halts_iff_step {P : Program k} {c : Config k} :
    Halts P c ↔ Halted P c ∨ Halts P (step P c) := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn
    | succ n => exact Or.inr ⟨n, by rwa [← run_succ']⟩
  · rintro (h | ⟨n, hn⟩)
    · exact ⟨0, h⟩
    · exact ⟨n + 1, by rwa [run_succ']⟩
def decLoop : Program 1 := [.dec 0 0 1]
theorem step_decLoop_succ (n : ℕ) : step decLoop ⟨0, fun _ => n + 1⟩ = ⟨0, fun _ => n⟩ := by
  rw [step_of_getElem? (i := .dec 0 0 1) rfl]
  simp only [Instr.exec, Nat.succ_ne_zero, ite_false, Config.mk.injEq, true_and]
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp
theorem run_decLoop (n : ℕ) : run decLoop ⟨0, fun _ => n⟩ n = ⟨0, fun _ => 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ', step_decLoop_succ, ih]
theorem halts_decLoop (n : ℕ) : Halts decLoop ⟨0, fun _ => n⟩ := by
  refine ⟨n + 1, ?_⟩
  rw [run_succ, run_decLoop, step_of_getElem? (i := .dec 0 0 1) rfl]
  simp [Instr.exec, Halted, decLoop]
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.RegisterMachineComp
section
namespace Hilbert10
namespace RegisterMachine
variable {k k' k'' : ℕ}
def Instr.renameRegs (σ : Fin k → Fin k') : Instr k → Instr k'
  | .inc r j => .inc (σ r) j
  | .dec r jpos jzero => .dec (σ r) jpos jzero
def renameRegs (σ : Fin k → Fin k') (P : Program k) : Program k' :=
  P.map (Instr.renameRegs σ)
@[simp] theorem Instr.renameRegs_id (i : Instr k) : i.renameRegs id = i := by
  cases i <;> rfl
@[simp] theorem Instr.renameRegs_comp (σ : Fin k → Fin k') (τ : Fin k' → Fin k'') (i : Instr k) :
    (i.renameRegs σ).renameRegs τ = i.renameRegs (τ ∘ σ) := by
  cases i <;> rfl
@[simp] theorem renameRegs_id (P : Program k) : renameRegs id P = P := by
  have : Instr.renameRegs (k := k) id = id := funext fun i => i.renameRegs_id
  simp [renameRegs, this]
@[simp] theorem renameRegs_comp (σ : Fin k → Fin k') (τ : Fin k' → Fin k'') (P : Program k) :
    renameRegs τ (renameRegs σ P) = renameRegs (τ ∘ σ) P := by
  simp [renameRegs, List.map_map, Function.comp_def]
@[simp] theorem length_renameRegs (σ : Fin k → Fin k') (P : Program k) :
    (renameRegs σ P).length = P.length :=
  List.length_map _
theorem getElem?_renameRegs (σ : Fin k → Fin k') (P : Program k) (n : ℕ) :
    (renameRegs σ P)[n]? = P[n]?.map (Instr.renameRegs σ) :=
  List.getElem?_map
structure Renamed (σ : Fin k → Fin k') (c : Config k) (c' : Config k') : Prop where
  pc : c'.pc = c.pc
  regs : ∀ i, c'.regs (σ i) = c.regs i
theorem Renamed.exec {σ : Fin k → Fin k'} (hσ : Function.Injective σ) {c : Config k}
    {c' : Config k'} (h : Renamed σ c c') (i : Instr k) :
    Renamed σ (i.exec c.regs) ((i.renameRegs σ).exec c'.regs) := by
  have key : ∀ (r m : Fin k) (v : ℕ),
      Function.update c'.regs (σ r) v (σ m) = Function.update c.regs r v m := by
    intro r m v
    by_cases hm : m = r
    · subst hm; simp
    · rw [Function.update_of_ne (fun hc => hm (hσ hc)), Function.update_of_ne hm, h.regs]
  cases i with
  | inc r j =>
    refine ⟨rfl, fun m => ?_⟩
    change Function.update c'.regs (σ r) (c'.regs (σ r) + 1) (σ m)
      = Function.update c.regs r (c.regs r + 1) m
    rw [h.regs r]
    exact key r m _
  | dec r jpos jzero =>
    have hr : c'.regs (σ r) = c.regs r := h.regs r
    simp only [Instr.renameRegs, Instr.exec, hr]
    split
    · exact ⟨rfl, h.regs⟩
    · exact ⟨rfl, fun m => key r m _⟩
theorem Renamed.halted_iff {σ : Fin k → Fin k'} {P : Program k} {c : Config k} {c' : Config k'}
    (h : Renamed σ c c') : Halted (renameRegs σ P) c' ↔ Halted P c := by
  simp [Halted, h.pc]
theorem Renamed.step {σ : Fin k → Fin k'} (hσ : Function.Injective σ) {P : Program k}
    {c : Config k} {c' : Config k'} (h : Renamed σ c c') :
    Renamed σ (RegisterMachine.step P c) (RegisterMachine.step (renameRegs σ P) c') := by
  cases hp : P[c.pc]? with
  | none =>
    have hc : Halted P c := halted_iff_getElem?_eq_none.mpr hp
    rw [step_of_halted hc, step_of_halted (h.halted_iff.mpr hc)]
    exact h
  | some i =>
    have hp' : (renameRegs σ P)[c'.pc]? = some (i.renameRegs σ) := by
      rw [getElem?_renameRegs, h.pc, hp]; rfl
    rw [step_of_getElem? hp, step_of_getElem? hp']
    exact h.exec hσ i
theorem Renamed.run {σ : Fin k → Fin k'} (hσ : Function.Injective σ) {P : Program k}
    {c : Config k} {c' : Config k'} (h : Renamed σ c c') (n : ℕ) :
    Renamed σ (RegisterMachine.run P c n) (RegisterMachine.run (renameRegs σ P) c' n) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [run_succ, run_succ]; exact ih.step hσ
theorem Instr.regs_exec_renameRegs_of_ne {σ : Fin k → Fin k'} {r : Fin k'} (hr : ∀ i, r ≠ σ i)
    (i : Instr k) (regs : Fin k' → ℕ) : ((i.renameRegs σ).exec regs).regs r = regs r := by
  cases i with
  | inc s j => exact Function.update_of_ne (hr s) _ _
  | dec s jpos jzero =>
    by_cases h : regs (σ s) = 0 <;>
      simp [Instr.renameRegs, Instr.exec, h, Function.update_of_ne (hr s)]
theorem regs_run_renameRegs_of_ne {σ : Fin k → Fin k'} {P : Program k} {c' : Config k'}
    {r : Fin k'} (hr : ∀ i, r ≠ σ i) (n : ℕ) :
    (RegisterMachine.run (renameRegs σ P) c' n).regs r = c'.regs r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ]
    cases hp : (renameRegs σ P)[(RegisterMachine.run (renameRegs σ P) c' n).pc]? with
    | none => rw [step_of_halted (halted_iff_getElem?_eq_none.mpr hp)]; exact ih
    | some i =>
      rw [step_of_getElem? hp, getElem?_renameRegs] at *
      obtain ⟨i0, _, rfl⟩ := Option.map_eq_some_iff.mp hp
      rw [Instr.regs_exec_renameRegs_of_ne hr]
      exact ih
theorem halts_renameRegs_iff {σ : Fin k → Fin k'} (hσ : Function.Injective σ) {P : Program k}
    {c : Config k} {c' : Config k'} (h : Renamed σ c c') :
    Halts (renameRegs σ P) c' ↔ Halts P c :=
  exists_congr fun n => (h.run hσ n).halted_iff
def Instr.shiftJumps (d : ℕ) : Instr k → Instr k
  | .inc r j => .inc r (j + d)
  | .dec r jpos jzero => .dec r (jpos + d) (jzero + d)
def shiftJumps (d : ℕ) (P : Program k) : Program k := P.map (Instr.shiftJumps d)
@[simp] theorem length_shiftJumps (d : ℕ) (P : Program k) : (shiftJumps d P).length = P.length :=
  List.length_map _
theorem getElem?_shiftJumps (d : ℕ) (P : Program k) (n : ℕ) :
    (shiftJumps d P)[n]? = P[n]?.map (Instr.shiftJumps d) :=
  List.getElem?_map
theorem Instr.exec_shiftJumps (d : ℕ) (i : Instr k) (regs : Fin k → ℕ) :
    (i.shiftJumps d).exec regs = ⟨(i.exec regs).pc + d, (i.exec regs).regs⟩ := by
  cases i with
  | inc r j => rfl
  | dec r jpos jzero => by_cases h : regs r = 0 <;> simp [Instr.shiftJumps, Instr.exec, h]
theorem step_append_of_lt {P R : Program k} {c : Config k} (h : c.pc < P.length) :
    step (P ++ R) c = step P c := by
  rw [step, step, List.getElem?_append_left h]
theorem run_append_of_lt {P R : Program k} {c : Config k} {n : ℕ}
    (h : ∀ m < n, (run P c m).pc < P.length) : run (P ++ R) c n = run P c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep := ih fun m hm => h m (Nat.lt_succ_of_lt hm)
    rw [run_succ, run_succ, hstep, step_append_of_lt (h n (Nat.lt_succ_self n))]
theorem step_append_shiftJumps (P Q : Program k) (p : ℕ) (regs : Fin k → ℕ) :
    step (P ++ shiftJumps P.length Q) ⟨p + P.length, regs⟩ =
      ⟨(step Q ⟨p, regs⟩).pc + P.length, (step Q ⟨p, regs⟩).regs⟩ := by
  rw [step, step, List.getElem?_append_right (Nat.le_add_left _ _)]
  simp only [Nat.add_sub_cancel, getElem?_shiftJumps]
  cases hp : Q[p]? with
  | none => simp
  | some i => simp [Instr.exec_shiftJumps]
theorem run_append_shiftJumps (P Q : Program k) (p : ℕ) (regs : Fin k → ℕ) (n : ℕ) :
    run (P ++ shiftJumps P.length Q) ⟨p + P.length, regs⟩ n =
      ⟨(run Q ⟨p, regs⟩ n).pc + P.length, (run Q ⟨p, regs⟩ n).regs⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, run_succ, ih, step_append_shiftJumps]
theorem halted_append_shiftJumps_iff (P Q : Program k) (p : ℕ) (regs : Fin k → ℕ) :
    Halted (P ++ shiftJumps P.length Q) ⟨p + P.length, regs⟩ ↔ Halted Q ⟨p, regs⟩ := by
  simp only [Halted, List.length_append, length_shiftJumps]
  omega
theorem halts_append_shiftJumps_iff (P Q : Program k) (p : ℕ) (regs : Fin k → ℕ) :
    Halts (P ++ shiftJumps P.length Q) ⟨p + P.length, regs⟩ ↔ Halts Q ⟨p, regs⟩ :=
  exists_congr fun n => by
    rw [run_append_shiftJumps]
    exact halted_append_shiftJumps_iff P Q _ _
theorem halts_append_of_exits {P Q : Program k} {c : Config k} {n : ℕ}
    (hin : ∀ m < n, (run P c m).pc < P.length) (hexit : (run P c n).pc = P.length) :
    Halts (P ++ shiftJumps P.length Q) c ↔ Halts Q ⟨0, (run P c n).regs⟩ := by
  have hn : run (P ++ shiftJumps P.length Q) c n = ⟨0 + P.length, (run P c n).regs⟩ := by
    rw [run_append_of_lt hin, Nat.zero_add, ← hexit]
  constructor
  · rintro ⟨m, hm⟩
    refine (halts_append_shiftJumps_iff P Q 0 _).mp ⟨m, ?_⟩
    rw [← hn, ← run_add]
    exact halted_run_of_le hm (Nat.le_add_left m n)
  · intro hq
    obtain ⟨m, hm⟩ := (halts_append_shiftJumps_iff P Q 0 _).mpr hq
    exact ⟨n + m, by rw [run_add, hn]; exact hm⟩
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.RegisterMachineRealises
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
def Realises (P : Program k) (F : (Fin k → ℕ) → Fin k → ℕ) : Prop :=
  ∀ regs : Fin k → ℕ, ∃ n,
    (∀ m < n, (run P ⟨0, regs⟩ m).pc < P.length) ∧
      run P ⟨0, regs⟩ n = ⟨P.length, F regs⟩
theorem Realises.halts {P : Program k} {F} (h : Realises P F) (regs : Fin k → ℕ) :
    Halts P ⟨0, regs⟩ := by
  obtain ⟨n, _, hn⟩ := h regs
  exact ⟨n, by rw [hn]; exact Nat.le_refl _⟩
theorem Realises.congr {P : Program k} {F G : (Fin k → ℕ) → Fin k → ℕ} (h : Realises P F)
    (hFG : ∀ regs, F regs = G regs) : Realises P G := by
  intro regs
  obtain ⟨n, hin, hex⟩ := h regs
  exact ⟨n, hin, by rw [hex, hFG]⟩
theorem realises_nil : Realises ([] : Program k) id := fun _ => ⟨0, by omega, rfl⟩
theorem length_append_shiftJumps (P Q : Program k) :
    (P ++ shiftJumps P.length Q).length = P.length + Q.length := by simp
theorem run_join {P Q : Program k} {regs mid : Fin k → ℕ} {nP : ℕ}
    (hPin : ∀ m < nP, (run P ⟨0, regs⟩ m).pc < P.length)
    (hPex : run P ⟨0, regs⟩ nP = ⟨P.length, mid⟩) (j : ℕ) :
    run (P ++ shiftJumps P.length Q) ⟨0, regs⟩ (nP + j) =
      ⟨(run Q ⟨0, mid⟩ j).pc + P.length, (run Q ⟨0, mid⟩ j).regs⟩ := by
  have hmid : run (P ++ shiftJumps P.length Q) ⟨0, regs⟩ nP = ⟨0 + P.length, mid⟩ := by
    rw [run_append_of_lt hPin, hPex, Nat.zero_add]
  rw [run_add, hmid, run_append_shiftJumps]
theorem join_exit {P Q : Program k} {regs mid out : Fin k → ℕ} {nP nQ : ℕ}
    (hPin : ∀ m < nP, (run P ⟨0, regs⟩ m).pc < P.length)
    (hPex : run P ⟨0, regs⟩ nP = ⟨P.length, mid⟩)
    (hQin : ∀ m < nQ, (run Q ⟨0, mid⟩ m).pc < Q.length)
    (hQex : run Q ⟨0, mid⟩ nQ = ⟨Q.length, out⟩) :
    (∀ m < nP + nQ, (run (P ++ shiftJumps P.length Q) ⟨0, regs⟩ m).pc <
        (P ++ shiftJumps P.length Q).length) ∧
      run (P ++ shiftJumps P.length Q) ⟨0, regs⟩ (nP + nQ) =
        ⟨(P ++ shiftJumps P.length Q).length, out⟩ := by
  have hlen := length_append_shiftJumps P Q
  refine ⟨fun m hm => ?_, ?_⟩
  · by_cases hmP : m < nP
    · rw [run_append_of_lt fun j hj => hPin j (Nat.lt_trans hj hmP)]
      exact Nat.lt_of_lt_of_le (hPin m hmP) (hlen ▸ Nat.le_add_right _ _)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hmP)
      have hj := hQin j (by omega)
      rw [run_join hPin hPex j, hlen]
      exact show (run Q ⟨0, mid⟩ j).pc + P.length < P.length + Q.length by omega
  · rw [run_join hPin hPex nQ, hQex, hlen]
    simp [Nat.add_comm]
theorem run_segment_trans {P : Program k} {c d e : Config k} {n₁ n₂ : ℕ}
    (h1in : ∀ m < n₁, (run P c m).pc < P.length) (h1ex : run P c n₁ = d)
    (h2in : ∀ m < n₂, (run P d m).pc < P.length) (h2ex : run P d n₂ = e) :
    (∀ m < n₁ + n₂, (run P c m).pc < P.length) ∧ run P c (n₁ + n₂) = e := by
  refine ⟨fun m hm => ?_, ?_⟩
  · by_cases hms : m < n₁
    · exact h1in m hms
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hms)
      rw [run_add, h1ex]
      exact h2in j (by omega)
  · rw [run_add, h1ex, h2ex]
theorem run_middle {A B C : Program k} {regs : Fin k → ℕ} {n : ℕ}
    (hin : ∀ m < n, (run B ⟨0, regs⟩ m).pc < B.length) (m : ℕ) (hm : m ≤ n) :
    run (A ++ shiftJumps A.length B ++ C) ⟨0 + A.length, regs⟩ m =
      ⟨(run B ⟨0, regs⟩ m).pc + A.length, (run B ⟨0, regs⟩ m).regs⟩ := by
  have hpre : ∀ j < m, (run (A ++ shiftJumps A.length B) ⟨0 + A.length, regs⟩ j).pc <
      (A ++ shiftJumps A.length B).length := by
    intro j hj
    rw [run_append_shiftJumps, length_append_shiftJumps]
    have hj' := hin j (by omega)
    exact show (run B ⟨0, regs⟩ j).pc + A.length < A.length + B.length by omega
  rw [run_append_of_lt hpre, run_append_shiftJumps]
theorem Realises.append {P Q : Program k} {F G : (Fin k → ℕ) → Fin k → ℕ}
    (hP : Realises P F) (hQ : Realises Q G) :
    Realises (P ++ shiftJumps P.length Q) fun regs => G (F regs) := by
  intro regs
  obtain ⟨nP, hPin, hPex⟩ := hP regs
  obtain ⟨nQ, hQin, hQex⟩ := hQ (F regs)
  exact ⟨nP + nQ, join_exit hPin hPex hQin hQex⟩
theorem exit_unique {P : Program k} {c : Config k} {o₁ o₂ : Fin k → ℕ} {n₁ n₂ : ℕ}
    (h1in : ∀ m < n₁, (run P c m).pc < P.length) (h1ex : run P c n₁ = ⟨P.length, o₁⟩)
    (h2in : ∀ m < n₂, (run P c m).pc < P.length) (h2ex : run P c n₂ = ⟨P.length, o₂⟩) :
    n₁ = n₂ ∧ o₁ = o₂ := by
  have hn : n₁ = n₂ := by
    rcases Nat.lt_trichotomy n₁ n₂ with h | h | h
    · exact absurd (h2in n₁ h) (by rw [h1ex]; exact Nat.not_lt.mpr (Nat.le_refl _))
    · exact h
    · exact absurd (h1in n₂ h) (by rw [h2ex]; exact Nat.not_lt.mpr (Nat.le_refl _))
  subst hn
  exact ⟨rfl, congrArg Config.regs (h1ex.symm.trans h2ex)⟩
def PartRealises (P : Program k) (F : (Fin k → ℕ) →. (Fin k → ℕ)) : Prop :=
  ∀ regs : Fin k → ℕ,
    (∀ out ∈ F regs, ∃ n, (∀ m < n, (run P ⟨0, regs⟩ m).pc < P.length) ∧
        run P ⟨0, regs⟩ n = ⟨P.length, out⟩) ∧
      (Halts P ⟨0, regs⟩ → (F regs).Dom)
theorem PartRealises.exit {P : Program k} {F} (h : PartRealises P F) {regs out}
    (hout : out ∈ F regs) :
    ∃ n, (∀ m < n, (run P ⟨0, regs⟩ m).pc < P.length) ∧
      run P ⟨0, regs⟩ n = ⟨P.length, out⟩ :=
  (h regs).1 out hout
theorem PartRealises.dom {P : Program k} {F} (h : PartRealises P F) {regs}
    (hh : Halts P ⟨0, regs⟩) : (F regs).Dom :=
  (h regs).2 hh
theorem PartRealises.halts_iff {P : Program k} {F} (h : PartRealises P F) (regs : Fin k → ℕ) :
    Halts P ⟨0, regs⟩ ↔ (F regs).Dom := by
  refine ⟨h.dom, fun hd => ?_⟩
  obtain ⟨n, _, hn⟩ := h.exit (Part.get_mem hd)
  exact ⟨n, by rw [hn]; exact Nat.le_refl _⟩
example (r : Fin k) (regs : Fin k → ℕ) :
    ¬ PartRealises [Instr.inc r 5] fun _ => (Part.none : Part (Fin k → ℕ)) := by
  intro h
  refine (h regs).2 ⟨1, ?_⟩
  rw [run_succ, run_zero, step_of_getElem? (i := .inc r 5) rfl]
  simp [Halted, Instr.exec]
theorem PartRealises.congr {P : Program k} {F G : (Fin k → ℕ) →. (Fin k → ℕ)}
    (h : PartRealises P F) (hFG : ∀ regs, F regs = G regs) : PartRealises P G := by
  intro regs
  rw [← hFG]
  exact h regs
theorem Realises.toPartRealises {P : Program k} {F} (h : Realises P F) :
    PartRealises P fun regs => Part.some (F regs) := by
  refine fun regs => ⟨fun out hout => ?_, fun _ => trivial⟩
  have hEq : out = F regs := by simpa using hout
  subst hEq
  exact h regs
theorem halts_prefix_of_halts_append {P R : Program k} {c : Config k} (h : Halts (P ++ R) c) :
    Halts P c := by
  by_contra hn
  simp only [Halts, not_exists] at hn
  have hlt : ∀ m, (run P c m).pc < P.length := fun m => Nat.lt_of_not_le (hn m)
  obtain ⟨N, hN⟩ := h
  rw [run_append_of_lt fun j _ => hlt j] at hN
  exact absurd hN (Nat.not_le.mpr (Nat.lt_of_lt_of_le (hlt N) (by simp)))
theorem PartRealises.append {P Q : Program k} {F G : (Fin k → ℕ) →. (Fin k → ℕ)}
    (hP : PartRealises P F) (hQ : PartRealises Q G) :
    PartRealises (P ++ shiftJumps P.length Q) fun regs => F regs >>= G := by
  refine fun regs => ⟨fun out hout => ?_, fun hh => ?_⟩
  · obtain ⟨mid, hmid, hout'⟩ := Part.mem_bind_iff.mp hout
    obtain ⟨nP, hPin, hPex⟩ := hP.exit hmid
    obtain ⟨nQ, hQin, hQex⟩ := hQ.exit hout'
    exact ⟨nP + nQ, join_exit hPin hPex hQin hQex⟩
  ·
    have hFd : (F regs).Dom := hP.dom (halts_prefix_of_halts_append hh)
    have hmid : (F regs).get hFd ∈ F regs := Part.get_mem hFd
    obtain ⟨nP, hPin, hPex⟩ := hP.exit hmid
    obtain ⟨N, hN⟩ := hh
    have hNge : nP ≤ N := by
      by_contra hlt
      rw [run_append_of_lt fun j hj => hPin j (Nat.lt_trans hj (Nat.not_le.mp hlt))] at hN
      exact absurd hN (Nat.not_le.mpr (Nat.lt_of_lt_of_le (hPin N (Nat.not_le.mp hlt)) (by simp)))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hNge
    rw [run_join hPin hPex j] at hN
    have hQh : Halts Q ⟨0, (F regs).get hFd⟩ := by
      refine ⟨j, ?_⟩
      have hle : (P ++ shiftJumps P.length Q).length
          ≤ (run Q ⟨0, (F regs).get hFd⟩ j).pc + P.length := hN
      rw [length_append_shiftJumps] at hle
      exact show Q.length ≤ (run Q ⟨0, (F regs).get hFd⟩ j).pc by omega
    have hGd := hQ.dom hQh
    exact Part.dom_iff_mem.mpr ⟨_, Part.mem_bind hmid (Part.get_mem hGd)⟩
theorem Realises.renameRegs {k' : ℕ} {σ : Fin k → Fin k'} (hσ : Function.Injective σ)
    {P : Program k} {F : (Fin k → ℕ) → Fin k → ℕ} {G : (Fin k' → ℕ) → Fin k' → ℕ}
    (h : Realises P F) (hon : ∀ regs i, G regs (σ i) = F (regs ∘ σ) i)
    (hoff : ∀ regs r, (∀ i, r ≠ σ i) → G regs r = regs r) :
    Realises (RegisterMachine.renameRegs σ P) G := by
  classical
  intro regs
  have hren : Renamed σ ⟨0, regs ∘ σ⟩ ⟨0, regs⟩ := ⟨rfl, fun _ => rfl⟩
  obtain ⟨n, hin, hex⟩ := h (regs ∘ σ)
  have hr := hren.run (P := P) hσ n
  have hexr : (run P ⟨0, regs ∘ σ⟩ n).regs = F (regs ∘ σ) := by rw [hex]
  refine ⟨n, fun m hm => ?_, ?_⟩
  · rw [(hren.run (P := P) hσ m).pc, length_renameRegs]
    exact hin m hm
  · have hpc : (run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ n).pc =
        (RegisterMachine.renameRegs σ P).length := by
      rw [hr.pc, hex, length_renameRegs]
    have hregs : (run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ n).regs = G regs := by
      funext r
      by_cases hrng : ∃ i, r = σ i
      · obtain ⟨i, rfl⟩ := hrng
        rw [hr.regs i, hexr, hon]
      · push Not at hrng
        rw [regs_run_renameRegs_of_ne hrng n, hoff regs r hrng]
    rw [← hpc, ← hregs]
noncomputable def blockState {k' : ℕ} (σ : Fin k → Fin k')
    (F : (Fin k → ℕ) → Fin k → ℕ) (regs : Fin k' → ℕ) : Fin k' → ℕ :=
  Function.extend σ (F (regs ∘ σ)) regs
theorem blockState_apply {k' : ℕ} {σ : Fin k → Fin k'} (hσ : Function.Injective σ)
    (F : (Fin k → ℕ) → Fin k → ℕ) (regs : Fin k' → ℕ) (i : Fin k) :
    blockState σ F regs (σ i) = F (regs ∘ σ) i :=
  hσ.extend_apply _ _ _
theorem blockState_of_not_mem {k' : ℕ} {σ : Fin k → Fin k'} (F : (Fin k → ℕ) → Fin k → ℕ)
    (regs : Fin k' → ℕ) {r : Fin k'} (hr : ∀ i, r ≠ σ i) : blockState σ F regs r = regs r :=
  Function.extend_apply' _ _ _ (by rintro ⟨i, rfl⟩; exact hr i rfl)
theorem Realises.renameRegs_blockState {k' : ℕ} {σ : Fin k → Fin k'} (hσ : Function.Injective σ)
    {P : Program k} {F : (Fin k → ℕ) → Fin k → ℕ} (h : Realises P F) :
    Realises (RegisterMachine.renameRegs σ P) (blockState σ F) :=
  h.renameRegs hσ (fun regs i => blockState_apply hσ F regs i)
    (fun regs _ hr => blockState_of_not_mem F regs hr)
theorem run_renameRegs_of_exit {k' : ℕ} {σ : Fin k → Fin k'} (hσ : Function.Injective σ)
    {P : Program k} {inRegs outRegs : Fin k → ℕ} {n : ℕ}
    (hin : ∀ m < n, (run P ⟨0, inRegs⟩ m).pc < P.length)
    (hex : run P ⟨0, inRegs⟩ n = ⟨P.length, outRegs⟩)
    {regs : Fin k' → ℕ} (hreg : ∀ i, regs (σ i) = inRegs i) :
    (∀ m < n, (run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ m).pc <
        (RegisterMachine.renameRegs σ P).length) ∧
      run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ n =
        ⟨(RegisterMachine.renameRegs σ P).length, Function.extend σ outRegs regs⟩ := by
  classical
  have hcomp : regs ∘ σ = inRegs := funext hreg
  have hren : Renamed σ ⟨0, inRegs⟩ ⟨0, regs⟩ := ⟨rfl, fun i => congrFun hcomp i⟩
  have hexr : (run P ⟨0, inRegs⟩ n).regs = outRegs := by rw [hex]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [(hren.run (P := P) hσ m).pc, length_renameRegs]
    exact hin m hm
  · have hpc : (run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ n).pc =
        (RegisterMachine.renameRegs σ P).length := by
      rw [(hren.run (P := P) hσ n).pc, hex, length_renameRegs]
    have hregs : (run (RegisterMachine.renameRegs σ P) ⟨0, regs⟩ n).regs =
        Function.extend σ outRegs regs := by
      funext r
      by_cases hrng : ∃ i, r = σ i
      · obtain ⟨i, rfl⟩ := hrng
        rw [(hren.run (P := P) hσ n).regs i, hexr, hσ.extend_apply]
      · push Not at hrng
        rw [regs_run_renameRegs_of_ne hrng n,
          Function.extend_apply' _ _ _ (by rintro ⟨i, rfl⟩; exact hrng i rfl)]
    rw [← hpc, ← hregs]
def incr (r : Fin k) : Program k := [.inc r 1]
theorem realises_incr (r : Fin k) :
    Realises (incr r) fun regs => Function.update regs r (regs r + 1) := by
  intro regs
  refine ⟨1, fun m hm => ?_, ?_⟩
  · rw [Nat.lt_one_iff.mp hm]
    exact Nat.zero_lt_one
  · rw [run_succ, run_zero, step_of_getElem? (i := .inc r 1) rfl]
    rfl
def clear (r : Fin k) : Program k := [.dec r 0 1]
private theorem run_clear (r : Fin k) (regs : Fin k → ℕ) :
    ∀ j ≤ regs r, run (clear r) ⟨0, regs⟩ j = ⟨0, Function.update regs r (regs r - j)⟩ := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hlt : j < regs r := by omega
    rw [run_succ, ih (by omega), step_of_getElem? (i := .dec r 0 1) rfl]
    have hval : Function.update regs r (regs r - j) r = regs r - j := by simp
    simp only [Instr.exec, hval]
    rw [if_neg (by omega), Function.update_idem,
      show regs r - j - 1 = regs r - (j + 1) by omega]
theorem realises_clear (r : Fin k) :
    Realises (clear r) fun regs => Function.update regs r 0 := by
  intro regs
  refine ⟨regs r + 1, fun m hm => ?_, ?_⟩
  · rw [run_clear r regs m (by omega)]
    exact Nat.zero_lt_one
  · rw [run_succ, run_clear r regs _ (Nat.le_refl _), step_of_getElem? (i := .dec r 0 1) rfl]
    simp [Instr.exec, clear]
def loopMachine (r : Fin k) : Program k := [.inc r 0]
private theorem pc_run_loopMachine (r : Fin k) (regs : Fin k → ℕ) :
    ∀ n, (run (loopMachine r) ⟨0, regs⟩ n).pc = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, step_of_getElem? (i := .inc r 0) (by rw [ih]; rfl)]
    rfl
theorem not_halts_loopMachine (r : Fin k) (regs : Fin k → ℕ) :
    ¬ Halts (loopMachine r) ⟨0, regs⟩ := by
  rintro ⟨n, hn⟩
  rw [Halted, pc_run_loopMachine] at hn
  simp [loopMachine] at hn
def ComputesUnary (P : Program (k + 1)) (f : ℕ → ℕ) : Prop :=
  Realises P fun regs => Function.update regs 0 (f (regs 0))
def zeroMachine (k : ℕ) : Program (k + 1) := clear 0
theorem computesUnary_zeroMachine : ComputesUnary (zeroMachine k) fun _ => 0 :=
  realises_clear 0
def succMachine (k : ℕ) : Program (k + 1) := incr 0
theorem computesUnary_succMachine : ComputesUnary (succMachine k) fun n => n + 1 :=
  realises_incr 0
def PartComputesUnary (P : Program (k + 1)) (f : ℕ →. ℕ) : Prop :=
  PartRealises P fun regs => (f (regs 0)).map fun y => Function.update regs 0 y
theorem ComputesUnary.toPart {P : Program (k + 1)} {f : ℕ → ℕ} (h : ComputesUnary P f) :
    PartComputesUnary P fun n => Part.some (f n) :=
  h.toPartRealises.congr fun regs => by simp
theorem PartComputesUnary.congr {P : Program (k + 1)} {f g : ℕ →. ℕ} (h : PartComputesUnary P f)
    (hfg : ∀ x, f x = g x) : PartComputesUnary P g :=
  PartRealises.congr h fun regs => by rw [hfg]
theorem PartComputesUnary.renameRegs {k' : ℕ} {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : PartComputesUnary P f) {σ : Fin (k + 1) → Fin (k' + 1)} (hσ : Function.Injective σ)
    (hσ0 : σ 0 = 0) : PartComputesUnary (RegisterMachine.renameRegs σ P) f := by
  classical
  intro regs'
  have hren : Renamed σ ⟨0, regs' ∘ σ⟩ ⟨0, regs'⟩ := ⟨rfl, fun _ => rfl⟩
  have h0 : (regs' ∘ σ) 0 = regs' 0 := by simp [hσ0]
  refine ⟨fun out' hout' => ?_, fun hh => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := (Part.mem_map_iff _).mp hout'
    obtain ⟨n, hin, hex⟩ := h.exit (Part.mem_map _ (show z ∈ f ((regs' ∘ σ) 0) from h0 ▸ hz))
    have hr := hren.run (P := P) hσ n
    refine ⟨n, fun m hm => ?_, ?_⟩
    · rw [(hren.run (P := P) hσ m).pc, length_renameRegs]
      exact hin m hm
    · have hpc : (run (RegisterMachine.renameRegs σ P) ⟨0, regs'⟩ n).pc =
          (RegisterMachine.renameRegs σ P).length := by rw [hr.pc, hex, length_renameRegs]
      have hregs : (run (RegisterMachine.renameRegs σ P) ⟨0, regs'⟩ n).regs =
          Function.update regs' 0 z := by
        have hexr : (run P ⟨0, regs' ∘ σ⟩ n).regs = Function.update (regs' ∘ σ) 0 z := by
          rw [hex]
        funext r
        by_cases hrng : ∃ i, r = σ i
        · obtain ⟨i, rfl⟩ := hrng
          rw [hr.regs i, hexr]
          by_cases hi : i = 0
          · subst hi; simp [hσ0]
          · rw [Function.update_of_ne hi,
              Function.update_of_ne (fun hc => hi (hσ (hc.trans hσ0.symm)))]
            rfl
        · push Not at hrng
          rw [regs_run_renameRegs_of_ne hrng n,
            Function.update_of_ne (by rintro rfl; exact hrng 0 hσ0.symm)]
      rw [← hpc, ← hregs]
  · have hd : (f ((regs' ∘ σ) 0)).Dom := h.dom ((halts_renameRegs_iff hσ hren).mp hh)
    rw [h0] at hd
    exact hd
theorem partComputesUnary_loopMachine (r : Fin (k + 1)) :
    PartComputesUnary (loopMachine r) fun _ => Part.none := fun regs =>
  ⟨fun _ hout => absurd hout (by simp), fun hh => absurd hh (not_halts_loopMachine r regs)⟩
example (r : Fin k) :
    Realises (clear r ++ shiftJumps (clear r).length (incr r))
      fun regs => Function.update regs r 1 := by
  refine ((realises_clear r).append (realises_incr r)).congr fun regs => ?_
  simp
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.RegisterMachineMacros
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
theorem run_one (P : Program k) (c : Config k) : run P c 1 = step P c := rfl
theorem step_dec_pos {P : Program k} {r : Fin k} {a b p : ℕ} {regs : Fin k → ℕ}
    (hp : P[p]? = some (.dec r a b)) (h : regs r ≠ 0) :
    step P ⟨p, regs⟩ = ⟨a, Function.update regs r (regs r - 1)⟩ := by
  rw [step_of_getElem? hp]
  simp [Instr.exec, h]
theorem step_dec_zero {P : Program k} {r : Fin k} {a b p : ℕ} {regs : Fin k → ℕ}
    (hp : P[p]? = some (.dec r a b)) (h : regs r = 0) : step P ⟨p, regs⟩ = ⟨b, regs⟩ := by
  rw [step_of_getElem? hp]
  simp [Instr.exec, h]
theorem step_inc {P : Program k} {r : Fin k} {a p : ℕ} {regs : Fin k → ℕ}
    (hp : P[p]? = some (.inc r a)) :
    step P ⟨p, regs⟩ = ⟨a, Function.update regs r (regs r + 1)⟩ := by
  rw [step_of_getElem? hp]
  rfl
def seq (P Q : Program k) : Program k := P ++ shiftJumps P.length Q
@[simp] theorem length_seq (P Q : Program k) : (seq P Q).length = P.length + Q.length :=
  length_append_shiftJumps P Q
theorem Realises.seq {P Q : Program k} {F G : (Fin k → ℕ) → Fin k → ℕ} (hP : Realises P F)
    (hQ : Realises Q G) : Realises (RegisterMachine.seq P Q) fun regs => G (F regs) :=
  hP.append hQ
def move (r s : Fin k) : Program k := [.dec r 1 2, .inc s 0]
private def moveState (r s : Fin k) (regs : Fin k → ℕ) (j : ℕ) : Fin k → ℕ :=
  fun i => if i = r then regs r - j else if i = s then regs s + j else regs i
private theorem run_move_body {r s : Fin k} (hrs : r ≠ s) (R : Fin k → ℕ) (hR : R r ≠ 0) :
    run (move r s) ⟨0, R⟩ 2 =
      ⟨0, fun i => if i = r then R r - 1 else if i = s then R s + 1 else R i⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
    step_dec_pos (P := move r s) (b := 2) rfl hR,
    step_inc (P := move r s) (p := 1) (a := 0) rfl]
  refine congrArg _ (funext fun i => ?_)
  simp only [Function.update_apply]
  split_ifs <;> simp_all
private theorem run_move {r s : Fin k} (hrs : r ≠ s) (regs : Fin k → ℕ) : ∀ j ≤ regs r,
    run (move r s) ⟨0, regs⟩ (2 * j) = ⟨0, moveState r s regs j⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    refine congrArg _ (funext fun i => ?_)
    simp only [moveState]
    split_ifs <;> simp_all
  | succ j ih =>
    intro hj
    have hval : moveState r s regs j r = regs r - j := by simp [moveState]
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, run_add, ih (by omega),
      run_move_body hrs _ (by rw [hval]; omega)]
    refine congrArg _ (funext fun i => ?_)
    simp only [moveState]
    split_ifs <;> simp_all <;> omega
private theorem pc_run_move {r s : Fin k} (hrs : r ≠ s) (regs : Fin k → ℕ) :
    ∀ m < 2 * regs r + 1, (run (move r s) ⟨0, regs⟩ m).pc < (move r s).length := by
  intro m hm
  obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 2 ∧ m = 2 * j + c :=
    ⟨m / 2, m % 2, Nat.mod_lt _ (by omega), by omega⟩
  have hval : moveState r s regs j r = regs r - j := by simp [moveState]
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · rw [Nat.add_zero, run_move hrs regs j (by omega)]
    simp [move]
  · rw [run_add, run_move hrs regs j (by omega), run_one,
      step_dec_pos (P := move r s) (b := 2) rfl (by rw [hval]; omega)]
    simp [move]
theorem realises_move {r s : Fin k} (hrs : r ≠ s) :
    Realises (move r s) fun regs i =>
      if i = r then 0 else if i = s then regs s + regs r else regs i := by
  intro regs
  refine ⟨2 * regs r + 1, pc_run_move hrs regs, ?_⟩
  have hval : moveState r s regs (regs r) r = 0 := by simp [moveState]
  rw [run_add, run_move hrs regs _ (Nat.le_refl _), run_one,
    step_dec_zero (P := move r s) (a := 1) rfl hval, show (move r s).length = 2 from rfl]
  refine congrArg _ (funext fun i => ?_)
  simp only [moveState]
  split_ifs <;> simp_all
def moveTwo (r s t : Fin k) : Program k := [.dec r 1 3, .inc s 2, .inc t 0]
private def moveTwoState (r s t : Fin k) (regs : Fin k → ℕ) (j : ℕ) : Fin k → ℕ :=
  fun i => if i = r then regs r - j else if i = s then regs s + j
    else if i = t then regs t + j else regs i
private theorem run_moveTwo_body {r s t : Fin k} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (R : Fin k → ℕ) (hR : R r ≠ 0) :
    run (moveTwo r s t) ⟨0, R⟩ 3 =
      ⟨0, fun i => if i = r then R r - 1 else if i = s then R s + 1
        else if i = t then R t + 1 else R i⟩ := by
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, run_add, run_add, run_one, run_one, run_one,
    step_dec_pos (P := moveTwo r s t) (b := 3) rfl hR,
    step_inc (P := moveTwo r s t) (p := 1) (a := 2) rfl,
    step_inc (P := moveTwo r s t) (p := 2) (a := 0) rfl]
  refine congrArg _ (funext fun i => ?_)
  simp only [Function.update_apply]
  split_ifs <;> simp_all
private theorem run_moveTwo {r s t : Fin k} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (regs : Fin k → ℕ) : ∀ j ≤ regs r,
    run (moveTwo r s t) ⟨0, regs⟩ (3 * j) = ⟨0, moveTwoState r s t regs j⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    refine congrArg _ (funext fun i => ?_)
    simp only [moveTwoState]
    split_ifs <;> simp_all
  | succ j ih =>
    intro hj
    have hval : moveTwoState r s t regs j r = regs r - j := by simp [moveTwoState]
    rw [show 3 * (j + 1) = 3 * j + 3 by omega, run_add, ih (by omega),
      run_moveTwo_body hrs hrt hst _ (by rw [hval]; omega)]
    refine congrArg _ (funext fun i => ?_)
    simp only [moveTwoState]
    split_ifs <;> simp_all <;> omega
private theorem pc_run_moveTwo {r s t : Fin k} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (regs : Fin k → ℕ) : ∀ m < 3 * regs r + 1,
    (run (moveTwo r s t) ⟨0, regs⟩ m).pc < (moveTwo r s t).length := by
  intro m hm
  obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 3 ∧ m = 3 * j + c :=
    ⟨m / 3, m % 3, Nat.mod_lt _ (by omega), by omega⟩
  have hjr : j ≤ regs r := by omega
  have hval : moveTwoState r s t regs j r = regs r - j := by simp [moveTwoState]
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · rw [Nat.add_zero, run_moveTwo hrs hrt hst regs j hjr]
    simp [moveTwo]
  · rw [run_add, run_moveTwo hrs hrt hst regs j hjr, run_one,
      step_dec_pos (P := moveTwo r s t) (b := 3) rfl (by rw [hval]; omega)]
    simp [moveTwo]
  · rw [show 3 * j + 2 = 3 * j + 1 + 1 by omega, run_add, run_add,
      run_moveTwo hrs hrt hst regs j hjr, run_one, run_one,
      step_dec_pos (P := moveTwo r s t) (regs := moveTwoState r s t regs j) (b := 3) rfl
        (by rw [hval]; omega),
      step_inc (P := moveTwo r s t) (p := 1) (a := 2) rfl]
    simp [moveTwo]
theorem realises_moveTwo {r s t : Fin k} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    Realises (moveTwo r s t) fun regs i => if i = r then 0 else if i = s then regs s + regs r
      else if i = t then regs t + regs r else regs i := by
  intro regs
  refine ⟨3 * regs r + 1, pc_run_moveTwo hrs hrt hst regs, ?_⟩
  have hval : moveTwoState r s t regs (regs r) r = 0 := by simp [moveTwoState]
  rw [run_add, run_moveTwo hrs hrt hst regs _ (Nat.le_refl _), run_one,
    step_dec_zero (P := moveTwo r s t) (a := 1) rfl hval,
    show (moveTwo r s t).length = 3 from rfl]
  refine congrArg _ (funext fun i => ?_)
  simp only [moveTwoState]
  split_ifs <;> simp_all
def copy (r s t : Fin k) : Program k :=
  seq (clear s) (seq (clear t) (seq (moveTwo r s t) (move t r)))
theorem realises_copy {r s t : Fin k} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    Realises (copy r s t) fun regs i =>
      if i = s then regs r else if i = t then 0 else regs i := by
  refine (((realises_clear s).seq ((realises_clear t).seq
    ((realises_moveTwo hrs hrt hst).seq (realises_move (Ne.symm hrt))))).congr fun regs => ?_)
  funext i
  simp only [Function.update_apply]
  split_ifs <;> simp_all
def syncDec (hi lo : Fin k) : Program k := [.dec hi 1 3, .dec lo 0 2, .inc hi 3]
private def syncDecState (hi lo : Fin k) (regs : Fin k → ℕ) (j : ℕ) : Fin k → ℕ :=
  fun i => if i = hi then regs hi - j else if i = lo then regs lo - j else regs i
private theorem run_syncDec_body {hi lo : Fin k} (hne : hi ≠ lo) (R : Fin k → ℕ)
    (hH : R hi ≠ 0) (hL : R lo ≠ 0) :
    run (syncDec hi lo) ⟨0, R⟩ 2 =
      ⟨0, fun i => if i = hi then R hi - 1 else if i = lo then R lo - 1 else R i⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
    step_dec_pos (P := syncDec hi lo) (b := 3) rfl hH,
    step_dec_pos (P := syncDec hi lo) (p := 1) (a := 0) (b := 2) rfl
      (by rwa [Function.update_of_ne hne.symm])]
  refine congrArg _ (funext fun i => ?_)
  simp only [Function.update_apply]
  split_ifs <;> simp_all
private theorem run_syncDec {hi lo : Fin k} (hne : hi ≠ lo) (regs : Fin k → ℕ) :
    ∀ j ≤ min (regs hi) (regs lo),
      run (syncDec hi lo) ⟨0, regs⟩ (2 * j) = ⟨0, syncDecState hi lo regs j⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    refine congrArg _ (funext fun i => ?_)
    simp only [syncDecState]
    split_ifs <;> simp_all
  | succ j ih =>
    intro hj
    have hvH : syncDecState hi lo regs j hi = regs hi - j := by simp [syncDecState]
    have hvL : syncDecState hi lo regs j lo = regs lo - j := by simp [syncDecState, hne.symm]
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, run_add, ih (by omega),
      run_syncDec_body hne _ (by rw [hvH]; omega) (by rw [hvL]; omega)]
    refine congrArg _ (funext fun i => ?_)
    simp only [syncDecState]
    split_ifs <;> simp_all <;> omega
theorem realises_syncDec {hi lo : Fin k} (hne : hi ≠ lo) :
    Realises (syncDec hi lo) fun regs i =>
      if i = hi then regs hi - regs lo else if i = lo then regs lo - regs hi else regs i := by
  intro regs
  have hstate : ∀ j, syncDecState hi lo regs j hi = regs hi - j := by
    intro j; simp [syncDecState]
  have hstateL : ∀ j, syncDecState hi lo regs j lo = regs lo - j := by
    intro j; simp [syncDecState, hne.symm]
  by_cases hle : regs hi ≤ regs lo
  ·
    refine ⟨2 * regs hi + 1, fun m hm => ?_, ?_⟩
    · obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 2 ∧ m = 2 * j + c :=
        ⟨m / 2, m % 2, Nat.mod_lt _ (by omega), by omega⟩
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · rw [Nat.add_zero, run_syncDec hne regs j (by omega)]
        simp [syncDec]
      · rw [run_add, run_syncDec hne regs j (by omega), run_one,
          step_dec_pos (P := syncDec hi lo) (b := 3) rfl (by rw [hstate]; omega)]
        simp [syncDec]
    · rw [run_add, run_syncDec hne regs (regs hi) (by omega), run_one,
        step_dec_zero (P := syncDec hi lo) (a := 1) rfl (by rw [hstate]; omega),
        show (syncDec hi lo).length = 3 from rfl]
      refine congrArg _ (funext fun i => ?_)
      simp only [syncDecState]
      split_ifs <;> simp_all
  ·
    refine ⟨2 * regs lo + 3, fun m hm => ?_, ?_⟩
    · obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 2 ∧ m = 2 * j + c :=
        ⟨m / 2, m % 2, Nat.mod_lt _ (by omega), by omega⟩
      rcases (show j ≤ regs lo ∨ j = regs lo + 1 by omega) with hjL | rfl
      · rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
        · rw [Nat.add_zero, run_syncDec hne regs j (by omega)]
          simp [syncDec]
        · rw [run_add, run_syncDec hne regs j (by omega), run_one,
            step_dec_pos (P := syncDec hi lo) (b := 3) rfl (by rw [hstate]; omega)]
          simp [syncDec]
      · have hc0 : c = 0 := by omega
        subst hc0
        rw [show 2 * (regs lo + 1) + 0 = 2 * regs lo + 1 + 1 by omega, run_add, run_add,
          run_syncDec hne regs (regs lo) (by omega), run_one, run_one,
          step_dec_pos (P := syncDec hi lo) (regs := syncDecState hi lo regs (regs lo))
            (b := 3) rfl
            (by rw [hstate]; omega),
          step_dec_zero (P := syncDec hi lo) (p := 1) (a := 0) (b := 2) rfl
            (by rw [Function.update_of_ne hne.symm, hstateL]; omega)]
        simp [syncDec]
    · rw [show 2 * regs lo + 3 = 2 * regs lo + 1 + 1 + 1 by omega, run_add, run_add, run_add,
        run_syncDec hne regs (regs lo) (by omega), run_one, run_one, run_one,
        step_dec_pos (P := syncDec hi lo) (regs := syncDecState hi lo regs (regs lo)) (b := 3)
          rfl (by rw [hstate]; omega),
        step_dec_zero (P := syncDec hi lo) (p := 1) (a := 0) (b := 2) rfl
          (by rw [Function.update_of_ne hne.symm, hstateL]; omega),
        step_inc (P := syncDec hi lo) (p := 2) (a := 3) rfl,
        show (syncDec hi lo).length = 3 from rfl]
      refine congrArg _ (funext fun i => ?_)
      simp only [Function.update_apply, syncDecState]
      split_ifs <;> simp_all <;> omega
def compare (a b lo hi tmp : Fin k) : Program k :=
  seq (copy b lo tmp) (seq (copy a hi tmp) (syncDec hi lo))
theorem realises_compare {a b lo hi tmp : Fin k} (hlh : lo ≠ hi) (hlt : lo ≠ tmp)
    (hht : hi ≠ tmp) (hal : a ≠ lo) (hah : a ≠ hi) (hat : a ≠ tmp) (hbl : b ≠ lo)
    (hbt : b ≠ tmp) :
    Realises (compare a b lo hi tmp) fun regs i =>
      if i = lo then regs b - regs a else if i = hi then regs a - regs b
        else if i = tmp then 0 else regs i := by
  refine (((realises_copy hbl hbt hlt).seq
    ((realises_copy hah hat hht).seq (realises_syncDec hlh.symm))).congr fun regs => ?_)
  funext i
  split_ifs <;> simp_all
theorem run_drain_partial {P : Program k} {r : Fin k} {p e : ℕ}
    (hp : P[p]? = some (.dec r p e)) (regs : Fin k → ℕ) :
    ∀ m ≤ regs r, run P ⟨p, regs⟩ m = ⟨p, Function.update regs r (regs r - m)⟩ := by
  intro m
  induction m with
  | zero =>
    intro _
    refine congrArg _ (funext fun i => ?_)
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  | succ m ih =>
    intro hm
    rw [show m + 1 = m + 1 from rfl, run_add, ih (by omega), run_one,
      step_dec_pos (P := P) hp (by rw [Function.update_self]; omega)]
    refine congrArg _ (funext fun i => ?_)
    simp only [Function.update_apply]
    split_ifs <;> omega
theorem run_drain {P : Program k} {r : Fin k} {p e : ℕ} (hp : P[p]? = some (.dec r p e))
    (regs : Fin k → ℕ) :
    run P ⟨p, regs⟩ (regs r + 1) = ⟨e, Function.update regs r 0⟩ := by
  rw [run_add, run_drain_partial hp regs _ (Nat.le_refl _), run_one,
    step_dec_zero (P := P) hp (by rw [Function.update_self]; omega)]
  refine congrArg _ (funext fun i => ?_)
  simp only [Function.update_apply]
  split_ifs <;> simp_all
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.ForMathlib.PairingEnumeration
section
namespace Nat
def pairNext : ℕ × ℕ → ℕ × ℕ
  | (a, b) =>
      if a < b then (if a + 1 < b then (a + 1, b) else (b, 0))
      else if a = b then (0, a + 1)
      else (a, b + 1)
theorem pair_pairNext (p : ℕ × ℕ) :
    Nat.pair (pairNext p).1 (pairNext p).2 = Nat.pair p.1 p.2 + 1 := by
  obtain ⟨a, b⟩ := p
  rcases lt_trichotomy a b with h | h | h
  · by_cases h2 : a + 1 < b
    · rw [show pairNext (a, b) = (a + 1, b) by simp [pairNext, h, h2]]
      simp only [Nat.pair, if_pos h, if_pos h2]
      ring
    · have hb : b = a + 1 := by omega
      subst hb
      rw [show pairNext (a, a + 1) = (a + 1, 0) by simp [pairNext]]
      simp only [Nat.pair, if_pos h, if_neg (by omega : ¬ a + 1 < 0)]
      ring
  · subst h
    rw [show pairNext (a, a) = (0, a + 1) by simp [pairNext]]
    simp only [Nat.pair, if_pos (by omega : (0 : ℕ) < a + 1),
      if_neg (by omega : ¬ a < a)]
    ring
  · have hnlt : ¬ a < b := by omega
    have hne : ¬ a = b := by omega
    rw [show pairNext (a, b) = (a, b + 1) by simp [pairNext, hnlt, hne]]
    simp only [Nat.pair, if_neg (by omega : ¬ a < b + 1), if_neg (by omega : ¬ a < b)]
    ring
theorem pair_iterate_pairNext (q : ℕ) :
    Nat.pair (pairNext^[q] (0, 0)).1 (pairNext^[q] (0, 0)).2 = q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Function.iterate_succ_apply', pair_pairNext, ih]
theorem iterate_pairNext (n : ℕ) : pairNext^[n] (0, 0) = Nat.unpair n := by
  conv_rhs => rw [← pair_iterate_pairNext n]
  rw [Nat.unpair_pair]
theorem iterate_pairNext_ne_of_lt {q a b : ℕ} (h : q < Nat.pair a b) :
    pairNext^[q] (0, 0) ≠ (a, b) := by
  intro hq
  rw [← pair_iterate_pairNext q, hq] at h
  exact Nat.lt_irrefl _ h
theorem iterate_pairNext_pair (a b : ℕ) : pairNext^[Nat.pair a b] (0, 0) = (a, b) := by
  rw [iterate_pairNext, Nat.unpair_pair]
example : pairNext^[5] (0, 0) = (1, 2) := by decide
example : Nat.pair 1 2 = 5 := by decide
example : pairNext (2, 2) = (0, 3) := by decide
end Nat
end

-- Hilbert10.Internal.RegisterMachinePairing
section
namespace Hilbert10
namespace RegisterMachine
def pairNextFinish : Program 5 :=
  [.dec 2 1 4,
   .dec 2 2 3,
   .dec 2 2 8,
   .inc 0 9,
   .dec 3 5 6,
   .dec 3 5 7,
   .dec 0 6 7,
   .inc 1 10,
   .inc 0 10,
   .dec 1 9 10]
def finishState (regs : Fin 5 → ℕ) : Fin 5 → ℕ :=
  if 2 ≤ regs 2 then fun i => if i = 0 then regs 0 + 1 else if i = 2 then 0 else regs i
  else if regs 2 = 1 then
    fun i => if i = 0 then regs 0 + 1 else if i = 1 then 0 else if i = 2 then 0 else regs i
  else if regs 3 = 0 then fun i => if i = 0 then 0 else if i = 1 then regs 1 + 1 else regs i
  else fun i => if i = 1 then regs 1 + 1 else if i = 3 then 0 else regs i
theorem realises_pairNextFinish : Realises pairNextFinish finishState := by
  intro regs
  by_cases h2 : 2 ≤ regs 2
  ·
    have hL : regs 2 ≠ 0 := by omega
    have hpre : run pairNextFinish ⟨0, regs⟩ 2 =
        ⟨2, Function.update regs 2 (regs 2 - 2)⟩ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
        step_dec_pos (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl hL,
        step_dec_pos (P := pairNextFinish) (p := 1) (a := 2) (b := 3) rfl
          (by rw [Function.update_self]; omega)]
      refine congrArg _ (funext fun i => ?_)
      simp only [Function.update_apply]
      split_ifs <;> omega
    have hdrain : run pairNextFinish ⟨2, Function.update regs 2 (regs 2 - 2)⟩
        (regs 2 - 2 + 1) = ⟨8, Function.update regs 2 0⟩ := by
      have h := run_drain (P := pairNextFinish) (r := 2) (p := 2) (e := 8) rfl
        (Function.update regs 2 (regs 2 - 2))
      rwa [Function.update_self, Function.update_idem] at h
    refine ⟨regs 2 + 2, fun m hm => ?_, ?_⟩
    · rcases (show m = 0 ∨ m = 1 ∨ (2 ≤ m ∧ m ≤ regs 2) ∨ m = regs 2 + 1 by omega)
        with rfl | rfl | ⟨hm2, hm3⟩ | rfl
      · simp [pairNextFinish]
      · rw [run_one, step_dec_pos (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl hL]
        simp [pairNextFinish]
      · rw [show m = 2 + (m - 2) by omega, run_add, hpre,
          run_drain_partial (P := pairNextFinish) (r := 2) (p := 2) (e := 8) rfl _ (m - 2)
            (by rw [Function.update_self]; omega)]
        simp [pairNextFinish]
      · rw [show regs 2 + 1 = 2 + (regs 2 - 2 + 1) by omega, run_add, hpre, hdrain]
        simp [pairNextFinish]
    · rw [show regs 2 + 2 = 2 + (regs 2 - 2 + 1) + 1 by omega, run_add, run_add, hpre, hdrain,
        run_one, step_inc (P := pairNextFinish) (p := 8) (a := 10) rfl,
        show pairNextFinish.length = 10 from rfl]
      refine congrArg _ (funext fun i => ?_)
      simp only [finishState, if_pos h2, Function.update_apply]
      split_ifs <;> simp_all
  · by_cases h1 : regs 2 = 1
    ·
      have hpre : run pairNextFinish ⟨0, regs⟩ 3 =
          ⟨9, Function.update (Function.update regs 2 0) 0 (regs 0 + 1)⟩ := by
        rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, run_add, run_add, run_one, run_one, run_one,
          step_dec_pos (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl (by omega),
          step_dec_zero (P := pairNextFinish) (p := 1) (a := 2) (b := 3) rfl
            (by rw [Function.update_self]; omega),
          step_inc (P := pairNextFinish) (p := 3) (a := 9) rfl]
        refine congrArg _ (funext fun i => ?_)
        simp only [Function.update_apply]
        split_ifs <;> simp_all
      have hdrain : run pairNextFinish
          ⟨9, Function.update (Function.update regs 2 0) 0 (regs 0 + 1)⟩ (regs 1 + 1) =
          ⟨10, Function.update
            (Function.update (Function.update regs 2 0) 0 (regs 0 + 1)) 1 0⟩ := by
        have h := run_drain (P := pairNextFinish) (r := 1) (p := 9) (e := 10) rfl
          (Function.update (Function.update regs 2 0) 0 (regs 0 + 1))
        rwa [show Function.update (Function.update regs 2 0) 0 (regs 0 + 1) 1 = regs 1 by
          simp] at h
      refine ⟨regs 1 + 4, fun m hm => ?_, ?_⟩
      · rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ (3 ≤ m ∧ m ≤ regs 1 + 3) by omega)
          with rfl | rfl | rfl | ⟨hm3, hm4⟩
        · simp [pairNextFinish]
        · rw [run_one, step_dec_pos (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl
            (by omega)]
          simp [pairNextFinish]
        · rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
            step_dec_pos (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl (by omega),
            step_dec_zero (P := pairNextFinish) (p := 1) (a := 2) (b := 3) rfl
              (by rw [Function.update_self]; omega)]
          simp [pairNextFinish]
        · rw [show m = 3 + (m - 3) by omega, run_add, hpre,
            run_drain_partial (P := pairNextFinish) (r := 1) (p := 9) (e := 10) rfl _ (m - 3)
              (by rw [show Function.update (Function.update regs 2 0) 0 (regs 0 + 1) 1 = regs 1 by
                simp]; omega)]
          simp [pairNextFinish]
      · rw [show regs 1 + 4 = 3 + (regs 1 + 1) by omega, run_add, hpre, hdrain,
          show pairNextFinish.length = 10 from rfl]
        refine congrArg _ (funext fun i => ?_)
        simp only [finishState, if_neg h2, if_pos h1, Function.update_apply]
        split_ifs <;> simp_all
    · by_cases h3 : regs 3 = 0
      ·
        have hpre : run pairNextFinish ⟨0, regs⟩ 2 = ⟨6, regs⟩ := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
            step_dec_zero (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl (by omega),
            step_dec_zero (P := pairNextFinish) (p := 4) (a := 5) (b := 6) rfl h3]
        have hdrain : run pairNextFinish ⟨6, regs⟩ (regs 0 + 1) =
            ⟨7, Function.update regs 0 0⟩ :=
          run_drain (P := pairNextFinish) (r := 0) (p := 6) (e := 7) rfl regs
        refine ⟨regs 0 + 4, fun m hm => ?_, ?_⟩
        · rcases (show m = 0 ∨ m = 1 ∨ (2 ≤ m ∧ m ≤ regs 0 + 2) ∨ m = regs 0 + 3 by omega)
            with rfl | rfl | ⟨hm2, hm3⟩ | rfl
          · simp [pairNextFinish]
          · rw [run_one, step_dec_zero (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl
              (by omega)]
            simp [pairNextFinish]
          · rw [show m = 2 + (m - 2) by omega, run_add, hpre,
              run_drain_partial (P := pairNextFinish) (r := 0) (p := 6) (e := 7) rfl _ (m - 2)
                (by omega)]
            simp [pairNextFinish]
          · rw [show regs 0 + 3 = 2 + (regs 0 + 1) by omega, run_add, hpre, hdrain]
            simp [pairNextFinish]
        · rw [show regs 0 + 4 = 2 + (regs 0 + 1) + 1 by omega, run_add, run_add, hpre, hdrain,
            run_one, step_inc (P := pairNextFinish) (p := 7) (a := 10) rfl,
            show pairNextFinish.length = 10 from rfl]
          refine congrArg _ (funext fun i => ?_)
          simp only [finishState, if_neg h2, if_neg h1, if_pos h3,
            Function.update_apply]
          split_ifs <;> simp_all
      ·
        have hpre : run pairNextFinish ⟨0, regs⟩ 2 =
            ⟨5, Function.update regs 3 (regs 3 - 1)⟩ := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, run_add, run_one, run_one,
            step_dec_zero (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl (by omega),
            step_dec_pos (P := pairNextFinish) (p := 4) (a := 5) (b := 6) rfl h3]
        have hdrain : run pairNextFinish ⟨5, Function.update regs 3 (regs 3 - 1)⟩
            (regs 3 - 1 + 1) = ⟨7, Function.update regs 3 0⟩ := by
          have h := run_drain (P := pairNextFinish) (r := 3) (p := 5) (e := 7) rfl
            (Function.update regs 3 (regs 3 - 1))
          rwa [Function.update_self, Function.update_idem] at h
        refine ⟨regs 3 + 3, fun m hm => ?_, ?_⟩
        · rcases (show m = 0 ∨ m = 1 ∨ (2 ≤ m ∧ m ≤ regs 3 + 1) ∨ m = regs 3 + 2 by omega)
            with rfl | rfl | ⟨hm2, hm3⟩ | rfl
          · simp [pairNextFinish]
          · rw [run_one, step_dec_zero (P := pairNextFinish) (p := 0) (a := 1) (b := 4) rfl
              (by omega)]
            simp [pairNextFinish]
          · rw [show m = 2 + (m - 2) by omega, run_add, hpre,
              run_drain_partial (P := pairNextFinish) (r := 3) (p := 5) (e := 7) rfl _ (m - 2)
                (by rw [Function.update_self]; omega)]
            simp [pairNextFinish]
          · rw [show regs 3 + 2 = 2 + (regs 3 - 1 + 1) by omega, run_add, hpre, hdrain]
            simp [pairNextFinish]
        · rw [show regs 3 + 3 = 2 + (regs 3 - 1 + 1) + 1 by omega, run_add, run_add, hpre,
            hdrain, run_one, step_inc (P := pairNextFinish) (p := 7) (a := 10) rfl,
            show pairNextFinish.length = 10 from rfl]
          refine congrArg _ (funext fun i => ?_)
          simp only [finishState, if_neg h2, if_neg h1, if_neg h3,
            Function.update_apply]
          split_ifs <;> simp_all
def pairNextMachine : Program 5 := seq (compare 0 1 2 3 4) pairNextFinish
theorem realises_pairNextMachine :
    Realises pairNextMachine fun regs i =>
      if i = 0 then (Nat.pairNext (regs 0, regs 1)).1
      else if i = 1 then (Nat.pairNext (regs 0, regs 1)).2
      else 0 := by
  refine ((realises_compare (a := 0) (b := 1) (lo := 2) (hi := 3) (tmp := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).seq realises_pairNextFinish).congr fun regs => ?_
  rw [finishState]
  simp only [Fin.reduceEq, ite_true, ite_false]
  by_cases h2 : 2 ≤ regs 1 - regs 0
  · rw [if_pos h2, show Nat.pairNext (regs 0, regs 1) = (regs 0 + 1, regs 1) by
      simp only [Nat.pairNext]
      rw [if_pos (show regs 0 < regs 1 by omega),
        if_pos (show regs 0 + 1 < regs 1 by omega)]]
    funext i
    fin_cases i <;> simp
    all_goals omega
  · rw [if_neg h2]
    by_cases h1 : regs 1 - regs 0 = 1
    · rw [if_pos h1, show Nat.pairNext (regs 0, regs 1) = (regs 0 + 1, 0) by
        simp only [Nat.pairNext]
        rw [if_pos (show regs 0 < regs 1 by omega),
          if_neg (show ¬ regs 0 + 1 < regs 1 by omega)]
        exact congrArg (fun x => (x, 0)) (by omega)]
      funext i
      fin_cases i <;> simp
      all_goals omega
    · rw [if_neg h1]
      by_cases h3 : regs 0 - regs 1 = 0
      · rw [if_pos h3, show Nat.pairNext (regs 0, regs 1) = (0, regs 0 + 1) by
          simp only [Nat.pairNext]
          rw [if_neg (show ¬ regs 0 < regs 1 by omega),
            if_pos (show regs 0 = regs 1 by omega)]]
        funext i
        fin_cases i <;> simp
        all_goals omega
      · rw [if_neg h3, show Nat.pairNext (regs 0, regs 1) = (regs 0, regs 1 + 1) by
          simp only [Nat.pairNext]
          rw [if_neg (show ¬ regs 0 < regs 1 by omega),
            if_neg (show ¬ regs 0 = regs 1 by omega)]]
        funext i
        fin_cases i <;> simp
        all_goals omega
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.CleanScratch
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
def unaryConfig (k : ℕ) (x : ℕ) : Fin (k + 1) → ℕ := Function.update (fun _ => 0) 0 x
@[simp] theorem unaryConfig_zero (k x : ℕ) : unaryConfig k x 0 = x := by simp [unaryConfig]
theorem unaryConfig_of_ne {x : ℕ} {i : Fin (k + 1)} (h : i ≠ 0) : unaryConfig k x i = 0 := by
  simp [unaryConfig, h]
@[simp] theorem update_unaryConfig (k x y : ℕ) :
    Function.update (unaryConfig k x) 0 y = unaryConfig k y := by
  simp [unaryConfig, Function.update_idem]
def CleanPartComputesUnary (P : Program (k + 1)) (f : ℕ →. ℕ) : Prop :=
  ∀ x : ℕ,
    (∀ y ∈ f x, ∃ n, (∀ m < n, (run P ⟨0, unaryConfig k x⟩ m).pc < P.length) ∧
        run P ⟨0, unaryConfig k x⟩ n = ⟨P.length, unaryConfig k y⟩) ∧
      (Halts P ⟨0, unaryConfig k x⟩ → (f x).Dom)
theorem CleanPartComputesUnary.exit {P : Program (k + 1)} {f} (h : CleanPartComputesUnary P f)
    {x y : ℕ} (hy : y ∈ f x) :
    ∃ n, (∀ m < n, (run P ⟨0, unaryConfig k x⟩ m).pc < P.length) ∧
      run P ⟨0, unaryConfig k x⟩ n = ⟨P.length, unaryConfig k y⟩ :=
  (h x).1 y hy
theorem CleanPartComputesUnary.dom {P : Program (k + 1)} {f} (h : CleanPartComputesUnary P f)
    {x : ℕ} (hh : Halts P ⟨0, unaryConfig k x⟩) : (f x).Dom :=
  (h x).2 hh
theorem CleanPartComputesUnary.halts_iff {P : Program (k + 1)} {f}
    (h : CleanPartComputesUnary P f) (x : ℕ) :
    Halts P ⟨0, unaryConfig k x⟩ ↔ (f x).Dom := by
  refine ⟨h.dom, fun hd => ?_⟩
  obtain ⟨n, _, hn⟩ := h.exit (Part.get_mem hd)
  exact ⟨n, by rw [hn]; exact Nat.le_refl _⟩
theorem CleanPartComputesUnary.congr {P : Program (k + 1)} {f g : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) (hfg : ∀ x, f x = g x) : CleanPartComputesUnary P g := by
  intro x
  rw [← hfg]
  exact h x
theorem PartComputesUnary.toClean {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : PartComputesUnary P f) : CleanPartComputesUnary P f := by
  intro x
  refine ⟨fun y hy => ?_, fun hh => ?_⟩
  · have hy' : y ∈ f (unaryConfig k x 0) := by simpa using hy
    obtain ⟨n, hin, hex⟩ := h.exit (regs := unaryConfig k x)
      (Part.mem_map (fun z => Function.update (unaryConfig k x) 0 z) hy')
    exact ⟨n, hin, by rw [hex]; simp⟩
  · have hd : (f (unaryConfig k x 0)).Dom := h.dom hh
    simpa using hd
theorem CleanPartComputesUnary.comp {P Q : Program (k + 1)} {inner outer : ℕ →. ℕ}
    (hP : CleanPartComputesUnary P inner) (hQ : CleanPartComputesUnary Q outer) :
    CleanPartComputesUnary (P ++ shiftJumps P.length Q) fun x => inner x >>= outer := by
  intro x
  refine ⟨fun z hz => ?_, fun hh => ?_⟩
  · obtain ⟨y, hy, hz'⟩ := Part.mem_bind_iff.mp hz
    obtain ⟨nP, hPin, hPex⟩ := hP.exit hy
    obtain ⟨nQ, hQin, hQex⟩ := hQ.exit hz'
    exact ⟨nP + nQ, join_exit hPin hPex hQin hQex⟩
  · have hPd : (inner x).Dom := hP.dom (halts_prefix_of_halts_append hh)
    have hy : (inner x).get hPd ∈ inner x := Part.get_mem hPd
    obtain ⟨nP, hPin, hPex⟩ := hP.exit hy
    obtain ⟨N, hN⟩ := hh
    have hNge : nP ≤ N := by
      by_contra hlt
      rw [run_append_of_lt fun j hj => hPin j (Nat.lt_trans hj (Nat.not_le.mp hlt))] at hN
      exact absurd hN (Nat.not_le.mpr (Nat.lt_of_lt_of_le (hPin N (Nat.not_le.mp hlt)) (by simp)))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hNge
    rw [run_join hPin hPex j] at hN
    have hQh : Halts Q ⟨0, unaryConfig k ((inner x).get hPd)⟩ := by
      refine ⟨j, ?_⟩
      have hle : (P ++ shiftJumps P.length Q).length
          ≤ (run Q ⟨0, unaryConfig k ((inner x).get hPd)⟩ j).pc + P.length := hN
      rw [length_append_shiftJumps] at hle
      exact show Q.length ≤ (run Q ⟨0, unaryConfig k ((inner x).get hPd)⟩ j).pc by omega
    exact Part.dom_iff_mem.mpr ⟨_, Part.mem_bind hy (Part.get_mem (hQ.dom hQh))⟩
theorem CleanPartComputesUnary.call {k' : ℕ} {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) {σ : Fin (k + 1) → Fin (k' + 1)} (hσ : Function.Injective σ)
    {regs : Fin (k' + 1) → ℕ} {x : ℕ} (hx : regs (σ 0) = x)
    (hclean : ∀ i, i ≠ 0 → regs (σ i) = 0) :
    (∀ y ∈ f x, ∃ n out,
        (∀ m < n, (run (renameRegs σ P) ⟨0, regs⟩ m).pc < (renameRegs σ P).length) ∧
        run (renameRegs σ P) ⟨0, regs⟩ n = ⟨(renameRegs σ P).length, out⟩ ∧
        out (σ 0) = y ∧ (∀ i, i ≠ 0 → out (σ i) = 0) ∧
        ∀ r, (∀ i, r ≠ σ i) → out r = regs r) ∧
      (Halts (renameRegs σ P) ⟨0, regs⟩ → (f x).Dom) := by
  have hcomp : regs ∘ σ = unaryConfig k x := by
    funext i
    by_cases hi : i = 0
    · subst hi; simpa using hx
    · simpa [unaryConfig_of_ne hi] using hclean i hi
  have hren : Renamed σ ⟨0, unaryConfig k x⟩ ⟨0, regs⟩ := ⟨rfl, fun i => congrFun hcomp i⟩
  refine ⟨fun y hy => ?_, fun hh => h.dom ((halts_renameRegs_iff hσ hren).mp hh)⟩
  obtain ⟨n, hin, hex⟩ := h.exit hy
  have hexr : (run P ⟨0, unaryConfig k x⟩ n).regs = unaryConfig k y := by rw [hex]
  refine ⟨n, (run (renameRegs σ P) ⟨0, regs⟩ n).regs, fun m hm => ?_, ?_, ?_, fun i hi => ?_,
    fun r hr => ?_⟩
  · rw [(hren.run (P := P) hσ m).pc, length_renameRegs]
    exact hin m hm
  · have hpc : (run (renameRegs σ P) ⟨0, regs⟩ n).pc = (renameRegs σ P).length := by
      rw [(hren.run (P := P) hσ n).pc, hex, length_renameRegs]
    rw [← hpc]
  · rw [(hren.run (P := P) hσ n).regs 0, hexr, unaryConfig_zero]
  · rw [(hren.run (P := P) hσ n).regs i, hexr, unaryConfig_of_ne hi]
  · exact regs_run_renameRegs_of_ne hr n
noncomputable def callState {k k' : ℕ} (σ : Fin (k + 1) → Fin (k' + 1))
    (regs : Fin (k' + 1) → ℕ) (y : ℕ) : Fin (k' + 1) → ℕ :=
  Function.extend σ (unaryConfig k y) regs
variable {k' : ℕ} {σ : Fin (k + 1) → Fin (k' + 1)}
@[simp] theorem callState_apply (hσ : Function.Injective σ) (regs : Fin (k' + 1) → ℕ) (y : ℕ)
    (i : Fin (k + 1)) : callState σ regs y (σ i) = unaryConfig k y i :=
  hσ.extend_apply _ _ _
theorem callState_zero (hσ : Function.Injective σ) (regs : Fin (k' + 1) → ℕ) (y : ℕ) :
    callState σ regs y (σ 0) = y := by rw [callState_apply hσ, unaryConfig_zero]
theorem callState_of_ne (hσ : Function.Injective σ) (regs : Fin (k' + 1) → ℕ) (y : ℕ)
    {i : Fin (k + 1)} (hi : i ≠ 0) : callState σ regs y (σ i) = 0 := by
  rw [callState_apply hσ, unaryConfig_of_ne hi]
theorem callState_of_not_mem (regs : Fin (k' + 1) → ℕ) (y : ℕ) {r : Fin (k' + 1)}
    (hr : ∀ i, r ≠ σ i) : callState σ regs y r = regs r :=
  Function.extend_apply' _ _ _ (by rintro ⟨i, rfl⟩; exact hr i rfl)
theorem CleanPartComputesUnary.call_exit {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) (hσ : Function.Injective σ) {regs : Fin (k' + 1) → ℕ}
    {x : ℕ} (hx : regs (σ 0) = x) (hclean : ∀ i, i ≠ 0 → regs (σ i) = 0) {y : ℕ}
    (hy : y ∈ f x) :
    ∃ n, (∀ m < n, (run (renameRegs σ P) ⟨0, regs⟩ m).pc < (renameRegs σ P).length) ∧
      run (renameRegs σ P) ⟨0, regs⟩ n =
        ⟨(renameRegs σ P).length, callState σ regs y⟩ := by
  classical
  obtain ⟨n, out, hin, hex, h0, hne, hoff⟩ := (h.call hσ hx hclean).1 y hy
  refine ⟨n, hin, ?_⟩
  rw [hex]
  refine congrArg _ (funext fun r => ?_)
  by_cases hrng : ∃ i, r = σ i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply hσ]
    by_cases hi : i = 0
    · subst hi; rw [h0, unaryConfig_zero]
    · rw [hne i hi, unaryConfig_of_ne hi]
  · push Not at hrng
    rw [callState_of_not_mem regs y hrng, hoff r hrng]
theorem CleanPartComputesUnary.call_halts_iff {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) (hσ : Function.Injective σ) {regs : Fin (k' + 1) → ℕ}
    {x : ℕ} (hx : regs (σ 0) = x) (hclean : ∀ i, i ≠ 0 → regs (σ i) = 0) :
    Halts (renameRegs σ P) ⟨0, regs⟩ ↔ (f x).Dom := by
  refine ⟨(h.call hσ hx hclean).2, fun hd => ?_⟩
  obtain ⟨n, _, hn⟩ := h.call_exit hσ hx hclean (Part.get_mem hd)
  exact ⟨n, by rw [hn]; exact Nat.le_refl _⟩
def Accepts (P : Program (k + 1)) (x y : ℕ) : Prop :=
  ∃ n, (∀ m < n, (run P ⟨0, unaryConfig k x⟩ m).pc < P.length) ∧
    run P ⟨0, unaryConfig k x⟩ n = ⟨P.length, unaryConfig k y⟩
theorem CleanPartComputesUnary.accepts_iff {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) (x y : ℕ) : Accepts P x y ↔ y ∈ f x := by
  constructor
  · rintro ⟨n, hin, hex⟩
    have hdom : (f x).Dom := h.dom ⟨n, by rw [hex]; exact Nat.le_refl _⟩
    obtain ⟨n', hin', hex'⟩ := h.exit (Part.get_mem hdom)
    obtain ⟨-, hoo⟩ := exit_unique hin hex hin' hex'
    have hy : y = (f x).get hdom := by simpa using congrFun hoo 0
    rw [hy]
    exact Part.get_mem hdom
  · intro hy
    exact h.exit hy
theorem CleanPartComputesUnary.widen {P : Program (k + 1)} {f : ℕ →. ℕ}
    (h : CleanPartComputesUnary P f) {σ : Fin (k + 1) → Fin (k' + 1)}
    (hσ : Function.Injective σ) (hσ0 : σ 0 = 0) :
    CleanPartComputesUnary (RegisterMachine.renameRegs σ P) f := by
  classical
  have hne : ∀ i, i ≠ 0 → σ i ≠ 0 := fun i hi hc => hi (hσ (hc.trans hσ0.symm))
  intro x
  have hx : unaryConfig k' x (σ 0) = x := by rw [hσ0, unaryConfig_zero]
  have hcl : ∀ i, i ≠ 0 → unaryConfig k' x (σ i) = 0 := fun i hi =>
    unaryConfig_of_ne (hne i hi)
  refine ⟨fun y hy => ?_, fun hh => (h.call_halts_iff hσ hx hcl).mp hh⟩
  obtain ⟨n, hin, hex⟩ := h.call_exit hσ hx hcl hy
  refine ⟨n, hin, ?_⟩
  rw [hex]
  refine congrArg _ (funext fun r => ?_)
  by_cases hrng : ∃ i, r = σ i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply hσ]
    by_cases hi : i = 0
    · subst hi; rw [hσ0, unaryConfig_zero, unaryConfig_zero]
    · rw [unaryConfig_of_ne hi, unaryConfig_of_ne (hne i hi)]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng,
      unaryConfig_of_ne (by rintro rfl; exact hrng 0 hσ0.symm),
      unaryConfig_of_ne (by rintro rfl; exact hrng 0 hσ0.symm)]
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.RegisterMachineUnpair
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
def unpairBody : Program 6 := renameRegs Fin.succ pairNextMachine
theorem realises_unpairBody : Realises unpairBody fun regs i =>
    if i = 0 then regs 0
    else if i = 1 then (Nat.pairNext (regs 1, regs 2)).1
    else if i = 2 then (Nat.pairNext (regs 1, regs 2)).2
    else 0 := by
  refine realises_pairNextMachine.renameRegs (Fin.succ_injective 5) ?_ ?_
  · intro regs i
    fin_cases i <;> simp
  · intro regs r hr
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
    · simp
    · exact absurd rfl (hr i)
def unpairLoop : Program 6 :=
  [Instr.dec 0 1 (unpairBody.length + 2)] ++ shiftJumps 1 unpairBody ++ [Instr.dec 5 0 0]
theorem length_unpairLoop : unpairLoop.length = unpairBody.length + 2 := by
  simp [unpairLoop]
private theorem run_turn (R : Fin 6 → ℕ) (hR : R 0 ≠ 0) :
    ∃ n, (∀ m < n, (run unpairLoop ⟨0, R⟩ m).pc < unpairLoop.length) ∧
      run unpairLoop ⟨0, R⟩ n = ⟨0, fun i => if i = 0 then R 0 - 1
        else if i = 1 then (Nat.pairNext (R 1, R 2)).1
        else if i = 2 then (Nat.pairNext (R 1, R 2)).2 else 0⟩ := by
  set R1 := Function.update R 0 (R 0 - 1) with hR1
  have hstep : step unpairLoop ⟨0, R⟩ = ⟨1, R1⟩ :=
    step_dec_pos (P := unpairLoop) (p := 0) (a := 1) (b := unpairBody.length + 2) rfl hR
  obtain ⟨nb, hbin, hbex⟩ := realises_unpairBody R1
  have hmid : ∀ m ≤ nb, run unpairLoop ⟨1, R1⟩ m =
      ⟨(run unpairBody ⟨0, R1⟩ m).pc + 1, (run unpairBody ⟨0, R1⟩ m).regs⟩ := fun m hm =>
    run_middle (A := [Instr.dec 0 1 (unpairBody.length + 2)]) (C := [Instr.dec 5 0 0])
      hbin m hm
  have hbody : run unpairLoop ⟨1, R1⟩ nb =
      ⟨unpairBody.length + 1, fun i => if i = 0 then R1 0
        else if i = 1 then (Nat.pairNext (R1 1, R1 2)).1
        else if i = 2 then (Nat.pairNext (R1 1, R1 2)).2 else 0⟩ := by
    rw [hmid nb (Nat.le_refl _), hbex]
  refine ⟨nb + 2, fun m hm => ?_, ?_⟩
  · rcases (show m = 0 ∨ (1 ≤ m ∧ m ≤ nb) ∨ m = nb + 1 by omega) with rfl | ⟨hm1, hm2⟩ | rfl
    · rw [length_unpairLoop]; simp
    · rw [show m = 1 + (m - 1) by omega, run_add, run_one, hstep, hmid (m - 1) (by omega),
        length_unpairLoop]
      have := hbin (m - 1) (by omega)
      exact show (run unpairBody ⟨0, R1⟩ (m - 1)).pc + 1 < unpairBody.length + 2 by omega
    · rw [show nb + 1 = 1 + nb by omega, run_add, run_one, hstep, hbody, length_unpairLoop]
      exact show unpairBody.length + 1 < unpairBody.length + 2 by omega
  · have hidx : unpairLoop[unpairBody.length + 1]? = some (Instr.dec 5 0 0) := by
      rw [unpairLoop, List.getElem?_append_right (by simp)]
      simp
    have hzero : (fun i : Fin 6 => if i = 0 then R1 0
        else if i = 1 then (Nat.pairNext (R1 1, R1 2)).1
        else if i = 2 then (Nat.pairNext (R1 1, R1 2)).2 else 0) 5 = 0 := by
      simp only [Fin.reduceEq, ite_false]
    rw [show nb + 2 = 1 + nb + 1 by omega, run_add, run_add, run_one, run_one, hstep, hbody,
      step_dec_zero (P := unpairLoop) (p := unpairBody.length + 1) (a := 0) (b := 0) hidx hzero]
    refine congrArg _ (funext fun i => ?_)
    simp only [hR1, Function.update_apply]
    split_ifs <;> simp_all
private def loopState (n q : ℕ) : Fin 6 → ℕ :=
  fun i => if i = 0 then n - q
    else if i = 1 then (Nat.pairNext^[q] (0, 0)).1
    else if i = 2 then (Nat.pairNext^[q] (0, 0)).2 else 0
private theorem run_loop (n : ℕ) : ∀ q ≤ n, ∃ steps,
    (∀ m < steps, (run unpairLoop ⟨0, unaryConfig 5 n⟩ m).pc < unpairLoop.length) ∧
      run unpairLoop ⟨0, unaryConfig 5 n⟩ steps = ⟨0, loopState n q⟩ := by
  intro q
  induction q with
  | zero =>
    intro _
    refine ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m), ?_⟩
    refine congrArg _ (funext fun i => ?_)
    simp only [loopState, unaryConfig, Function.update_apply, Function.iterate_zero_apply]
    split_ifs <;> simp_all
  | succ q ih =>
    intro hq
    obtain ⟨steps, hin, hex⟩ := ih (by omega)
    have hne : loopState n q 0 ≠ 0 := by simp [loopState]; omega
    obtain ⟨nt, htin, htex⟩ := run_turn (loopState n q) hne
    refine ⟨steps + nt, (run_segment_trans hin hex htin htex).1, ?_⟩
    · rw [(run_segment_trans hin hex htin htex).2]
      have hiter : Nat.pairNext^[q + 1] (0, 0) = Nat.pairNext (Nat.pairNext^[q] (0, 0)) :=
        Function.iterate_succ_apply' _ _ _
      refine congrArg _ (funext fun i => ?_)
      simp only [loopState, hiter, Fin.reduceEq, ite_true, ite_false, Prod.mk.eta]
      split_ifs <;> simp_all
      all_goals omega
theorem run_unpairLoop (n : ℕ) : ∃ steps,
    (∀ m < steps, (run unpairLoop ⟨0, unaryConfig 5 n⟩ m).pc < unpairLoop.length) ∧
      run unpairLoop ⟨0, unaryConfig 5 n⟩ steps =
        ⟨unpairLoop.length, fun i => if i = 1 then (Nat.unpair n).1
          else if i = 2 then (Nat.unpair n).2 else 0⟩ := by
  obtain ⟨steps, hin, hex⟩ := run_loop n n (Nat.le_refl _)
  have hz : loopState n n 0 = 0 := by simp [loopState]
  refine ⟨steps + 1, fun m hm => ?_, ?_⟩
  · rcases (show m < steps ∨ m = steps by omega) with h | rfl
    · exact hin m h
    · rw [hex, length_unpairLoop]
      exact show 0 < unpairBody.length + 2 by omega
  · rw [run_add, hex, run_one,
      step_dec_zero (P := unpairLoop) (p := 0) (a := 1) (b := unpairBody.length + 2) rfl hz,
      length_unpairLoop]
    refine congrArg _ (funext fun i => ?_)
    simp only [loopState, Nat.iterate_pairNext]
    split_ifs <;> simp_all
def leftMachine : Program 6 := seq unpairLoop (seq (move 1 0) (clear 2))
def rightMachine : Program 6 := seq unpairLoop (seq (move 2 0) (clear 1))
theorem cleanPartComputesUnary_leftMachine :
    CleanPartComputesUnary leftMachine fun n => Part.some (Nat.unpair n).1 := by
  intro n
  refine ⟨fun y hy => ?_, fun _ => trivial⟩
  obtain rfl : y = (Nat.unpair n).1 := by simpa using hy
  obtain ⟨s1, h1in, h1ex⟩ := run_unpairLoop n
  obtain ⟨s2, h2in, h2ex⟩ := ((realises_move (show (1 : Fin 6) ≠ 0 by decide)).seq
    (realises_clear 2)) (fun i => if i = 1 then (Nat.unpair n).1
      else if i = 2 then (Nat.unpair n).2 else 0)
  refine ⟨s1 + s2, join_exit h1in h1ex h2in ?_⟩
  rw [h2ex]
  refine congrArg _ (funext fun i => ?_)
  simp only [unaryConfig, Function.update_apply, Fin.reduceEq, ite_true, ite_false]
  split_ifs <;> simp_all
theorem cleanPartComputesUnary_rightMachine :
    CleanPartComputesUnary rightMachine fun n => Part.some (Nat.unpair n).2 := by
  intro n
  refine ⟨fun y hy => ?_, fun _ => trivial⟩
  obtain rfl : y = (Nat.unpair n).2 := by simpa using hy
  obtain ⟨s1, h1in, h1ex⟩ := run_unpairLoop n
  obtain ⟨s2, h2in, h2ex⟩ := ((realises_move (show (2 : Fin 6) ≠ 0 by decide)).seq
    (realises_clear 1)) (fun i => if i = 1 then (Nat.unpair n).1
      else if i = 2 then (Nat.unpair n).2 else 0)
  refine ⟨s1 + s2, join_exit h1in h1ex h2in ?_⟩
  rw [h2ex]
  refine congrArg _ (funext fun i => ?_)
  simp only [unaryConfig, Function.update_apply, Fin.reduceEq, ite_true, ite_false]
  split_ifs <;> simp_all
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.RegisterMachinePair
section
namespace Hilbert10
namespace RegisterMachine
def measure : Program 9 :=
  seq (compare 3 0 6 7 8)
    (seq (move 6 5) (seq (move 7 5)
      (seq (compare 4 1 6 7 8) (seq (move 6 5) (move 7 5)))))
theorem realises_measure : Realises measure fun regs i =>
    if i = 5 then regs 5 + ((regs 0 - regs 3) + (regs 3 - regs 0))
        + ((regs 1 - regs 4) + (regs 4 - regs 1))
      else if i = 6 then 0 else if i = 7 then 0 else if i = 8 then 0 else regs i := by
  refine (((realises_compare (a := 3) (b := 0) (lo := 6) (hi := 7) (tmp := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).seq
      ((realises_move (show (6 : Fin 9) ≠ 5 by decide)).seq
        ((realises_move (show (7 : Fin 9) ≠ 5 by decide)).seq
          ((realises_compare (a := 4) (b := 1) (lo := 6) (hi := 7) (tmp := 8)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).seq
              ((realises_move (show (6 : Fin 9) ≠ 5 by decide)).seq
                (realises_move (show (7 : Fin 9) ≠ 5 by decide))))))).congr fun regs => ?_)
  funext i
  fin_cases i <;> simp
  all_goals omega
def pairAdvanceIdx (i : Fin 5) : Fin 9 :=
  if i = 0 then 3 else if i = 1 then 4 else if i = 2 then 6 else if i = 3 then 7 else 8
def pairAdvance : Program 9 := renameRegs pairAdvanceIdx pairNextMachine
theorem realises_pairAdvance : Realises pairAdvance fun regs i =>
    if i = 3 then (Nat.pairNext (regs 3, regs 4)).1
    else if i = 4 then (Nat.pairNext (regs 3, regs 4)).2
    else if i = 6 then 0 else if i = 7 then 0 else if i = 8 then 0 else regs i := by
  refine realises_pairNextMachine.renameRegs
    (show Function.Injective pairAdvanceIdx by decide) ?_ ?_
  · intro regs i
    fin_cases i <;> simp [pairAdvanceIdx]
  · intro regs r hr
    have h3 : r ≠ 3 := by simpa [pairAdvanceIdx] using hr 0
    have h4 : r ≠ 4 := by simpa [pairAdvanceIdx] using hr 1
    have h6 : r ≠ 6 := by simpa [pairAdvanceIdx] using hr 2
    have h7 : r ≠ 7 := by simpa [pairAdvanceIdx] using hr 3
    have h8 : r ≠ 8 := by simpa [pairAdvanceIdx] using hr 4
    simp [h3, h4, h6, h7, h8]
theorem measure_eq_zero_iff (regs : Fin 9 → ℕ) :
    ((regs 0 - regs 3) + (regs 3 - regs 0)) + ((regs 1 - regs 4) + (regs 4 - regs 1)) = 0 ↔
      (regs 3, regs 4) = (regs 0, regs 1) := by
  rw [Prod.mk.injEq]
  omega
def pairState (a b q : ℕ) : Fin 9 → ℕ :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then q
    else if i = 3 then (Nat.pairNext^[q] (0, 0)).1
    else if i = 4 then (Nat.pairNext^[q] (0, 0)).2 else 0
private def pairPre : Program 9 :=
  measure ++ [Instr.dec 5 (measure.length + 1) (measure.length + pairAdvance.length + 3),
              Instr.dec 5 (measure.length + 1) (measure.length + 2)]
def pairLoop : Program 9 := pairPre ++ shiftJumps pairPre.length pairAdvance ++ [Instr.inc 2 0]
private theorem length_pairPre : pairPre.length = measure.length + 2 := by simp [pairPre]
theorem length_pairLoop : pairLoop.length = measure.length + pairAdvance.length + 3 := by
  simp [pairLoop, pairPre]
  omega
private theorem getElem?_test : pairLoop[measure.length]? =
    some (Instr.dec 5 (measure.length + 1) (measure.length + pairAdvance.length + 3)) := by
  rw [pairLoop, List.getElem?_append_left (by simp [length_pairPre]; omega),
    List.getElem?_append_left (by rw [length_pairPre]; omega), pairPre,
    List.getElem?_append_right (Nat.le_refl _)]
  simp
private theorem getElem?_drain : pairLoop[measure.length + 1]? =
    some (Instr.dec 5 (measure.length + 1) (measure.length + 2)) := by
  rw [pairLoop, List.getElem?_append_left (by simp [length_pairPre]; omega),
    List.getElem?_append_left (by rw [length_pairPre]; omega), pairPre,
    List.getElem?_append_right (by simp)]
  simp
private theorem getElem?_inc :
    pairLoop[measure.length + pairAdvance.length + 2]? = some (Instr.inc 2 0) := by
  rw [pairLoop, List.getElem?_append_right (by simp [length_pairPre]; omega)]
  simp only [List.length_append, length_pairPre, length_shiftJumps]
  rw [show measure.length + pairAdvance.length + 2 -
    (measure.length + 2 + pairAdvance.length) = 0 by omega]
  rfl
private theorem pairLoop_eq :
    pairLoop = measure ++ ([Instr.dec 5 (measure.length + 1)
        (measure.length + pairAdvance.length + 3),
      Instr.dec 5 (measure.length + 1) (measure.length + 2)]
      ++ shiftJumps pairPre.length pairAdvance ++ [Instr.inc 2 0]) := by
  simp [pairLoop, pairPre]
private theorem run_measure_seg {R : Fin 9 → ℕ} {n : ℕ}
    (hin : ∀ m < n, (run measure ⟨0, R⟩ m).pc < measure.length) (m : ℕ) (hm : m ≤ n) :
    run pairLoop ⟨0, R⟩ m = run measure ⟨0, R⟩ m := by
  rw [pairLoop_eq, run_append_of_lt (fun j hj => hin j (by omega))]
private theorem run_measure_header (a b q : ℕ) :
    ∃ nm, (∀ m < nm, (run pairLoop ⟨0, pairState a b q⟩ m).pc < pairLoop.length) ∧
      run pairLoop ⟨0, pairState a b q⟩ nm = ⟨measure.length, fun i =>
        if i = 5 then ((a - (Nat.pairNext^[q] (0, 0)).1) + ((Nat.pairNext^[q] (0, 0)).1 - a))
          + ((b - (Nat.pairNext^[q] (0, 0)).2) + ((Nat.pairNext^[q] (0, 0)).2 - b))
        else pairState a b q i⟩ := by
  obtain ⟨nm, hmin, hmex⟩ := realises_measure (pairState a b q)
  refine ⟨nm, fun m hm => ?_, ?_⟩
  · rw [run_measure_seg hmin m (Nat.le_of_lt hm), length_pairLoop]
    have := hmin m hm
    omega
  · rw [run_measure_seg hmin nm (Nat.le_refl _), hmex]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [pairState]
private theorem run_turn_eq (a b q : ℕ) (hcand : Nat.pairNext^[q] (0, 0) = (a, b)) :
    ∃ n, (∀ m < n, (run pairLoop ⟨0, pairState a b q⟩ m).pc < pairLoop.length) ∧
      run pairLoop ⟨0, pairState a b q⟩ n = ⟨pairLoop.length, pairState a b q⟩ := by
  obtain ⟨nm, h1in, h1ex⟩ := run_measure_header a b q
  have hfix : (fun i : Fin 9 =>
      if i = 5 then ((a - (Nat.pairNext^[q] (0, 0)).1) + ((Nat.pairNext^[q] (0, 0)).1 - a))
        + ((b - (Nat.pairNext^[q] (0, 0)).2) + ((Nat.pairNext^[q] (0, 0)).2 - b))
      else pairState a b q i) = pairState a b q := by
    funext i
    rw [hcand]
    by_cases h : i = 5
    · subst h; simp [pairState]
    · rw [if_neg h]
  rw [hfix] at h1ex
  have hzero : pairState a b q 5 = 0 := by simp [pairState]
  have h2ex : run pairLoop ⟨measure.length, pairState a b q⟩ 1 =
      ⟨pairLoop.length, pairState a b q⟩ := by
    rw [run_one, step_dec_zero getElem?_test hzero, length_pairLoop]
  exact ⟨nm + 1, run_segment_trans h1in h1ex (fun m hm => by
    rw [show m = 0 by omega, run_zero, length_pairLoop]
    exact show measure.length < measure.length + pairAdvance.length + 3 by omega) h2ex⟩
private theorem run_advance_seg {R : Fin 9 → ℕ} {n : ℕ}
    (hin : ∀ m < n, (run pairAdvance ⟨0, R⟩ m).pc < pairAdvance.length) (m : ℕ) (hm : m ≤ n) :
    run pairLoop ⟨0 + pairPre.length, R⟩ m =
      ⟨(run pairAdvance ⟨0, R⟩ m).pc + pairPre.length, (run pairAdvance ⟨0, R⟩ m).regs⟩ :=
  run_middle (A := pairPre) (C := [Instr.inc 2 0]) hin m hm
private theorem run_turn_ne (a b q : ℕ) (hne : Nat.pairNext^[q] (0, 0) ≠ (a, b)) :
    ∃ n, (∀ m < n, (run pairLoop ⟨0, pairState a b q⟩ m).pc < pairLoop.length) ∧
      run pairLoop ⟨0, pairState a b q⟩ n = ⟨0, pairState a b (q + 1)⟩ := by
  obtain ⟨nm, h1in, h1ex⟩ := run_measure_header a b q
  have hLp : pairLoop.length = measure.length + pairAdvance.length + 3 := length_pairLoop
  have hpre : (0 : ℕ) + pairPre.length = measure.length + 2 := by
    rw [Nat.zero_add, length_pairPre]
  set Rm : Fin 9 → ℕ := fun i =>
    if i = 5 then ((a - (Nat.pairNext^[q] (0, 0)).1) + ((Nat.pairNext^[q] (0, 0)).1 - a))
      + ((b - (Nat.pairNext^[q] (0, 0)).2) + ((Nat.pairNext^[q] (0, 0)).2 - b))
    else pairState a b q i with hRm
  have hd : Rm 5 ≠ 0 := by
    simp only [hRm, if_pos rfl]
    intro h0
    exact hne (Prod.ext_iff.mpr ⟨by omega, by omega⟩)
  have h2ex : run pairLoop ⟨measure.length, Rm⟩ 1 =
      ⟨measure.length + 1, Function.update Rm 5 (Rm 5 - 1)⟩ := by
    rw [run_one, step_dec_pos getElem?_test hd]
  have h3ex : run pairLoop ⟨measure.length + 1, Function.update Rm 5 (Rm 5 - 1)⟩ (Rm 5) =
      ⟨measure.length + 2, Function.update Rm 5 0⟩ := by
    have h := run_drain getElem?_drain (Function.update Rm 5 (Rm 5 - 1))
    rw [Function.update_self, Function.update_idem] at h
    rw [show Rm 5 = Rm 5 - 1 + 1 by omega]
    exact h
  obtain ⟨na, hain, haex⟩ := realises_pairAdvance (Function.update Rm 5 0)
  set Ra : Fin 9 → ℕ := fun i =>
    if i = 3 then (Nat.pairNext (Function.update Rm 5 0 3, Function.update Rm 5 0 4)).1
    else if i = 4 then (Nat.pairNext (Function.update Rm 5 0 3, Function.update Rm 5 0 4)).2
    else if i = 6 then 0 else if i = 7 then 0 else if i = 8 then 0
    else Function.update Rm 5 0 i with hRa
  have h4ex : run pairLoop ⟨measure.length + 2, Function.update Rm 5 0⟩ na =
      ⟨pairAdvance.length + pairPre.length, Ra⟩ := by
    rw [← hpre, run_advance_seg hain na (Nat.le_refl _), haex]
  have h5ex : run pairLoop ⟨pairAdvance.length + pairPre.length, Ra⟩ 1 =
      ⟨0, pairState a b (q + 1)⟩ := by
    rw [show pairAdvance.length + pairPre.length = measure.length + pairAdvance.length + 2 by
      rw [length_pairPre]; omega, run_one, step_inc getElem?_inc]
    have hiter : Nat.pairNext^[q + 1] (0, 0) = Nat.pairNext (Nat.pairNext^[q] (0, 0)) :=
      Function.iterate_succ_apply' _ _ _
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;>
      simp [hRa, hRm, pairState, hiter, Function.update_apply, Prod.mk.eta]
  have i2 : ∀ m < 1, (run pairLoop ⟨measure.length, Rm⟩ m).pc < pairLoop.length := by
    intro m hm
    rw [show m = 0 by omega, run_zero, hLp]
    exact show measure.length < measure.length + pairAdvance.length + 3 by omega
  have i3 : ∀ m < Rm 5, (run pairLoop ⟨measure.length + 1,
      Function.update Rm 5 (Rm 5 - 1)⟩ m).pc < pairLoop.length := by
    intro m hm
    rw [run_drain_partial getElem?_drain (Function.update Rm 5 (Rm 5 - 1)) m
      (by rw [Function.update_self]; omega), hLp]
    exact show measure.length + 1 < measure.length + pairAdvance.length + 3 by omega
  have i4 : ∀ m < na, (run pairLoop ⟨measure.length + 2, Function.update Rm 5 0⟩ m).pc <
      pairLoop.length := by
    intro m hm
    rw [← hpre, run_advance_seg hain m (Nat.le_of_lt hm), hLp, length_pairPre]
    have := hain m hm
    exact show (run pairAdvance ⟨0, Function.update Rm 5 0⟩ m).pc + (measure.length + 2) <
      measure.length + pairAdvance.length + 3 by omega
  have i5 : ∀ m < 1, (run pairLoop ⟨pairAdvance.length + pairPre.length, Ra⟩ m).pc <
      pairLoop.length := by
    intro m hm
    rw [show m = 0 by omega, run_zero, hLp, length_pairPre]
    exact show pairAdvance.length + (measure.length + 2) <
      measure.length + pairAdvance.length + 3 by omega
  obtain ⟨j2in, j2ex⟩ := run_segment_trans i4 h4ex i5 h5ex
  obtain ⟨j3in, j3ex⟩ := run_segment_trans i3 h3ex j2in j2ex
  obtain ⟨j4in, j4ex⟩ := run_segment_trans i2 h2ex j3in j3ex
  exact ⟨nm + (1 + (Rm 5 + (na + 1))), run_segment_trans h1in h1ex j4in j4ex⟩
private theorem run_loop_to (a b : ℕ) : ∀ q ≤ Nat.pair a b, ∃ n,
    (∀ m < n, (run pairLoop ⟨0, pairState a b 0⟩ m).pc < pairLoop.length) ∧
      run pairLoop ⟨0, pairState a b 0⟩ n = ⟨0, pairState a b q⟩ := by
  intro q
  induction q with
  | zero => intro _; exact ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m), rfl⟩
  | succ q ih =>
    intro hq
    obtain ⟨n, hin, hex⟩ := ih (by omega)
    obtain ⟨nt, htin, htex⟩ := run_turn_ne a b q (Nat.iterate_pairNext_ne_of_lt (by omega))
    exact ⟨n + nt, run_segment_trans hin hex htin htex⟩
theorem run_pairLoop (a b : ℕ) : ∃ n,
    (∀ m < n, (run pairLoop ⟨0, pairState a b 0⟩ m).pc < pairLoop.length) ∧
      run pairLoop ⟨0, pairState a b 0⟩ n =
        ⟨pairLoop.length, pairState a b (Nat.pair a b)⟩ := by
  obtain ⟨n, hin, hex⟩ := run_loop_to a b (Nat.pair a b) (Nat.le_refl _)
  obtain ⟨nt, htin, htex⟩ := run_turn_eq a b (Nat.pair a b) (Nat.iterate_pairNext_pair a b)
  exact ⟨n + nt, run_segment_trans hin hex htin htex⟩
def pairPrologue : Program 9 :=
  seq (clear 2) (seq (clear 3) (seq (clear 4) (seq (clear 5) (seq (clear 6)
    (seq (clear 7) (clear 8))))))
def pairEpilogue : Program 9 := seq (clear 3) (clear 4)
def pairMachine : Program 9 := seq pairPrologue (seq pairLoop pairEpilogue)
theorem realises_pairPrologue : Realises pairPrologue fun regs i =>
    if i = 0 then regs 0 else if i = 1 then regs 1 else 0 := by
  refine (((realises_clear 2).seq ((realises_clear 3).seq ((realises_clear 4).seq
    ((realises_clear 5).seq ((realises_clear 6).seq
      ((realises_clear 7).seq (realises_clear 8))))))).congr fun regs => ?_)
  funext i
  fin_cases i <;> simp
theorem realises_pairEpilogue : Realises pairEpilogue fun regs i =>
    if i = 3 then 0 else if i = 4 then 0 else regs i := by
  refine (((realises_clear 3).seq (realises_clear 4)).congr fun regs => ?_)
  funext i
  fin_cases i <;> simp
theorem realises_pairMachine : Realises pairMachine fun regs i =>
    if i = 0 then regs 0 else if i = 1 then regs 1
    else if i = 2 then Nat.pair (regs 0) (regs 1) else 0 := by
  intro regs
  obtain ⟨n0, h0in, h0ex⟩ := realises_pairPrologue regs
  have h0ex' : run pairPrologue ⟨0, regs⟩ n0 =
      ⟨pairPrologue.length, pairState (regs 0) (regs 1) 0⟩ := by
    rw [h0ex]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [pairState]
  obtain ⟨n1, h1in, h1ex⟩ := run_pairLoop (regs 0) (regs 1)
  obtain ⟨n2, h2in, h2ex⟩ :=
    realises_pairEpilogue (pairState (regs 0) (regs 1) (Nat.pair (regs 0) (regs 1)))
  have h2ex' : run pairEpilogue
      ⟨0, pairState (regs 0) (regs 1) (Nat.pair (regs 0) (regs 1))⟩ n2 =
      ⟨pairEpilogue.length, fun i => if i = 0 then regs 0 else if i = 1 then regs 1
        else if i = 2 then Nat.pair (regs 0) (regs 1) else 0⟩ := by
    rw [h2ex]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [pairState]
  obtain ⟨jin, jex⟩ := join_exit h1in h1ex h2in h2ex'
  exact ⟨n0 + (n1 + n2), join_exit h0in h0ex' jin jex⟩
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.CodePair
section
namespace Hilbert10
namespace RegisterMachine
theorem mem_eval_pair {f g : ℕ →. ℕ} {n y : ℕ} :
    y ∈ (Nat.pair <$> f n <*> g n) ↔ ∃ a ∈ f n, ∃ b ∈ g n, y = Nat.pair a b := by
  simp only [Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
theorem mem_eval_code_pair {cf cg : Nat.Partrec.Code} {n y : ℕ} :
    y ∈ (Nat.Partrec.Code.pair cf cg).eval n ↔
      ∃ a ∈ cf.eval n, ∃ b ∈ cg.eval n, y = Nat.pair a b :=
  mem_eval_pair
variable (k k' : ℕ)
def embedF (i : Fin (k + 1)) : Fin (k + k' + 13) := ⟨11 + i.val, by omega⟩
def embedG (j : Fin (k' + 1)) : Fin (k + k' + 13) := ⟨12 + k + j.val, by omega⟩
def embedP (i : Fin 9) : Fin (k + k' + 13) := ⟨1 + i.val, by omega⟩
variable {k k'}
@[simp] theorem embedF_val (i : Fin (k + 1)) : (embedF k k' i).val = 11 + i.val := rfl
@[simp] theorem embedG_val (j : Fin (k' + 1)) : (embedG k k' j).val = 12 + k + j.val := rfl
@[simp] theorem embedP_val (i : Fin 9) : (embedP k k' i).val = 1 + i.val := rfl
def ten : Fin (k + k' + 13) := ⟨10, by omega⟩
theorem embedF_injective : Function.Injective (embedF k k') := by
  intro i j h
  exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem embedG_injective : Function.Injective (embedG k k') := by
  intro i j h
  exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem embedP_injective : Function.Injective (embedP k k') := by
  intro i j h
  exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem zero_ne_embedF (i : Fin (k + 1)) : (0 : Fin (k + k' + 13)) ≠ embedF k k' i := by
  intro h; have := congrArg Fin.val h; simp at this; omega
theorem zero_ne_embedG (j : Fin (k' + 1)) : (0 : Fin (k + k' + 13)) ≠ embedG k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
theorem ten_ne_embedF (i : Fin (k + 1)) : (ten : Fin (k + k' + 13)) ≠ embedF k k' i := by
  intro h; have := congrArg Fin.val h; simp [ten] at this; omega
theorem ten_ne_embedG (j : Fin (k' + 1)) :
    (ten : Fin (k + k' + 13)) ≠ embedG k k' j := by
  intro h; have := congrArg Fin.val h; simp [ten] at this; omega
theorem embedF_ne_embedG (i : Fin (k + 1)) (j : Fin (k' + 1)) :
    embedF k k' i ≠ embedG k k' j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega
theorem embedP_ne_embedF (i : Fin 9) (j : Fin (k + 1)) : embedP k k' i ≠ embedF k k' j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega
theorem embedP_ne_embedG (i : Fin 9) (j : Fin (k' + 1)) : embedP k k' i ≠ embedG k k' j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega
theorem embedP_ne_zero (i : Fin 9) : embedP k k' i ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this
theorem embedP_ne_ten (i : Fin 9) : embedP k k' i ≠ (ten : Fin (k + k' + 13)) := by
  intro h
  have := congrArg Fin.val h
  simp [ten] at this
  omega
theorem layout_cases (r : Fin (k + k' + 13)) :
    r = 0 ∨ (∃ i, r = embedP k k' i) ∨ r = ten ∨
      (∃ i, r = embedF k k' i) ∨ ∃ j, r = embedG k k' j := by
  have hr := r.isLt
  rcases (show r.val = 0 ∨ (1 ≤ r.val ∧ r.val ≤ 9) ∨ r.val = 10 ∨
      (11 ≤ r.val ∧ r.val ≤ 11 + k) ∨ 12 + k ≤ r.val by omega) with h | h | h | h | h
  · exact Or.inl (Fin.ext (by simpa using h))
  · exact Or.inr (Or.inl ⟨⟨r.val - 1, by omega⟩, Fin.ext (by simp [embedP]; omega)⟩)
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simpa [ten] using h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 11, by omega⟩, Fin.ext (by simp [embedF]; omega)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨r.val - 12 - k, by omega⟩, Fin.ext (by simp [embedG]; omega)⟩)))
variable (P : Program (k + 1)) (Q : Program (k' + 1))
def seedF : Program (k + k' + 13) := copy 0 (embedF k k' 0) ten
def saveFSeedG : Program (k + k' + 13) :=
  seq (move (embedF k k' 0) (embedP k k' 0)) (copy 0 (embedG k k' 0) ten)
def saveGPair : Program (k + k' + 13) :=
  seq (move (embedG k k' 0) (embedP k k' 1)) (renameRegs (embedP k k') pairMachine)
def finishPair : Program (k + k' + 13) :=
  seq (clear (embedP k k' 0))
    (seq (clear (embedP k k' 1)) (seq (clear 0) (move (embedP k k' 2) 0)))
def saveGFinish : Program (k + k' + 13) :=
  seq (saveGPair (k := k) (k' := k')) (finishPair (k := k) (k' := k'))
def pairController : Program (k + k' + 13) :=
  seq (seedF (k := k) (k' := k'))
    (seq (renameRegs (embedF k k') P)
      (seq (saveFSeedG (k := k) (k' := k'))
        (seq (renameRegs (embedG k k') Q) (saveGFinish (k := k) (k' := k')))))
theorem zero_ne_ten : (0 : Fin (k + k' + 13)) ≠ ten := by
  intro h; have := congrArg Fin.val h; simp [ten] at this
def state1 (n : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedF k k' 0 then n else 0
def state2 (n a : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedF k k' 0 then a else 0
def state3 (n a : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedP k k' 0 then a
    else if r = embedG k k' 0 then n else 0
def state4 (n a b : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedP k k' 0 then a
    else if r = embedG k k' 0 then b else 0
theorem run_seedF (n : ℕ) :
    ∃ N, (∀ m < N, (run (seedF (k := k) (k' := k')) ⟨0, unaryConfig (k + k' + 12) n⟩ m).pc <
        (seedF (k := k) (k' := k')).length) ∧
      run (seedF (k := k) (k' := k')) ⟨0, unaryConfig (k + k' + 12) n⟩ N =
        ⟨(seedF (k := k) (k' := k')).length, state1 n⟩ := by
  rw [seedF]
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := (0 : Fin (k + k' + 13))) (s := embedF k k' 0) (t := ten)
      (zero_ne_embedF 0) zero_ne_ten (Ne.symm (ten_ne_embedF 0)) (unaryConfig (k + k' + 12) n)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  refine congrArg _ (funext fun r => ?_)
  simp only [state1, unaryConfig, Function.update_apply]
  by_cases h1 : r = embedF k k' 0
  · subst h1; simp [(zero_ne_embedF 0).symm]
  · by_cases h2 : r = ten
    · subst h2; simp [h1, zero_ne_ten.symm]
    · simp [h1, h2]
theorem entry_ne (k k' : ℕ) :
    embedF k k' 0 ≠ 0 ∧ embedG k k' 0 ≠ 0 ∧ embedP k k' 0 ≠ 0 ∧ embedP k k' 1 ≠ 0 ∧
      embedP k k' 2 ≠ 0 ∧ (ten : Fin (k + k' + 13)) ≠ 0 ∧
      embedF k k' 0 ≠ embedG k k' 0 ∧ embedF k k' 0 ≠ embedP k k' 0 ∧
      embedF k k' 0 ≠ embedP k k' 1 ∧ embedF k k' 0 ≠ ten ∧
      embedG k k' 0 ≠ embedP k k' 0 ∧ embedG k k' 0 ≠ embedP k k' 1 ∧
      embedG k k' 0 ≠ ten ∧ embedP k k' 0 ≠ ten ∧ embedP k k' 1 ≠ ten ∧
      embedP k k' 0 ≠ embedP k k' 1 :=
  ⟨(zero_ne_embedF 0).symm, (zero_ne_embedG 0).symm, embedP_ne_zero 0, embedP_ne_zero 1,
    embedP_ne_zero 2, zero_ne_ten.symm, embedF_ne_embedG 0 0, (embedP_ne_embedF 0 0).symm,
    (embedP_ne_embedF 1 0).symm, (ten_ne_embedF 0).symm, (embedP_ne_embedG 0 0).symm,
    (embedP_ne_embedG 1 0).symm, (ten_ne_embedG 0).symm, embedP_ne_ten 0, embedP_ne_ten 1,
    fun h => absurd (embedP_injective h) (by decide)⟩
theorem run_saveFSeedG (n a : ℕ) :
    ∃ N, (∀ m < N, (run (saveFSeedG (k := k) (k' := k')) ⟨0, state2 n a⟩ m).pc <
        (saveFSeedG (k := k) (k' := k')).length) ∧
      run (saveFSeedG (k := k) (k' := k')) ⟨0, state2 n a⟩ N =
        ⟨(saveFSeedG (k := k) (k' := k')).length, state3 n a⟩ := by
  obtain ⟨f0, g0, p0, p1, p2, t0, fg, fp0, fp1, ft, gp0, gp1, gt, p0t, p1t, p01⟩ := entry_ne k k'
  have f0' := f0.symm; have g0' := g0.symm; have p0' := p0.symm; have p1' := p1.symm
  have p2' := p2.symm; have t0' := t0.symm; have fg' := fg.symm; have fp0' := fp0.symm
  have fp1' := fp1.symm; have ft' := ft.symm; have gp0' := gp0.symm; have gp1' := gp1.symm
  have gt' := gt.symm; have p0t' := p0t.symm; have p1t' := p1t.symm; have p01' := p01.symm
  rw [saveFSeedG]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move (Ne.symm (embedP_ne_embedF 0 0))).seq
      (realises_copy (r := (0 : Fin (k + k' + 13))) (s := embedG k k' 0) (t := ten)
        (zero_ne_embedG 0) zero_ne_ten (Ne.symm (ten_ne_embedG 0)))) (state2 n a)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  refine congrArg _ (funext fun r => ?_)
  simp only [state2, state3]
  by_cases h1 : r = embedG k k' 0
  · subst h1
    simp_all
  · by_cases h2 : r = ten
    · subst h2
      simp_all
    · by_cases h3 : r = embedF k k' 0
      · subst h3
        simp_all
      · by_cases h4 : r = embedP k k' 0
        · subst h4
          simp_all
        · simp_all
theorem callState_state1 (n a : ℕ) :
    callState (embedF k k') (state1 (k := k) (k' := k') n) a = state2 n a := by
  classical
  funext r
  by_cases hrng : ∃ i, r = embedF k k' i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply embedF_injective]
    simp only [state2, if_neg (Ne.symm (zero_ne_embedF i))]
    by_cases hi : i = 0
    · subst hi; simp
    · rw [if_neg fun h => hi (embedF_injective h), unaryConfig_of_ne hi]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp only [state1, state2, if_neg (hrng 0)]
theorem callState_state3 (n a b : ℕ) :
    callState (embedG k k') (state3 (k := k) (k' := k') n a) b = state4 n a b := by
  classical
  funext r
  by_cases hrng : ∃ j, r = embedG k k' j
  · obtain ⟨j, rfl⟩ := hrng
    rw [callState_apply embedG_injective]
    simp only [state4, if_neg (Ne.symm (zero_ne_embedG j)),
      if_neg (embedP_ne_embedG 0 j).symm]
    by_cases hj : j = 0
    · subst hj; simp
    · rw [if_neg fun h => hj (embedG_injective h), unaryConfig_of_ne hj]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp only [state3, state4, if_neg (hrng 0)]
def state5 (n a b : ℕ) : Fin (k + k' + 13) → ℕ :=
  fun r => if r = 0 then n else if r = embedP k k' 0 then a
    else if r = embedP k k' 1 then b
    else if r = embedP k k' 2 then Nat.pair a b else 0
theorem run_saveGPair (n a b : ℕ) :
    ∃ N, (∀ m < N, (run (saveGPair (k := k) (k' := k')) ⟨0, state4 n a b⟩ m).pc <
        (saveGPair (k := k) (k' := k')).length) ∧
      run (saveGPair (k := k) (k' := k')) ⟨0, state4 n a b⟩ N =
        ⟨(saveGPair (k := k) (k' := k')).length, state5 n a b⟩ := by
  obtain ⟨f0, g0, p0, p1, p2, t0, fg, fp0, fp1, ft, gp0, gp1, gt, p0t, p1t, p01⟩ := entry_ne k k'
  have f0' := f0.symm; have g0' := g0.symm; have p0' := p0.symm; have p1' := p1.symm
  have p2' := p2.symm; have t0' := t0.symm; have fg' := fg.symm; have fp0' := fp0.symm
  have fp1' := fp1.symm; have ft' := ft.symm; have gp0' := gp0.symm; have gp1' := gp1.symm
  have gt' := gt.symm; have p0t' := p0t.symm; have p1t' := p1t.symm; have p01' := p01.symm
  have pz : ∀ i : Fin 9, embedP k k' i ≠ 0 := embedP_ne_zero
  have pz' : ∀ i : Fin 9, (0 : Fin (k + k' + 13)) ≠ embedP k k' i :=
    fun i => (embedP_ne_zero i).symm
  have pt : ∀ i : Fin 9, embedP k k' i ≠ ten := embedP_ne_ten
  have pt' : ∀ i : Fin 9, (ten : Fin (k + k' + 13)) ≠ embedP k k' i :=
    fun i => (embedP_ne_ten i).symm
  have pf : ∀ (i : Fin 9) (j : Fin (k + 1)), embedP k k' i ≠ embedF k k' j := embedP_ne_embedF
  have pf' : ∀ (j : Fin (k + 1)) (i : Fin 9), embedF k k' j ≠ embedP k k' i :=
    fun j i => (embedP_ne_embedF i j).symm
  have pg : ∀ (i : Fin 9) (j : Fin (k' + 1)), embedP k k' i ≠ embedG k k' j := embedP_ne_embedG
  have pg' : ∀ (j : Fin (k' + 1)) (i : Fin 9), embedG k k' j ≠ embedP k k' i :=
    fun j i => (embedP_ne_embedG i j).symm
  have fz : ∀ i : Fin (k + 1), embedF k k' i ≠ 0 := fun i => (zero_ne_embedF i).symm
  have gz : ∀ j : Fin (k' + 1), embedG k k' j ≠ 0 := fun j => (zero_ne_embedG j).symm
  have hblock : (fun i => if i = embedG k k' 0 then 0
      else if i = embedP k k' 1 then
        state4 (k := k) (k' := k') n a b (embedP k k' 1) +
          state4 (k := k) (k' := k') n a b (embedG k k' 0)
      else state4 (k := k) (k' := k') n a b i) ∘ embedP k k' =
      fun j => if j = 0 then a else if j = 1 then b else 0 := by
    funext j
    fin_cases j <;>
      simp_all [state4, embedP_injective.eq_iff, embedP_ne_zero, embedP_ne_embedG]
  rw [saveGPair]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move gp1).seq
      (realises_pairMachine.renameRegs_blockState embedP_injective)) (state4 n a b)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  dsimp only
  rcases layout_cases r with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [blockState_of_not_mem _ _ (fun i => (embedP_ne_zero i).symm)]
    simp_all [state4, state5]
  · rw [blockState_apply embedP_injective, hblock]
    simp only [state5]
    fin_cases i <;> simp_all [state4, embedP_injective.eq_iff]
  · rw [blockState_of_not_mem _ _ (fun i => (embedP_ne_ten i).symm)]
    simp_all [state4, state5]
  · rw [blockState_of_not_mem _ _ (fun j => (embedP_ne_embedF j i).symm)]
    simp_all [state4, state5]
  · rw [blockState_of_not_mem _ _ (fun i => (embedP_ne_embedG i j).symm)]
    simp_all [state4, state5, embedG_injective.eq_iff]
theorem run_finishPair (n a b : ℕ) :
    ∃ N, (∀ m < N, (run (finishPair (k := k) (k' := k')) ⟨0, state5 n a b⟩ m).pc <
        (finishPair (k := k) (k' := k')).length) ∧
      run (finishPair (k := k) (k' := k')) ⟨0, state5 n a b⟩ N =
        ⟨(finishPair (k := k) (k' := k')).length,
          unaryConfig (k + k' + 12) (Nat.pair a b)⟩ := by
  obtain ⟨f0, g0, p0, p1, p2, t0, fg, fp0, fp1, ft, gp0, gp1, gt, p0t, p1t, p01⟩ := entry_ne k k'
  have f0' := f0.symm; have g0' := g0.symm; have p0' := p0.symm; have p1' := p1.symm
  have p2' := p2.symm; have t0' := t0.symm; have p01' := p01.symm
  have pz : ∀ i : Fin 9, embedP k k' i ≠ 0 := embedP_ne_zero
  have pz' : ∀ i : Fin 9, (0 : Fin (k + k' + 13)) ≠ embedP k k' i :=
    fun i => (embedP_ne_zero i).symm
  have pt : ∀ i : Fin 9, embedP k k' i ≠ ten := embedP_ne_ten
  have pt' : ∀ i : Fin 9, (ten : Fin (k + k' + 13)) ≠ embedP k k' i :=
    fun i => (embedP_ne_ten i).symm
  have pf : ∀ (i : Fin 9) (j : Fin (k + 1)), embedP k k' i ≠ embedF k k' j := embedP_ne_embedF
  have pf' : ∀ (j : Fin (k + 1)) (i : Fin 9), embedF k k' j ≠ embedP k k' i :=
    fun j i => (embedP_ne_embedF i j).symm
  have pg : ∀ (i : Fin 9) (j : Fin (k' + 1)), embedP k k' i ≠ embedG k k' j := embedP_ne_embedG
  have pg' : ∀ (j : Fin (k' + 1)) (i : Fin 9), embedG k k' j ≠ embedP k k' i :=
    fun j i => (embedP_ne_embedG i j).symm
  have fz : ∀ i : Fin (k + 1), embedF k k' i ≠ 0 := fun i => (zero_ne_embedF i).symm
  have gz : ∀ j : Fin (k' + 1), embedG k k' j ≠ 0 := fun j => (zero_ne_embedG j).symm
  rw [finishPair]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_clear (embedP k k' 0)).seq
      ((realises_clear (embedP k k' 1)).seq
        ((realises_clear (0 : Fin (k + k' + 13))).seq (realises_move p2)))) (state5 n a b)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  dsimp only
  rcases layout_cases r with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · simp_all [state5, unaryConfig, embedP_injective.eq_iff]
  · simp only [Function.update_apply]
    fin_cases i <;>
      simp_all [state5, unaryConfig, embedP_injective.eq_iff]
  · simp_all [state5, unaryConfig]
  · simp_all [state5, unaryConfig]
  · simp_all [state5, unaryConfig]
theorem run_saveGFinish (n a b : ℕ) :
    ∃ N, (∀ m < N, (run (saveGFinish (k := k) (k' := k')) ⟨0, state4 n a b⟩ m).pc <
        (saveGFinish (k := k) (k' := k')).length) ∧
      run (saveGFinish (k := k) (k' := k')) ⟨0, state4 n a b⟩ N =
        ⟨(saveGFinish (k := k) (k' := k')).length,
          unaryConfig (k + k' + 12) (Nat.pair a b)⟩ := by
  obtain ⟨N1, h1in, h1ex⟩ := run_saveGPair (k := k) (k' := k') n a b
  obtain ⟨N2, h2in, h2ex⟩ := run_finishPair (k := k) (k' := k') n a b
  exact ⟨N1 + N2, join_exit h1in h1ex h2in h2ex⟩
theorem CleanPartComputesUnary.pair {P : Program (k + 1)} {Q : Program (k' + 1)}
    {f g : ℕ →. ℕ} (hf : CleanPartComputesUnary P f) (hg : CleanPartComputesUnary Q g) :
    CleanPartComputesUnary (pairController P Q) fun n => Nat.pair <$> f n <*> g n := by
  intro n
  have hxF : state1 (k := k) (k' := k') n (embedF k k' 0) = n := by
    simp [state1, (zero_ne_embedF 0).symm]
  have hcF : ∀ i, i ≠ 0 → state1 (k := k) (k' := k') n (embedF k k' i) = 0 := by
    intro i hi
    have hne : embedF k k' i ≠ embedF k k' 0 := fun h => hi (embedF_injective h)
    simp [state1, (zero_ne_embedF i).symm, hne]
  have hxG : ∀ a, state3 (k := k) (k' := k') n a (embedG k k' 0) = n := by
    intro a
    simp [state3, (zero_ne_embedG 0).symm, (embedP_ne_embedG 0 0).symm]
  have hcG : ∀ a j, j ≠ 0 → state3 (k := k) (k' := k') n a (embedG k k' j) = 0 := by
    intro a j hj
    have hne : embedG k k' j ≠ embedG k k' 0 := fun h => hj (embedG_injective h)
    simp [state3, (zero_ne_embedG j).symm, (embedP_ne_embedG 0 j).symm, hne]
  refine ⟨fun y hy => ?_, fun hh => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_eval_pair.mp hy
    obtain ⟨N1, i1, e1⟩ := run_seedF (k := k) (k' := k') n
    obtain ⟨N2, i2, e2⟩ := hf.call_exit embedF_injective hxF hcF ha
    rw [callState_state1] at e2
    obtain ⟨N3, i3, e3⟩ := run_saveFSeedG (k := k) (k' := k') n a
    obtain ⟨N4, i4, e4⟩ := hg.call_exit embedG_injective (hxG a) (hcG a) hb
    rw [callState_state3] at e4
    obtain ⟨N5, i5, e5⟩ := run_saveGFinish (k := k) (k' := k') n a b
    obtain ⟨j45, f45⟩ := join_exit i4 e4 i5 e5
    obtain ⟨j345, f345⟩ := join_exit i3 e3 j45 f45
    obtain ⟨j2345, f2345⟩ := join_exit i2 e2 j345 f345
    exact ⟨N1 + (N2 + (N3 + (N4 + N5))), join_exit i1 e1 j2345 f2345⟩
  ·
    obtain ⟨N1, i1, e1⟩ := run_seedF (k := k) (k' := k') n
    have h1 := (halts_append_of_exits i1 (by rw [e1])).mp hh
    rw [show (run (seedF (k := k) (k' := k')) ⟨0, unaryConfig (k + k' + 12) n⟩ N1).regs =
      state1 n from by rw [e1]] at h1
    have hdf := (hf.call_halts_iff embedF_injective hxF hcF).mp (halts_prefix_of_halts_append h1)
    obtain ⟨N2, i2, e2⟩ := hf.call_exit embedF_injective hxF hcF (Part.get_mem hdf)
    rw [callState_state1] at e2
    have h2 := (halts_append_of_exits i2 (by rw [e2])).mp h1
    rw [show (run (renameRegs (embedF k k') P) ⟨0, state1 n⟩ N2).regs =
      state2 n ((f n).get hdf) from by rw [e2]] at h2
    obtain ⟨N3, i3, e3⟩ := run_saveFSeedG (k := k) (k' := k') n ((f n).get hdf)
    have h3 := (halts_append_of_exits i3 (by rw [e3])).mp h2
    rw [show (run (saveFSeedG (k := k) (k' := k')) ⟨0, state2 n ((f n).get hdf)⟩ N3).regs =
      state3 n ((f n).get hdf) from by rw [e3]] at h3
    have hdg := (hg.call_halts_iff embedG_injective (hxG _) (hcG _)).mp
      (halts_prefix_of_halts_append h3)
    exact Part.dom_iff_mem.mpr ⟨Nat.pair ((f n).get hdf) ((g n).get hdg),
      mem_eval_pair.mpr ⟨_, Part.get_mem hdf, _, Part.get_mem hdg, rfl⟩⟩
theorem CleanPartComputesUnary.codePair {P : Program (k + 1)} {Q : Program (k' + 1)}
    {cf cg : Nat.Partrec.Code} (hf : CleanPartComputesUnary P cf.eval)
    (hg : CleanPartComputesUnary Q cg.eval) :
    CleanPartComputesUnary (pairController P Q) (Nat.Partrec.Code.pair cf cg).eval :=
  (hf.pair hg).congr fun n => Part.ext fun y => by rw [mem_eval_code_pair, mem_eval_pair]
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.CodePrec
section
namespace Hilbert10
namespace RegisterMachine
open Nat.Partrec (Code)
def precSem (f g : ℕ →. ℕ) (a : ℕ) : ℕ → Part ℕ
  | 0 => f a
  | k + 1 => precSem f g a k >>= fun acc => g (Nat.pair a (Nat.pair k acc))
@[simp] theorem precSem_zero (f g : ℕ →. ℕ) (a : ℕ) : precSem f g a 0 = f a := rfl
theorem precSem_succ (f g : ℕ →. ℕ) (a k : ℕ) :
    precSem f g a (k + 1) = precSem f g a k >>= fun acc => g (Nat.pair a (Nat.pair k acc)) :=
  rfl
theorem mem_precSem_succ {f g : ℕ →. ℕ} {a k y : ℕ} :
    y ∈ precSem f g a (k + 1) ↔
      ∃ acc ∈ precSem f g a k, y ∈ g (Nat.pair a (Nat.pair k acc)) := by
  rw [precSem_succ]
  exact Part.mem_bind_iff
theorem mem_precSem_base {f g : ℕ →. ℕ} {a n y : ℕ} (hy : y ∈ precSem f g a n) :
    ∃ acc, acc ∈ f a := by
  induction n generalizing y with
  | zero => exact ⟨y, hy⟩
  | succ n ih =>
    obtain ⟨mid, hmid, _⟩ := mem_precSem_succ.mp hy
    exact ih hmid
theorem eval_prec_eq (cf cg : Code) (a n : ℕ) :
    (Code.prec cf cg).eval (Nat.pair a n) = precSem cf.eval cg.eval a n := by
  induction n with
  | zero => rw [Code.eval_prec_zero, precSem_zero]
  | succ n ih => rw [Code.eval_prec_succ, ih, precSem_succ]
theorem eval_prec_unpair (cf cg : Code) (x : ℕ) :
    (Code.prec cf cg).eval x = precSem cf.eval cg.eval x.unpair.1 x.unpair.2 := by
  conv_lhs => rw [← Nat.pair_unpair x]
  exact eval_prec_eq cf cg _ _
theorem mem_precSem_step {f g : ℕ →. ℕ} {a k acc acc' : ℕ} (h : acc ∈ precSem f g a k)
    (h' : acc' ∈ g (Nat.pair a (Nat.pair k acc))) : acc' ∈ precSem f g a (k + 1) :=
  mem_precSem_succ.mpr ⟨acc, h, h'⟩
variable (k k')
 def rA : Fin (k + k' + 32) := ⟨1, by omega⟩
 def rK : Fin (k + k' + 32) := ⟨2, by omega⟩
 def rR : Fin (k + k' + 32) := ⟨3, by omega⟩
 def rAcc : Fin (k + k' + 32) := ⟨4, by omega⟩
 def rTmp : Fin (k + k' + 32) := ⟨5, by omega⟩
def embedPairA (i : Fin 9) : Fin (k + k' + 32) := ⟨6 + i.val, by omega⟩
def embedPairB (i : Fin 9) : Fin (k + k' + 32) := ⟨15 + i.val, by omega⟩
def embedUnpair (i : Fin 6) : Fin (k + k' + 32) := ⟨24 + i.val, by omega⟩
def embedBase (i : Fin (k + 1)) : Fin (k + k' + 32) := ⟨30 + i.val, by omega⟩
def embedStep (j : Fin (k' + 1)) : Fin (k + k' + 32) := ⟨31 + k + j.val, by omega⟩
variable {k k'}
@[simp] theorem rA_val : (rA k k').val = 1 := rfl
@[simp] theorem rK_val : (rK k k').val = 2 := rfl
@[simp] theorem rR_val : (rR k k').val = 3 := rfl
@[simp] theorem rAcc_val : (rAcc k k').val = 4 := rfl
@[simp] theorem rTmp_val : (rTmp k k').val = 5 := rfl
@[simp] theorem embedPairA_val (i : Fin 9) : (embedPairA k k' i).val = 6 + i.val := rfl
@[simp] theorem embedPairB_val (i : Fin 9) : (embedPairB k k' i).val = 15 + i.val := rfl
@[simp] theorem embedUnpair_val (i : Fin 6) : (embedUnpair k k' i).val = 24 + i.val := rfl
@[simp] theorem embedBase_val (i : Fin (k + 1)) : (embedBase k k' i).val = 30 + i.val := rfl
@[simp] theorem embedStep_val (j : Fin (k' + 1)) :
    (embedStep k k' j).val = 31 + k + j.val := rfl
theorem embedPairA_injective : Function.Injective (embedPairA k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem embedPairB_injective : Function.Injective (embedPairB k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem embedUnpair_injective : Function.Injective (embedUnpair k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem embedBase_injective : Function.Injective (embedBase k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem embedStep_injective : Function.Injective (embedStep k k') := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem precLayout_cases (r : Fin (k + k' + 32)) :
    r = 0 ∨ r = rA k k' ∨ r = rK k k' ∨ r = rR k k' ∨ r = rAcc k k' ∨ r = rTmp k k' ∨
      (∃ i, r = embedPairA k k' i) ∨ (∃ i, r = embedPairB k k' i) ∨
      (∃ i, r = embedUnpair k k' i) ∨ (∃ i, r = embedBase k k' i) ∨
      ∃ j, r = embedStep k k' j := by
  have hr := r.isLt
  rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨
      (6 ≤ r.val ∧ r.val ≤ 14) ∨ (15 ≤ r.val ∧ r.val ≤ 23) ∨ (24 ≤ r.val ∧ r.val ≤ 29) ∨
      (30 ≤ r.val ∧ r.val ≤ 30 + k) ∨ 31 + k ≤ r.val by omega)
    with h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (Fin.ext (by simpa using h))
  · exact Or.inr (Or.inl (Fin.ext (by simpa using h)))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 6, by omega⟩, Fin.ext (by simp; omega)⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 15, by omega⟩, Fin.ext (by simp; omega)⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 24, by omega⟩, Fin.ext (by simp; omega)⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 30, by omega⟩, Fin.ext (by simp; omega)⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨r.val - 31 - k, by omega⟩, Fin.ext (by simp; omega)⟩)))))))))
@[local simp] theorem precFixed_ne :
    (0 : Fin (k + k' + 32)) ≠ rA k k' ∧ (0 : Fin (k + k' + 32)) ≠ rK k k' ∧
    (0 : Fin (k + k' + 32)) ≠ rR k k' ∧ (0 : Fin (k + k' + 32)) ≠ rAcc k k' ∧
    (0 : Fin (k + k' + 32)) ≠ rTmp k k' ∧ rA k k' ≠ rK k k' ∧ rA k k' ≠ rR k k' ∧
    rA k k' ≠ rAcc k k' ∧ rA k k' ≠ rTmp k k' ∧ rK k k' ≠ rR k k' ∧ rK k k' ≠ rAcc k k' ∧
    rK k k' ≠ rTmp k k' ∧ rR k k' ≠ rAcc k k' ∧ rR k k' ≠ rTmp k k' ∧ rAcc k k' ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this)
@[local simp] theorem embedPairA_ne_fixed (i : Fin 9) :
    embedPairA k k' i ≠ 0 ∧ embedPairA k k' i ≠ rA k k' ∧ embedPairA k k' i ≠ rK k k' ∧
    embedPairA k k' i ≠ rR k k' ∧ embedPairA k k' i ≠ rAcc k k' ∧
    embedPairA k k' i ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)
@[local simp] theorem embedPairB_ne_fixed (i : Fin 9) :
    embedPairB k k' i ≠ 0 ∧ embedPairB k k' i ≠ rA k k' ∧ embedPairB k k' i ≠ rK k k' ∧
    embedPairB k k' i ≠ rR k k' ∧ embedPairB k k' i ≠ rAcc k k' ∧
    embedPairB k k' i ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)
@[local simp] theorem embedUnpair_ne_fixed (i : Fin 6) :
    embedUnpair k k' i ≠ 0 ∧ embedUnpair k k' i ≠ rA k k' ∧ embedUnpair k k' i ≠ rK k k' ∧
    embedUnpair k k' i ≠ rR k k' ∧ embedUnpair k k' i ≠ rAcc k k' ∧
    embedUnpair k k' i ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)
@[local simp] theorem embedBase_ne_fixed (i : Fin (k + 1)) :
    embedBase k k' i ≠ 0 ∧ embedBase k k' i ≠ rA k k' ∧ embedBase k k' i ≠ rK k k' ∧
    embedBase k k' i ≠ rR k k' ∧ embedBase k k' i ≠ rAcc k k' ∧
    embedBase k k' i ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)
@[local simp] theorem embedStep_ne_fixed (j : Fin (k' + 1)) :
    embedStep k k' j ≠ 0 ∧ embedStep k k' j ≠ rA k k' ∧ embedStep k k' j ≠ rK k k' ∧
    embedStep k k' j ≠ rR k k' ∧ embedStep k k' j ≠ rAcc k k' ∧
    embedStep k k' j ≠ rTmp k k' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)
@[local simp] theorem embedPairA_ne_embedPairB (i j : Fin 9) : embedPairA k k' i ≠ embedPairB k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedPairA_ne_embedUnpair (i : Fin 9) (j : Fin 6) :
    embedPairA k k' i ≠ embedUnpair k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedPairA_ne_embedBase (i : Fin 9) (j : Fin (k + 1)) :
    embedPairA k k' i ≠ embedBase k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedPairA_ne_embedStep (i : Fin 9) (j : Fin (k' + 1)) :
    embedPairA k k' i ≠ embedStep k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedPairB_ne_embedUnpair (i : Fin 9) (j : Fin 6) :
    embedPairB k k' i ≠ embedUnpair k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedPairB_ne_embedBase (i : Fin 9) (j : Fin (k + 1)) :
    embedPairB k k' i ≠ embedBase k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedPairB_ne_embedStep (i : Fin 9) (j : Fin (k' + 1)) :
    embedPairB k k' i ≠ embedStep k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedUnpair_ne_embedBase (i : Fin 6) (j : Fin (k + 1)) :
    embedUnpair k k' i ≠ embedBase k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedUnpair_ne_embedStep (i : Fin 6) (j : Fin (k' + 1)) :
    embedUnpair k k' i ≠ embedStep k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem embedBase_ne_embedStep (i : Fin (k + 1)) (j : Fin (k' + 1)) :
    embedBase k k' i ≠ embedStep k k' j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem precFixed_ne' :
    rA k k' ≠ (0 : Fin (k + k' + 32)) ∧ rK k k' ≠ (0 : Fin (k + k' + 32)) ∧
    rR k k' ≠ (0 : Fin (k + k' + 32)) ∧ rAcc k k' ≠ (0 : Fin (k + k' + 32)) ∧
    rTmp k k' ≠ (0 : Fin (k + k' + 32)) ∧ rK k k' ≠ rA k k' ∧ rR k k' ≠ rA k k' ∧
    rAcc k k' ≠ rA k k' ∧ rTmp k k' ≠ rA k k' ∧ rR k k' ≠ rK k k' ∧ rAcc k k' ≠ rK k k' ∧
    rTmp k k' ≠ rK k k' ∧ rAcc k k' ≠ rR k k' ∧ rTmp k k' ≠ rR k k' ∧ rTmp k k' ≠ rAcc k k' :=
  ⟨precFixed_ne.1.symm, precFixed_ne.2.1.symm, precFixed_ne.2.2.1.symm,
    precFixed_ne.2.2.2.1.symm, precFixed_ne.2.2.2.2.1.symm, precFixed_ne.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.1.symm, precFixed_ne.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.1.symm, precFixed_ne.2.2.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.1.symm, precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm⟩
@[local simp] theorem embedPairA_ne_fixed' (i : Fin 9) :
    (0 : Fin (k + k' + 32)) ≠ embedPairA k k' i ∧ rA k k' ≠ embedPairA k k' i ∧
    rK k k' ≠ embedPairA k k' i ∧
    rR k k' ≠ embedPairA k k' i ∧ rAcc k k' ≠ embedPairA k k' i ∧ rTmp k k' ≠ embedPairA k k' i :=
  ⟨(embedPairA_ne_fixed i).1.symm, (embedPairA_ne_fixed i).2.1.symm,
    (embedPairA_ne_fixed i).2.2.1.symm,
    (embedPairA_ne_fixed i).2.2.2.1.symm, (embedPairA_ne_fixed i).2.2.2.2.1.symm,
    (embedPairA_ne_fixed i).2.2.2.2.2.symm⟩
@[local simp] theorem embedPairB_ne_fixed' (i : Fin 9) :
    (0 : Fin (k + k' + 32)) ≠ embedPairB k k' i ∧ rA k k' ≠ embedPairB k k' i ∧
    rK k k' ≠ embedPairB k k' i ∧
    rR k k' ≠ embedPairB k k' i ∧ rAcc k k' ≠ embedPairB k k' i ∧ rTmp k k' ≠ embedPairB k k' i :=
  ⟨(embedPairB_ne_fixed i).1.symm, (embedPairB_ne_fixed i).2.1.symm,
    (embedPairB_ne_fixed i).2.2.1.symm,
    (embedPairB_ne_fixed i).2.2.2.1.symm, (embedPairB_ne_fixed i).2.2.2.2.1.symm,
    (embedPairB_ne_fixed i).2.2.2.2.2.symm⟩
@[local simp] theorem embedUnpair_ne_fixed' (i : Fin 6) :
    (0 : Fin (k + k' + 32)) ≠ embedUnpair k k' i ∧ rA k k' ≠ embedUnpair k k' i ∧
    rK k k' ≠ embedUnpair k k' i ∧
    rR k k' ≠ embedUnpair k k' i ∧ rAcc k k' ≠ embedUnpair k k' i ∧
    rTmp k k' ≠ embedUnpair k k' i :=
  ⟨(embedUnpair_ne_fixed i).1.symm, (embedUnpair_ne_fixed i).2.1.symm,
    (embedUnpair_ne_fixed i).2.2.1.symm,
    (embedUnpair_ne_fixed i).2.2.2.1.symm, (embedUnpair_ne_fixed i).2.2.2.2.1.symm,
    (embedUnpair_ne_fixed i).2.2.2.2.2.symm⟩
@[local simp] theorem embedBase_ne_fixed' (i : Fin (k + 1)) :
    (0 : Fin (k + k' + 32)) ≠ embedBase k k' i ∧ rA k k' ≠ embedBase k k' i ∧
    rK k k' ≠ embedBase k k' i ∧
    rR k k' ≠ embedBase k k' i ∧ rAcc k k' ≠ embedBase k k' i ∧ rTmp k k' ≠ embedBase k k' i :=
  ⟨(embedBase_ne_fixed i).1.symm, (embedBase_ne_fixed i).2.1.symm,
    (embedBase_ne_fixed i).2.2.1.symm,
    (embedBase_ne_fixed i).2.2.2.1.symm, (embedBase_ne_fixed i).2.2.2.2.1.symm,
    (embedBase_ne_fixed i).2.2.2.2.2.symm⟩
@[local simp] theorem embedStep_ne_fixed' (i : Fin (k' + 1)) :
    (0 : Fin (k + k' + 32)) ≠ embedStep k k' i ∧ rA k k' ≠ embedStep k k' i ∧
    rK k k' ≠ embedStep k k' i ∧
    rR k k' ≠ embedStep k k' i ∧ rAcc k k' ≠ embedStep k k' i ∧ rTmp k k' ≠ embedStep k k' i :=
  ⟨(embedStep_ne_fixed i).1.symm, (embedStep_ne_fixed i).2.1.symm,
    (embedStep_ne_fixed i).2.2.1.symm,
    (embedStep_ne_fixed i).2.2.2.1.symm, (embedStep_ne_fixed i).2.2.2.2.1.symm,
    (embedStep_ne_fixed i).2.2.2.2.2.symm⟩
@[local simp] theorem embedPairB_ne_embedPairA (i : Fin 9) (j : Fin 9) : embedPairB k k' i ≠ embedPairA k k' j :=
  (embedPairA_ne_embedPairB j i).symm
@[local simp] theorem embedUnpair_ne_embedPairA (i : Fin 6) (j : Fin 9) :
    embedUnpair k k' i ≠ embedPairA k k' j :=
  (embedPairA_ne_embedUnpair j i).symm
@[local simp] theorem embedBase_ne_embedPairA (i : Fin (k + 1)) (j : Fin 9) :
    embedBase k k' i ≠ embedPairA k k' j :=
  (embedPairA_ne_embedBase j i).symm
@[local simp] theorem embedStep_ne_embedPairA (i : Fin (k' + 1)) (j : Fin 9) :
    embedStep k k' i ≠ embedPairA k k' j :=
  (embedPairA_ne_embedStep j i).symm
@[local simp] theorem embedUnpair_ne_embedPairB (i : Fin 6) (j : Fin 9) :
    embedUnpair k k' i ≠ embedPairB k k' j :=
  (embedPairB_ne_embedUnpair j i).symm
@[local simp] theorem embedBase_ne_embedPairB (i : Fin (k + 1)) (j : Fin 9) :
    embedBase k k' i ≠ embedPairB k k' j :=
  (embedPairB_ne_embedBase j i).symm
@[local simp] theorem embedStep_ne_embedPairB (i : Fin (k' + 1)) (j : Fin 9) :
    embedStep k k' i ≠ embedPairB k k' j :=
  (embedPairB_ne_embedStep j i).symm
@[local simp] theorem embedBase_ne_embedUnpair (i : Fin (k + 1)) (j : Fin 6) :
    embedBase k k' i ≠ embedUnpair k k' j :=
  (embedUnpair_ne_embedBase j i).symm
@[local simp] theorem embedStep_ne_embedUnpair (i : Fin (k' + 1)) (j : Fin 6) :
    embedStep k k' i ≠ embedUnpair k k' j :=
  (embedUnpair_ne_embedStep j i).symm
@[local simp] theorem embedStep_ne_embedBase (i : Fin (k' + 1)) (j : Fin (k + 1)) :
    embedStep k k' i ≠ embedBase k k' j :=
  (embedBase_ne_embedStep j i).symm
def precLoopState (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc else 0
variable (P : Program (k + 1)) (Q : Program (k' + 1))
def precInner : Program (k + k' + 32) :=
  seq (copy (rK k k') (embedPairA k k' 0) (rTmp k k'))
    (seq (copy (rAcc k k') (embedPairA k k' 1) (rTmp k k'))
      (renameRegs (embedPairA k k') pairMachine))
def precOuter : Program (k + k' + 32) :=
  seq (copy (rA k k') (embedPairB k k' 0) (rTmp k k'))
    (seq (copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k'))
      (renameRegs (embedPairB k k') pairMachine))
def precSeedStep : Program (k + k' + 32) :=
  seq (copy (embedPairB k k' 2) (embedStep k k' 0) (rTmp k k'))
    (seq (clear (embedPairA k k' 0))
      (seq (clear (embedPairA k k' 1))
        (seq (clear (embedPairA k k' 2))
          (seq (clear (embedPairB k k' 0))
            (seq (clear (embedPairB k k' 1)) (clear (embedPairB k k' 2)))))))
def precSaveAcc : Program (k + k' + 32) :=
  seq (clear (rAcc k k')) (move (embedStep k k' 0) (rAcc k k'))
def precBody : Program (k + k' + 32) :=
  seq (precInner (k := k) (k' := k'))
    (seq (precOuter (k := k) (k' := k'))
      (seq (precSeedStep (k := k) (k' := k'))
        (seq (renameRegs (embedStep k k') Q) (precSaveAcc (k := k) (k' := k')))))
def precLoop : Program (k + k' + 32) :=
  [Instr.dec (rR k k') 1 ((precBody (k := k) (k' := k') Q).length + 2)] ++
    shiftJumps 1 (precBody (k := k) (k' := k') Q) ++ [Instr.inc (rK k k') 0]
theorem length_precLoop :
    (precLoop (k := k) (k' := k') Q).length = (precBody (k := k) (k' := k') Q).length + 2 := by
  simp [precLoop]
def precState2 (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 2 then Nat.pair idx acc else 0
def precState3 (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 2 then Nat.pair idx acc
    else if r = embedPairB k k' 0 then a
    else if r = embedPairB k k' 1 then Nat.pair idx acc
    else if r = embedPairB k k' 2 then Nat.pair a (Nat.pair idx acc) else 0
def precState4 (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedStep k k' 0 then Nat.pair a (Nat.pair idx acc) else 0
def precState5 (a idx rem acc acc' : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedStep k k' 0 then acc' else 0
theorem precFacts (k k' : ℕ) :
    ((0 : Fin (k + k' + 32)) ≠ rA k k' ∧ (0 : Fin (k + k' + 32)) ≠ rK k k' ∧
      (0 : Fin (k + k' + 32)) ≠ rR k k' ∧ (0 : Fin (k + k' + 32)) ≠ rAcc k k' ∧
      (0 : Fin (k + k' + 32)) ≠ rTmp k k') ∧
    (rA k k' ≠ rK k k' ∧ rA k k' ≠ rR k k' ∧ rA k k' ≠ rAcc k k' ∧ rA k k' ≠ rTmp k k') ∧
    (rK k k' ≠ rR k k' ∧ rK k k' ≠ rAcc k k' ∧ rK k k' ≠ rTmp k k') ∧
    (rR k k' ≠ rAcc k k' ∧ rR k k' ≠ rTmp k k') ∧ rAcc k k' ≠ rTmp k k' :=
  ⟨⟨precFixed_ne.1, precFixed_ne.2.1, precFixed_ne.2.2.1, precFixed_ne.2.2.2.1,
      precFixed_ne.2.2.2.2.1⟩,
    ⟨precFixed_ne.2.2.2.2.2.1, precFixed_ne.2.2.2.2.2.2.1, precFixed_ne.2.2.2.2.2.2.2.1,
      precFixed_ne.2.2.2.2.2.2.2.2.1⟩,
    ⟨precFixed_ne.2.2.2.2.2.2.2.2.2.1, precFixed_ne.2.2.2.2.2.2.2.2.2.2.1,
      precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.1, precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    precFixed_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
def precInnerA (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else 0
def precInnerB (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 0 then idx else 0
theorem precInnerB_comp_embedPairA (a idx rem acc : ℕ) :
    precInnerB (k := k) (k' := k') a idx rem acc ∘ embedPairA k k' =
      fun i => if i = 0 then idx else if i = 1 then acc else 0 := by
  have ha := fun j => (embedPairA_ne_fixed (k := k) (k' := k') j).2.1
  have hk := fun j => (embedPairA_ne_fixed (k := k) (k' := k') j).2.2.1
  have hr := fun j => (embedPairA_ne_fixed (k := k) (k' := k') j).2.2.2.1
  have hacc := fun j => (embedPairA_ne_fixed (k := k) (k' := k') j).2.2.2.2.1
  funext i
  fin_cases i <;>
    simp [precInnerB, embedPairA_injective.eq_iff, ha, hk, hr, hacc]
theorem run_precInner_copyK (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (copy (rK k k') (embedPairA k k' 0) (rTmp k k'))
          ⟨0, precLoopState a idx rem acc⟩ m).pc <
        (copy (rK k k') (embedPairA k k' 0) (rTmp k k')).length) ∧
      run (copy (rK k k') (embedPairA k k' 0) (rTmp k k'))
        ⟨0, precLoopState a idx rem acc⟩ N =
        ⟨(copy (rK k k') (embedPairA k k' 0) (rTmp k k')).length,
          precInnerA a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := rK k k') (s := embedPairA k k' 0) (t := rTmp k k')
      (by simp) (by simp) (by simp)
      (precLoopState (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precLoopState, precInnerA, embedPairA_injective.eq_iff]
theorem run_precInner_copyAcc (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (copy (rAcc k k') (embedPairA k k' 1) (rTmp k k'))
          ⟨0, precInnerA a idx rem acc⟩ m).pc <
        (copy (rAcc k k') (embedPairA k k' 1) (rTmp k k')).length) ∧
      run (copy (rAcc k k') (embedPairA k k' 1) (rTmp k k'))
        ⟨0, precInnerA a idx rem acc⟩ N =
        ⟨(copy (rAcc k k') (embedPairA k k' 1) (rTmp k k')).length,
          precInnerB a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := rAcc k k') (s := embedPairA k k' 1) (t := rTmp k k')
      (by simp) (by simp) (by simp)
      (precInnerA (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precInnerA, precInnerB, embedPairA_injective.eq_iff]
theorem run_precInner_pair (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (renameRegs (embedPairA k k') pairMachine)
          ⟨0, precInnerB a idx rem acc⟩ m).pc <
        (renameRegs (embedPairA k k') pairMachine).length) ∧
      run (renameRegs (embedPairA k k') pairMachine) ⟨0, precInnerB a idx rem acc⟩ N =
        ⟨(renameRegs (embedPairA k k') pairMachine).length, precState2 a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    (realises_pairMachine.renameRegs_blockState embedPairA_injective)
      (precInnerB (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_apply embedPairA_injective, precInnerB_comp_embedPairA]
    simp only [precState2]
    fin_cases i <;> simp [embedPairA_injective.eq_iff]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precInnerB, precState2]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precInnerB, precState2]
theorem run_precInner (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (precInner (k := k) (k' := k'))
          ⟨0, precLoopState a idx rem acc⟩ m).pc < (precInner (k := k) (k' := k')).length) ∧
      run (precInner (k := k) (k' := k')) ⟨0, precLoopState a idx rem acc⟩ N =
        ⟨(precInner (k := k) (k' := k')).length, precState2 a idx rem acc⟩ := by
  rw [precInner]
  obtain ⟨N1, i1, e1⟩ := run_precInner_copyK (k := k) (k' := k') a idx rem acc
  obtain ⟨N2, i2, e2⟩ := run_precInner_copyAcc (k := k) (k' := k') a idx rem acc
  obtain ⟨N3, i3, e3⟩ := run_precInner_pair (k := k) (k' := k') a idx rem acc
  obtain ⟨j23, f23⟩ := join_exit i2 e2 i3 e3
  exact ⟨N1 + (N2 + N3), join_exit i1 e1 j23 f23⟩
def precOuterA (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedPairB k k' 0 then a
    else if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 2 then Nat.pair idx acc else 0
def precOuterB (a idx rem acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedPairB k k' 1 then Nat.pair idx acc
    else if r = embedPairB k k' 0 then a
    else if r = rA k k' then a else if r = rK k k' then idx
    else if r = rR k k' then rem else if r = rAcc k k' then acc
    else if r = embedPairA k k' 0 then idx else if r = embedPairA k k' 1 then acc
    else if r = embedPairA k k' 2 then Nat.pair idx acc else 0
theorem precOuterB_comp_embedPairB (a idx rem acc : ℕ) :
    precOuterB (k := k) (k' := k') a idx rem acc ∘ embedPairB k k' =
      fun i => if i = 0 then a else if i = 1 then Nat.pair idx acc else 0 := by
  funext i
  fin_cases i <;> simp [precOuterB, embedPairB_injective.eq_iff]
theorem run_precOuter_copyA (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (copy (rA k k') (embedPairB k k' 0) (rTmp k k'))
          ⟨0, precState2 a idx rem acc⟩ m).pc <
        (copy (rA k k') (embedPairB k k' 0) (rTmp k k')).length) ∧
      run (copy (rA k k') (embedPairB k k' 0) (rTmp k k'))
        ⟨0, precState2 a idx rem acc⟩ N =
        ⟨(copy (rA k k') (embedPairB k k' 0) (rTmp k k')).length,
          precOuterA a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := rA k k') (s := embedPairB k k' 0) (t := rTmp k k')
      (by simp) (by simp) (by simp) (precState2 (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precState2, precOuterA, embedPairA_injective.eq_iff, embedPairB_injective.eq_iff]
theorem run_precOuter_copyInner (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k'))
          ⟨0, precOuterA a idx rem acc⟩ m).pc <
        (copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k')).length) ∧
      run (copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k'))
        ⟨0, precOuterA a idx rem acc⟩ N =
        ⟨(copy (embedPairA k k' 2) (embedPairB k k' 1) (rTmp k k')).length,
          precOuterB a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := embedPairA k k' 2) (s := embedPairB k k' 1) (t := rTmp k k')
      (by simp) (by simp) (by simp) (precOuterA (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precOuterA, precOuterB, embedPairA_injective.eq_iff, embedPairB_injective.eq_iff]
theorem run_precOuter_pair (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (renameRegs (embedPairB k k') pairMachine)
          ⟨0, precOuterB a idx rem acc⟩ m).pc <
        (renameRegs (embedPairB k k') pairMachine).length) ∧
      run (renameRegs (embedPairB k k') pairMachine) ⟨0, precOuterB a idx rem acc⟩ N =
        ⟨(renameRegs (embedPairB k k') pairMachine).length, precState3 a idx rem acc⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    (realises_pairMachine.renameRegs_blockState embedPairB_injective)
      (precOuterB (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]
    simp [precOuterB, precState3, embedPairA_injective.eq_iff]
  · rw [blockState_apply embedPairB_injective, precOuterB_comp_embedPairB]
    simp only [precState3]
    fin_cases i <;> simp [embedPairB_injective.eq_iff]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [precOuterB, precState3]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [precOuterB, precState3]
theorem run_precOuter (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (precOuter (k := k) (k' := k'))
          ⟨0, precState2 a idx rem acc⟩ m).pc < (precOuter (k := k) (k' := k')).length) ∧
      run (precOuter (k := k) (k' := k')) ⟨0, precState2 a idx rem acc⟩ N =
        ⟨(precOuter (k := k) (k' := k')).length, precState3 a idx rem acc⟩ := by
  rw [precOuter]
  obtain ⟨N1, i1, e1⟩ := run_precOuter_copyA (k := k) (k' := k') a idx rem acc
  obtain ⟨N2, i2, e2⟩ := run_precOuter_copyInner (k := k) (k' := k') a idx rem acc
  obtain ⟨N3, i3, e3⟩ := run_precOuter_pair (k := k) (k' := k') a idx rem acc
  obtain ⟨j23, f23⟩ := join_exit i2 e2 i3 e3
  exact ⟨N1 + (N2 + N3), join_exit i1 e1 j23 f23⟩
theorem run_precSeedStep (a idx rem acc : ℕ) :
    ∃ N, (∀ m < N, (run (precSeedStep (k := k) (k' := k'))
          ⟨0, precState3 a idx rem acc⟩ m).pc <
        (precSeedStep (k := k) (k' := k')).length) ∧
      run (precSeedStep (k := k) (k' := k')) ⟨0, precState3 a idx rem acc⟩ N =
        ⟨(precSeedStep (k := k) (k' := k')).length, precState4 a idx rem acc⟩ := by
  rw [precSeedStep]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_copy (r := embedPairB k k' 2) (s := embedStep k k' 0) (t := rTmp k k')
        (by simp) (by simp) (by simp)).seq
      ((realises_clear (embedPairA k k' 0)).seq
        ((realises_clear (embedPairA k k' 1)).seq
          ((realises_clear (embedPairA k k' 2)).seq
            ((realises_clear (embedPairB k k' 0)).seq
              ((realises_clear (embedPairB k k' 1)).seq
                (realises_clear (embedPairB k k' 2))))))))
      (precState3 (k := k) (k' := k') a idx rem acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  have sset : ∀ i : Fin (k' + 1), i ≠ 0 → precState4 (k := k) (k' := k') a idx rem acc
      (embedStep k k' i) = 0 := by
    intro i hi
    simp [precState4, embedStep_injective.eq_iff, hi]
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · fin_cases i <;>
      simp [precState3, precState4, embedPairA_injective.eq_iff]
  · fin_cases i <;>
      simp [precState3, precState4, embedPairB_injective.eq_iff]
  · simp [precState3, precState4]
  · simp [precState3, precState4]
  · by_cases hi : i = 0
    · subst hi; simp [precState3, precState4, embedPairB_injective.eq_iff]
    · simp [precState3, precState4, embedStep_injective.eq_iff, hi]
theorem callState_precState4 (a idx rem acc acc' : ℕ) :
    callState (embedStep k k') (precState4 (k := k) (k' := k') a idx rem acc) acc' =
      precState5 a idx rem acc acc' := by
  classical
  funext r
  by_cases hrng : ∃ j, r = embedStep k k' j
  · obtain ⟨j, rfl⟩ := hrng
    rw [callState_apply embedStep_injective]
    by_cases hj : j = 0
    · subst hj; simp [precState5]
    · rw [unaryConfig_of_ne hj]
      simp [precState5, embedStep_injective.eq_iff, hj]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp [precState4, precState5, hrng 0]
theorem run_precSaveAcc (a idx rem acc acc' : ℕ) :
    ∃ N, (∀ m < N, (run (precSaveAcc (k := k) (k' := k'))
          ⟨0, precState5 a idx rem acc acc'⟩ m).pc <
        (precSaveAcc (k := k) (k' := k')).length) ∧
      run (precSaveAcc (k := k) (k' := k')) ⟨0, precState5 a idx rem acc acc'⟩ N =
        ⟨(precSaveAcc (k := k) (k' := k')).length, precLoopState a idx rem acc'⟩ := by
  rw [precSaveAcc]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_clear (rAcc k k')).seq
      (realises_move (r := embedStep k k' 0) (s := rAcc k k') (by simp)))
      (precState5 (k := k) (k' := k') a idx rem acc acc')
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · simp [precState5, precLoopState]
  · by_cases hi : i = 0
    · subst hi; simp [precLoopState]
    · simp [precState5, precLoopState, embedStep_injective.eq_iff, hi]
theorem run_precBody {g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g)
    (a idx rem acc acc' : ℕ) (hacc' : acc' ∈ g (Nat.pair a (Nat.pair idx acc))) :
    ∃ N, (∀ m < N, (run (precBody (k := k) (k' := k') Q)
          ⟨0, precLoopState a idx rem acc⟩ m).pc < (precBody (k := k) (k' := k') Q).length) ∧
      run (precBody (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ N =
        ⟨(precBody (k := k) (k' := k') Q).length, precLoopState a idx rem acc'⟩ := by
  rw [precBody]
  obtain ⟨N1, i1, e1⟩ := run_precInner (k := k) (k' := k') a idx rem acc
  obtain ⟨N2, i2, e2⟩ := run_precOuter (k := k) (k' := k') a idx rem acc
  obtain ⟨N3, i3, e3⟩ := run_precSeedStep (k := k) (k' := k') a idx rem acc
  obtain ⟨N4, i4, e4⟩ :=
    hg.call_exit embedStep_injective (regs := precState4 (k := k) (k' := k') a idx rem acc)
      (by simp [precState4])
      (fun j hj => by simp [precState4, embedStep_injective.eq_iff, hj]) hacc'
  rw [callState_precState4] at e4
  obtain ⟨N5, i5, e5⟩ := run_precSaveAcc (k := k) (k' := k') a idx rem acc acc'
  obtain ⟨j45, f45⟩ := join_exit i4 e4 i5 e5
  obtain ⟨j345, f345⟩ := join_exit i3 e3 j45 f45
  obtain ⟨j2345, f2345⟩ := join_exit i2 e2 j345 f345
  exact ⟨N1 + (N2 + (N3 + (N4 + N5))), join_exit i1 e1 j2345 f2345⟩
private theorem getElem?_precTest :
    (precLoop (k := k) (k' := k') Q)[0]? =
      some (Instr.dec (rR k k') 1 ((precBody (k := k) (k' := k') Q).length + 2)) := rfl
private theorem getElem?_precInc :
    (precLoop (k := k) (k' := k') Q)[(precBody (k := k) (k' := k') Q).length + 1]? =
      some (Instr.inc (rK k k') 0) := by
  rw [precLoop, List.getElem?_append_right (by simp)]
  simp only [List.length_append, List.length_cons, List.length_nil, length_shiftJumps]
  rw [show (precBody (k := k) (k' := k') Q).length + 1 -
    (0 + 1 + (precBody (k := k) (k' := k') Q).length) = 0 by omega]
  rfl
theorem run_precTurn_zero (a idx acc : ℕ) :
    ∃ N, (∀ m < N, (run (precLoop (k := k) (k' := k') Q)
          ⟨0, precLoopState a idx 0 acc⟩ m).pc < (precLoop (k := k) (k' := k') Q).length) ∧
      run (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx 0 acc⟩ N =
        ⟨(precLoop (k := k) (k' := k') Q).length, precLoopState a idx 0 acc⟩ := by
  refine ⟨1, fun m hm => ?_, ?_⟩
  · rw [show m = 0 by omega, run_zero, length_precLoop]
    exact show 0 < (precBody (k := k) (k' := k') Q).length + 2 by omega
  · rw [run_one, step_dec_zero (getElem?_precTest Q) (by simp [precLoopState]), length_precLoop]
theorem run_precTurn_succ {g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g)
    (a idx rem acc acc' : ℕ) (hacc' : acc' ∈ g (Nat.pair a (Nat.pair idx acc))) :
    ∃ N, (∀ m < N, (run (precLoop (k := k) (k' := k') Q)
          ⟨0, precLoopState a idx (rem + 1) acc⟩ m).pc <
        (precLoop (k := k) (k' := k') Q).length) ∧
      run (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx (rem + 1) acc⟩ N =
        ⟨0, precLoopState a (idx + 1) rem acc'⟩ := by
  obtain ⟨N, hin, hex⟩ := run_precBody (k := k) (k' := k') Q hg a idx rem acc acc' hacc'
  have hstep : step (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx (rem + 1) acc⟩ =
      ⟨1, precLoopState a idx rem acc⟩ := by
    rw [step_dec_pos (getElem?_precTest Q) (by simp [precLoopState])]
    refine congrArg _ (funext fun r => ?_)
    rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [precLoopState]
  have hmid : ∀ m ≤ N, run (precLoop (k := k) (k' := k') Q) ⟨1, precLoopState a idx rem acc⟩ m =
      ⟨(run (precBody (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ m).pc + 1,
        (run (precBody (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ m).regs⟩ :=
    fun m hm => run_middle (A := [Instr.dec (rR k k') 1
      ((precBody (k := k) (k' := k') Q).length + 2)])
      (C := [Instr.inc (rK k k') 0]) hin m hm
  have hbody : run (precLoop (k := k) (k' := k') Q) ⟨1, precLoopState a idx rem acc⟩ N =
      ⟨(precBody (k := k) (k' := k') Q).length + 1, precLoopState a idx rem acc'⟩ := by
    rw [hmid N (Nat.le_refl _), hex]
  refine ⟨N + 2, fun m hm => ?_, ?_⟩
  · rcases (show m = 0 ∨ (1 ≤ m ∧ m ≤ N) ∨ m = N + 1 by omega) with rfl | ⟨hm1, hm2⟩ | rfl
    · rw [run_zero, length_precLoop]
      exact show 0 < (precBody (k := k) (k' := k') Q).length + 2 by omega
    · rw [show m = 1 + (m - 1) by omega, run_add, run_one, hstep, hmid (m - 1) (by omega),
        length_precLoop]
      have := hin (m - 1) (by omega)
      exact show (run (precBody (k := k) (k' := k') Q)
        ⟨0, precLoopState a idx rem acc⟩ (m - 1)).pc + 1 <
        (precBody (k := k) (k' := k') Q).length + 2 by omega
    · rw [show N + 1 = 1 + N by omega, run_add, run_one, hstep, hbody, length_precLoop]
      exact show (precBody (k := k) (k' := k') Q).length + 1 <
        (precBody (k := k) (k' := k') Q).length + 2 by omega
  · rw [show N + 2 = 1 + N + 1 by omega, run_add, run_add, run_one, run_one, hstep, hbody,
      step_inc (getElem?_precInc Q)]
    refine congrArg _ (funext fun r => ?_)
    rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [precLoopState]
private theorem halts_middle {A B C : Program (k + k' + 32)} {regs : Fin (k + k' + 32) → ℕ}
    (h : Halts (A ++ shiftJumps A.length B ++ C) ⟨0 + A.length, regs⟩) : Halts B ⟨0, regs⟩ := by
  by_contra hn
  simp only [Halts, not_exists] at hn
  have hlt : ∀ m, (run B ⟨0, regs⟩ m).pc < B.length := fun m => Nat.lt_of_not_le (hn m)
  obtain ⟨M, hM⟩ := h
  rw [run_middle (n := M) (fun j _ => hlt j) M (Nat.le_refl _)] at hM
  have hle : (A ++ shiftJumps A.length B ++ C).length ≤ (run B ⟨0, regs⟩ M).pc + A.length := hM
  simp only [List.length_append, length_shiftJumps] at hle
  have := hlt M
  omega
theorem precTurn_halts_iff {g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g)
    (a idx rem acc : ℕ) :
    Halts (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx (rem + 1) acc⟩ ↔
      ∃ acc' ∈ g (Nat.pair a (Nat.pair idx acc)),
        Halts (precLoop (k := k) (k' := k') Q)
          ⟨0, precLoopState a (idx + 1) rem acc'⟩ := by
  constructor
  · intro hh
    have hstep : step (precLoop (k := k) (k' := k') Q)
        ⟨0, precLoopState a idx (rem + 1) acc⟩ = ⟨1, precLoopState a idx rem acc⟩ := by
      rw [step_dec_pos (getElem?_precTest Q) (by simp [precLoopState])]
      refine congrArg _ (funext fun r => ?_)
      rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
        ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        simp [precLoopState]
    have hnh : ¬ Halted (precLoop (k := k) (k' := k') Q)
        ⟨0, precLoopState a idx (rem + 1) acc⟩ := by
      intro hc
      have hle : (precLoop (k := k) (k' := k') Q).length ≤ 0 := hc
      rw [length_precLoop] at hle
      omega
    have h1 : Halts (precLoop (k := k) (k' := k') Q) ⟨1, precLoopState a idx rem acc⟩ := by
      rw [← hstep]
      exact (halts_iff_step.mp hh).resolve_left hnh
    have hbody : Halts (precBody (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ :=
      halts_middle (A := [Instr.dec (rR k k') 1 ((precBody (k := k) (k' := k') Q).length + 2)])
        (C := [Instr.inc (rK k k') 0]) h1
    rw [precBody] at hbody
    obtain ⟨N1, i1, e1⟩ := run_precInner (k := k) (k' := k') a idx rem acc
    have hb1 := (halts_append_of_exits i1 (by rw [e1])).mp hbody
    rw [show (run (precInner (k := k) (k' := k')) ⟨0, precLoopState a idx rem acc⟩ N1).regs =
      precState2 a idx rem acc from by rw [e1]] at hb1
    obtain ⟨N2, i2, e2⟩ := run_precOuter (k := k) (k' := k') a idx rem acc
    have hb2 := (halts_append_of_exits i2 (by rw [e2])).mp hb1
    rw [show (run (precOuter (k := k) (k' := k')) ⟨0, precState2 a idx rem acc⟩ N2).regs =
      precState3 a idx rem acc from by rw [e2]] at hb2
    obtain ⟨N3, i3, e3⟩ := run_precSeedStep (k := k) (k' := k') a idx rem acc
    have hb3 := (halts_append_of_exits i3 (by rw [e3])).mp hb2
    rw [show (run (precSeedStep (k := k) (k' := k')) ⟨0, precState3 a idx rem acc⟩ N3).regs =
      precState4 a idx rem acc from by rw [e3]] at hb3
    have hdom := (hg.call_halts_iff embedStep_injective
      (regs := precState4 (k := k) (k' := k') a idx rem acc)
      (x := Nat.pair a (Nat.pair idx acc)) (by simp [precState4])
      (fun j hj => by simp [precState4, embedStep_injective.eq_iff, hj])).mp
      (halts_prefix_of_halts_append hb3)
    refine ⟨_, Part.get_mem hdom, ?_⟩
    obtain ⟨N, hin, hex⟩ := run_precTurn_succ (k := k) (k' := k') Q hg a idx rem acc _
      (Part.get_mem hdom)
    obtain ⟨M, hM⟩ := hh
    have hMN : N ≤ M := by
      by_contra hlt
      exact absurd hM (Nat.not_le.mpr (hin M (Nat.not_le.mp hlt)))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
    rw [run_add, hex] at hM
    exact ⟨d, hM⟩
  · rintro ⟨acc', hacc', hnext⟩
    obtain ⟨N, hin, hex⟩ := run_precTurn_succ (k := k) (k' := k') Q hg a idx rem acc acc' hacc'
    obtain ⟨M, hM⟩ := hnext
    exact ⟨N + M, by rw [run_add, hex]; exact hM⟩
theorem run_precTurns {f g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g) (a : ℕ) :
    ∀ q idx acc tail out, acc ∈ precSem f g a idx → out ∈ precSem f g a (idx + q) →
      ∃ N, (∀ m < N, (run (precLoop (k := k) (k' := k') Q)
            ⟨0, precLoopState a idx (q + tail) acc⟩ m).pc <
          (precLoop (k := k) (k' := k') Q).length) ∧
        run (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx (q + tail) acc⟩ N =
          ⟨0, precLoopState a (idx + q) tail out⟩ := by
  intro q
  induction q with
  | zero =>
    intro idx acc tail out hacc hout
    rw [Nat.add_zero] at hout
    obtain rfl : out = acc := Part.mem_unique hout hacc
    refine ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m), ?_⟩
    rw [run_zero, show (0 : ℕ) + tail = tail from Nat.zero_add tail,
      show idx + 0 = idx from Nat.add_zero idx]
  | succ q ih =>
    intro idx acc tail out hacc hout
    rw [show idx + (q + 1) = idx + q + 1 by omega] at hout
    obtain ⟨mid, hmid, hstep⟩ := mem_precSem_succ.mp hout
    obtain ⟨N1, i1, e1⟩ := ih idx acc (tail + 1) mid hacc hmid
    obtain ⟨N2, i2, e2⟩ :=
      run_precTurn_succ (k := k) (k' := k') Q hg a (idx + q) tail mid out hstep
    rw [show q + 1 + tail = q + (tail + 1) by omega]
    rw [show idx + (q + 1) = idx + q + 1 by omega]
    exact ⟨N1 + N2, run_segment_trans i1 e1 i2 e2⟩
theorem run_precLoop {f g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g) (a acc out rem : ℕ)
    (hacc : acc ∈ precSem f g a 0) (hout : out ∈ precSem f g a rem) :
    ∃ N, (∀ m < N, (run (precLoop (k := k) (k' := k') Q)
          ⟨0, precLoopState a 0 rem acc⟩ m).pc < (precLoop (k := k) (k' := k') Q).length) ∧
      run (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a 0 rem acc⟩ N =
        ⟨(precLoop (k := k) (k' := k') Q).length, precLoopState a rem 0 out⟩ := by
  obtain ⟨N1, i1, e1⟩ :=
    run_precTurns (k := k) (k' := k') Q hg a rem 0 acc 0 out hacc (by simpa using hout)
  rw [show rem + 0 = rem from Nat.add_zero rem] at e1 i1
  rw [show 0 + rem = rem from Nat.zero_add rem] at e1
  obtain ⟨N2, i2, e2⟩ := run_precTurn_zero (k := k) (k' := k') Q a rem out
  exact ⟨N1 + N2, run_segment_trans i1 e1 i2 e2⟩
theorem precLoop_halts_mem {f g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g) (a : ℕ) :
    ∀ rem idx acc, acc ∈ precSem f g a idx →
      Halts (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a idx rem acc⟩ →
      ∃ out, out ∈ precSem f g a (idx + rem) := by
  intro rem
  induction rem with
  | zero => intro idx acc hacc _; exact ⟨acc, by simpa using hacc⟩
  | succ rem ih =>
    intro idx acc hacc hh
    obtain ⟨acc', hacc', hnext⟩ := (precTurn_halts_iff (k := k) (k' := k') Q hg a idx rem acc).mp hh
    obtain ⟨out, hout⟩ := ih (idx + 1) acc' (mem_precSem_step hacc hacc') hnext
    exact ⟨out, by rw [show idx + (rem + 1) = idx + 1 + rem by omega]; exact hout⟩
theorem precLoop_halts_iff {f g : ℕ →. ℕ} (hg : CleanPartComputesUnary Q g) (a acc rem : ℕ)
    (hacc : acc ∈ precSem f g a 0) :
    Halts (precLoop (k := k) (k' := k') Q) ⟨0, precLoopState a 0 rem acc⟩ ↔
      (precSem f g a rem).Dom := by
  constructor
  · intro hh
    obtain ⟨out, hout⟩ := precLoop_halts_mem (k := k) (k' := k') Q hg a rem 0 acc hacc hh
    rw [Nat.zero_add] at hout
    exact Part.dom_iff_mem.mpr ⟨out, hout⟩
  · intro hd
    obtain ⟨N, _, hex⟩ :=
      run_precLoop (k := k) (k' := k') Q hg a acc ((precSem f g a rem).get hd) rem hacc
        (Part.get_mem hd)
    exact ⟨N, by rw [hex]; exact Nat.le_refl _⟩
def precSplit : Program (k + k' + 32) :=
  seq (copy 0 (embedUnpair k k' 0) (rTmp k k'))
    (renameRegs (embedUnpair k k') unpairLoop)
def precSeedBase : Program (k + k' + 32) :=
  seq (move (embedUnpair k k' 1) (rA k k'))
    (seq (move (embedUnpair k k' 2) (rR k k'))
      (copy (rA k k') (embedBase k k' 0) (rTmp k k')))
def precSaveBase : Program (k + k' + 32) :=
  seq (move (embedBase k k' 0) (rAcc k k')) (clear 0)
def precFinish : Program (k + k' + 32) :=
  seq (clear (rA k k'))
    (seq (clear (rK k k')) (seq (clear (rR k k')) (move (rAcc k k') 0)))
def precController : Program (k + k' + 32) :=
  seq (precSplit (k := k) (k' := k'))
    (seq (precSeedBase (k := k) (k' := k'))
      (seq (renameRegs (embedBase k k') P)
        (seq (precSaveBase (k := k) (k' := k'))
          (seq (precLoop (k := k) (k' := k') Q) (precFinish (k := k) (k' := k'))))))
def precCtlA (x : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedUnpair k k' 0 then x else if r = 0 then x else 0
def precCtlB (x : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedUnpair k k' 1 then x.unpair.1
    else if r = embedUnpair k k' 2 then x.unpair.2
    else if r = 0 then x else 0
def precCtlC (x : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedBase k k' 0 then x.unpair.1
    else if r = rA k k' then x.unpair.1 else if r = rR k k' then x.unpair.2
    else if r = 0 then x else 0
def precCtlD (x acc : ℕ) : Fin (k + k' + 32) → ℕ :=
  fun r => if r = embedBase k k' 0 then acc
    else if r = rA k k' then x.unpair.1 else if r = rR k k' then x.unpair.2
    else if r = 0 then x else 0
theorem run_precSplit (x : ℕ) :
    ∃ N, (∀ m < N, (run (precSplit (k := k) (k' := k'))
          ⟨0, unaryConfig (k + k' + 31) x⟩ m).pc < (precSplit (k := k) (k' := k')).length) ∧
      run (precSplit (k := k) (k' := k')) ⟨0, unaryConfig (k + k' + 31) x⟩ N =
        ⟨(precSplit (k := k) (k' := k')).length, precCtlB x⟩ := by
  rw [precSplit]
  obtain ⟨N1, i1, e1⟩ :=
    realises_copy (r := (0 : Fin (k + k' + 32))) (s := embedUnpair k k' 0) (t := rTmp k k')
      (by simp) (by simp) (by simp) (unaryConfig (k + k' + 31) x)
  have e1' : run (copy 0 (embedUnpair k k' 0) (rTmp k k'))
      ⟨0, unaryConfig (k + k' + 31) x⟩ N1 =
      ⟨(copy 0 (embedUnpair k k' 0) (rTmp k k')).length, precCtlA x⟩ := by
    rw [e1]
    refine congrArg _ (funext fun r => ?_)
    rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [unaryConfig, precCtlA, embedUnpair_injective.eq_iff]
  obtain ⟨N2, hu2, hu3⟩ := run_unpairLoop x
  obtain ⟨i2, e2⟩ :=
    run_renameRegs_of_exit embedUnpair_injective hu2 hu3
      (regs := precCtlA (k := k) (k' := k') x)
      (fun i => by
        rcases (show i = 0 ∨ i ≠ 0 by tauto) with rfl | hi
        · simp [precCtlA, unaryConfig]
        · simp [precCtlA, unaryConfig, embedUnpair_injective.eq_iff, hi])
  have e2' : run (renameRegs (embedUnpair k k') unpairLoop) ⟨0, precCtlA x⟩ N2 =
      ⟨(renameRegs (embedUnpair k k') unpairLoop).length, precCtlB x⟩ := by
    rw [e2]
    refine congrArg _ (funext fun r => ?_)
    rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.2.1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.2.2.1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.2.2.2.1 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨i, hi⟩; exact (embedUnpair_ne_fixed i).2.2.2.2.2 hi)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨j, hj⟩; exact (embedPairA_ne_embedUnpair i j).symm hj)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨j, hj⟩; exact (embedPairB_ne_embedUnpair i j).symm hj)]
      simp [precCtlA, precCtlB]
    · rw [embedUnpair_injective.extend_apply]
      simp only [precCtlB]
      fin_cases i <;> simp [embedUnpair_injective.eq_iff]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨j, hj⟩; exact (embedUnpair_ne_embedBase j i) hj)]
      simp [precCtlA, precCtlB]
    · rw [Function.extend_apply' _ _ _
        (by rintro ⟨j, hj⟩; exact (embedUnpair_ne_embedStep j i) hj)]
      simp [precCtlA, precCtlB]
  exact ⟨N1 + N2, join_exit i1 e1' i2 e2'⟩
theorem run_precSeedBase (x : ℕ) :
    ∃ N, (∀ m < N, (run (precSeedBase (k := k) (k' := k')) ⟨0, precCtlB x⟩ m).pc <
        (precSeedBase (k := k) (k' := k')).length) ∧
      run (precSeedBase (k := k) (k' := k')) ⟨0, precCtlB x⟩ N =
        ⟨(precSeedBase (k := k) (k' := k')).length, precCtlC x⟩ := by
  rw [precSeedBase]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move (r := embedUnpair k k' 1) (s := rA k k') (by simp)).seq
      ((realises_move (r := embedUnpair k k' 2) (s := rR k k') (by simp)).seq
        (realises_copy (r := rA k k') (s := embedBase k k' 0) (t := rTmp k k')
          (by simp) (by simp) (by simp)))) (precCtlB (k := k) (k' := k') x)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [precCtlB, precCtlC]
  · simp [precCtlB, precCtlC]
  · simp [precCtlB, precCtlC]
  · simp [precCtlB, precCtlC, embedUnpair_injective.eq_iff]
  · simp [precCtlB, precCtlC]
  · simp [precCtlC]
  · simp [precCtlB, precCtlC]
  · simp [precCtlB, precCtlC]
  · fin_cases i <;> simp [precCtlB, precCtlC, embedUnpair_injective.eq_iff]
  · by_cases hi : i = 0
    · subst hi; simp [precCtlB, precCtlC]
    · simp [precCtlB, precCtlC, embedBase_injective.eq_iff, hi]
  · simp [precCtlB, precCtlC]
theorem callState_precCtlC (x acc : ℕ) :
    callState (embedBase k k') (precCtlC (k := k) (k' := k') x) acc = precCtlD x acc := by
  classical
  funext r
  by_cases hrng : ∃ i, r = embedBase k k' i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply embedBase_injective]
    by_cases hi : i = 0
    · subst hi; simp [precCtlD]
    · rw [unaryConfig_of_ne hi]
      simp [precCtlD, embedBase_injective.eq_iff, hi]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp [precCtlC, precCtlD, hrng 0]
theorem run_precSaveBase (x acc : ℕ) :
    ∃ N, (∀ m < N, (run (precSaveBase (k := k) (k' := k')) ⟨0, precCtlD x acc⟩ m).pc <
        (precSaveBase (k := k) (k' := k')).length) ∧
      run (precSaveBase (k := k) (k' := k')) ⟨0, precCtlD x acc⟩ N =
        ⟨(precSaveBase (k := k) (k' := k')).length,
          precLoopState x.unpair.1 0 x.unpair.2 acc⟩ := by
  rw [precSaveBase]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move (r := embedBase k k' 0) (s := rAcc k k') (by simp)).seq
      (realises_clear (0 : Fin (k + k' + 32)))) (precCtlD (k := k) (k' := k') x acc)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · simp [precCtlD, precLoopState]
  · by_cases hi : i = 0
    · subst hi; simp [precCtlD, precLoopState]
    · simp [precCtlD, precLoopState, embedBase_injective.eq_iff, hi]
  · simp [precCtlD, precLoopState]
theorem run_precFinish (a n out : ℕ) :
    ∃ N, (∀ m < N, (run (precFinish (k := k) (k' := k'))
          ⟨0, precLoopState a n 0 out⟩ m).pc < (precFinish (k := k) (k' := k')).length) ∧
      run (precFinish (k := k) (k' := k')) ⟨0, precLoopState a n 0 out⟩ N =
        ⟨(precFinish (k := k) (k' := k')).length, unaryConfig (k + k' + 31) out⟩ := by
  rw [precFinish]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_clear (rA k k')).seq
      ((realises_clear (rK k k')).seq
        ((realises_clear (rR k k')).seq
          (realises_move (r := rAcc k k') (s := (0 : Fin (k + k' + 32))) (by simp)))))
      (precLoopState (k := k) (k' := k') a n 0 out)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases precLayout_cases r with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [precLoopState, unaryConfig]
theorem CleanPartComputesUnary.prec {f g : ℕ →. ℕ} (hf : CleanPartComputesUnary P f)
    (hg : CleanPartComputesUnary Q g) :
    CleanPartComputesUnary (precController (k := k) (k' := k') P Q)
      fun x => precSem f g x.unpair.1 x.unpair.2 := by
  intro x
  have hclean : ∀ i, i ≠ 0 → precCtlC (k := k) (k' := k') x (embedBase k k' i) = 0 :=
    fun i hi => by simp [precCtlC, embedBase_injective.eq_iff, hi]
  have hseed : precCtlC (k := k) (k' := k') x (embedBase k k' 0) = x.unpair.1 := by simp [precCtlC]
  refine ⟨fun y hy => ?_, fun hh => ?_⟩
  · obtain ⟨acc, hacc⟩ := mem_precSem_base hy
    obtain ⟨N1, i1, e1⟩ := run_precSplit (k := k) (k' := k') x
    obtain ⟨N2, i2, e2⟩ := run_precSeedBase (k := k) (k' := k') x
    obtain ⟨N3, i3, e3⟩ := hf.call_exit embedBase_injective hseed hclean hacc
    rw [callState_precCtlC] at e3
    obtain ⟨N4, i4, e4⟩ := run_precSaveBase (k := k) (k' := k') x acc
    obtain ⟨N5, i5, e5⟩ :=
      run_precLoop (k := k) (k' := k') Q hg x.unpair.1 acc y x.unpair.2 hacc hy
    obtain ⟨N6, i6, e6⟩ := run_precFinish (k := k) (k' := k') x.unpair.1 x.unpair.2 y
    obtain ⟨j56, f56⟩ := join_exit i5 e5 i6 e6
    obtain ⟨j456, f456⟩ := join_exit i4 e4 j56 f56
    obtain ⟨j3456, f3456⟩ := join_exit i3 e3 j456 f456
    obtain ⟨j23456, f23456⟩ := join_exit i2 e2 j3456 f3456
    exact ⟨N1 + (N2 + (N3 + (N4 + (N5 + N6)))), join_exit i1 e1 j23456 f23456⟩
  · obtain ⟨N1, i1, e1⟩ := run_precSplit (k := k) (k' := k') x
    have h1 := (halts_append_of_exits i1 (by rw [e1])).mp hh
    rw [show (run (precSplit (k := k) (k' := k'))
      ⟨0, unaryConfig (k + k' + 31) x⟩ N1).regs = precCtlB x from by rw [e1]] at h1
    obtain ⟨N2, i2, e2⟩ := run_precSeedBase (k := k) (k' := k') x
    have h2 := (halts_append_of_exits i2 (by rw [e2])).mp h1
    rw [show (run (precSeedBase (k := k) (k' := k'))
      ⟨0, precCtlB x⟩ N2).regs = precCtlC x from by rw [e2]] at h2
    have hdom := (hf.call_halts_iff embedBase_injective hseed hclean).mp
      (halts_prefix_of_halts_append h2)
    obtain ⟨N3, i3, e3⟩ := hf.call_exit embedBase_injective hseed hclean (Part.get_mem hdom)
    rw [callState_precCtlC] at e3
    have h3 := (halts_append_of_exits i3 (by rw [e3])).mp h2
    rw [show (run (renameRegs (embedBase k k') P) ⟨0, precCtlC x⟩ N3).regs =
      precCtlD x ((f x.unpair.1).get hdom) from by rw [e3]] at h3
    obtain ⟨N4, i4, e4⟩ := run_precSaveBase (k := k) (k' := k') x ((f x.unpair.1).get hdom)
    have h4 := (halts_append_of_exits i4 (by rw [e4])).mp h3
    rw [show (run (precSaveBase (k := k) (k' := k'))
      ⟨0, precCtlD x ((f x.unpair.1).get hdom)⟩ N4).regs =
      precLoopState x.unpair.1 0 x.unpair.2 ((f x.unpair.1).get hdom) from by rw [e4]] at h4
    exact (precLoop_halts_iff (k := k) (k' := k') Q hg x.unpair.1 ((f x.unpair.1).get hdom)
      x.unpair.2 (Part.get_mem hdom)).mp (halts_prefix_of_halts_append h4)
theorem CleanPartComputesUnary.codePrec {cf cg : Code} (hf : CleanPartComputesUnary P cf.eval)
    (hg : CleanPartComputesUnary Q cg.eval) :
    CleanPartComputesUnary (precController (k := k) (k' := k') P Q) (Code.prec cf cg).eval :=
  (CleanPartComputesUnary.prec (k := k) (k' := k') P Q hf hg).congr fun x =>
    (eval_prec_unpair cf cg x).symm
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.CodeRfind
section
namespace Hilbert10
namespace RegisterMachine
open Nat.Partrec (Code)
def rfindSem (f : ℕ →. ℕ) (a m : ℕ) : Part ℕ :=
  (Nat.rfind fun n => (fun z => z = 0) <$> f (Nat.pair a (n + m))).map (· + m)
private theorem mem_map_decide_true {f : ℕ →. ℕ} {u : ℕ} :
    true ∈ ((fun z => decide (z = 0)) <$> f u) ↔ 0 ∈ f u := by
  rw [Part.map_eq_map, Part.mem_map_iff]
  constructor
  · rintro ⟨z, hz, hz0⟩
    have hz' : z = 0 := by simpa using hz0
    exact hz' ▸ hz
  · intro h
    exact ⟨0, h, by simp⟩
private theorem mem_map_decide_false {f : ℕ →. ℕ} {u : ℕ} :
    false ∈ ((fun z => decide (z = 0)) <$> f u) ↔ ∃ z ∈ f u, z ≠ 0 := by
  rw [Part.map_eq_map, Part.mem_map_iff]
  constructor
  · rintro ⟨z, hz, hz0⟩
    exact ⟨z, hz, by simpa using hz0⟩
  · rintro ⟨z, hz, hz0⟩
    exact ⟨z, hz, by simpa using hz0⟩
theorem mem_rfindSem {f : ℕ →. ℕ} {a m y : ℕ} :
    y ∈ rfindSem f a m ↔
      ∃ q, y = q + m ∧ 0 ∈ f (Nat.pair a (q + m)) ∧
        ∀ j < q, ∃ z ∈ f (Nat.pair a (j + m)), z ≠ 0 := by
  rw [rfindSem, Part.mem_map_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq := Nat.mem_rfind.mp hq
    exact ⟨q, rfl, mem_map_decide_true.mp hq.1,
      fun j hj => mem_map_decide_false.mp (hq.2 hj)⟩
  · rintro ⟨q, rfl, hq, hmin⟩
    exact ⟨q, Nat.mem_rfind.mpr ⟨mem_map_decide_true.mpr hq,
      fun {j} hj => mem_map_decide_false.mpr (hmin j hj)⟩, rfl⟩
theorem eval_rfind_eq (cf : Code) (a m : ℕ) :
    (Code.rfind' cf).eval (Nat.pair a m) = rfindSem cf.eval a m := by
  rw [Code.eval, Nat.unpaired, Nat.unpair_pair]
  rfl
theorem eval_rfind_unpair (cf : Code) (x : ℕ) :
    (Code.rfind' cf).eval x = rfindSem cf.eval x.unpair.1 x.unpair.2 := by
  conv_lhs => rw [← Nat.pair_unpair x]
  exact eval_rfind_eq cf _ _
variable (k)
 def sA : Fin (k + 20) := ⟨1, by omega⟩
 def sC : Fin (k + 20) := ⟨2, by omega⟩
 def sT : Fin (k + 20) := ⟨3, by omega⟩
def sPair (i : Fin 9) : Fin (k + 20) := ⟨4 + i.val, by omega⟩
def sUnpair (i : Fin 6) : Fin (k + 20) := ⟨13 + i.val, by omega⟩
def sCall (i : Fin (k + 1)) : Fin (k + 20) := ⟨19 + i.val, by omega⟩
variable {k}
@[simp] theorem sA_val : (sA k).val = 1 := rfl
@[simp] theorem sC_val : (sC k).val = 2 := rfl
@[simp] theorem sT_val : (sT k).val = 3 := rfl
@[simp] theorem sPair_val (i : Fin 9) : (sPair k i).val = 4 + i.val := rfl
@[simp] theorem sUnpair_val (i : Fin 6) : (sUnpair k i).val = 13 + i.val := rfl
@[simp] theorem sCall_val (i : Fin (k + 1)) : (sCall k i).val = 19 + i.val := rfl
theorem sPair_injective : Function.Injective (sPair k) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem sUnpair_injective : Function.Injective (sUnpair k) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem sCall_injective : Function.Injective (sCall k) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
theorem sLayout_cases (r : Fin (k + 20)) :
    r = 0 ∨ r = sA k ∨ r = sC k ∨ r = sT k ∨ (∃ i, r = sPair k i) ∨
      (∃ i, r = sUnpair k i) ∨ ∃ i, r = sCall k i := by
  have hr := r.isLt
  rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ (4 ≤ r.val ∧ r.val ≤ 12) ∨
      (13 ≤ r.val ∧ r.val ≤ 18) ∨ 19 ≤ r.val by omega) with h | h | h | h | h | h | h
  · exact Or.inl (Fin.ext (by simpa using h))
  · exact Or.inr (Or.inl (Fin.ext (by simpa using h)))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 4, by omega⟩, Fin.ext (by simp; omega)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨r.val - 13, by omega⟩, Fin.ext (by simp; omega)⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨r.val - 19, by omega⟩, Fin.ext (by simp; omega)⟩)))))
@[local simp] theorem sFixed_ne :
    (0 : Fin (k + 20)) ≠ sA k ∧ (0 : Fin (k + 20)) ≠ sC k ∧ (0 : Fin (k + 20)) ≠ sT k ∧
    sA k ≠ sC k ∧ sA k ≠ sT k ∧ sC k ≠ sT k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; simp at this)
@[local simp] theorem sFixed_ne' :
    sA k ≠ (0 : Fin (k + 20)) ∧ sC k ≠ (0 : Fin (k + 20)) ∧ sT k ≠ (0 : Fin (k + 20)) ∧
    sC k ≠ sA k ∧ sT k ≠ sA k ∧ sT k ≠ sC k :=
  ⟨sFixed_ne.1.symm, sFixed_ne.2.1.symm, sFixed_ne.2.2.1.symm, sFixed_ne.2.2.2.1.symm,
    sFixed_ne.2.2.2.2.1.symm, sFixed_ne.2.2.2.2.2.symm⟩
@[local simp] theorem sPair_ne_fixed (i : Fin 9) :
    sPair k i ≠ 0 ∧ sPair k i ≠ sA k ∧ sPair k i ≠ sC k ∧ sPair k i ≠ sT k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)
@[local simp] theorem sUnpair_ne_fixed (i : Fin 6) :
    sUnpair k i ≠ 0 ∧ sUnpair k i ≠ sA k ∧ sUnpair k i ≠ sC k ∧ sUnpair k i ≠ sT k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)
@[local simp] theorem sCall_ne_fixed (i : Fin (k + 1)) :
    sCall k i ≠ 0 ∧ sCall k i ≠ sA k ∧ sCall k i ≠ sC k ∧ sCall k i ≠ sT k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp at this; all_goals omega)
@[local simp] theorem sPair_ne_fixed' (i : Fin 9) :
    (0 : Fin (k + 20)) ≠ sPair k i ∧ sA k ≠ sPair k i ∧ sC k ≠ sPair k i ∧ sT k ≠ sPair k i :=
  ⟨(sPair_ne_fixed i).1.symm, (sPair_ne_fixed i).2.1.symm, (sPair_ne_fixed i).2.2.1.symm,
    (sPair_ne_fixed i).2.2.2.symm⟩
@[local simp] theorem sUnpair_ne_fixed' (i : Fin 6) :
    (0 : Fin (k + 20)) ≠ sUnpair k i ∧ sA k ≠ sUnpair k i ∧ sC k ≠ sUnpair k i ∧
      sT k ≠ sUnpair k i :=
  ⟨(sUnpair_ne_fixed i).1.symm, (sUnpair_ne_fixed i).2.1.symm, (sUnpair_ne_fixed i).2.2.1.symm,
    (sUnpair_ne_fixed i).2.2.2.symm⟩
@[local simp] theorem sCall_ne_fixed' (i : Fin (k + 1)) :
    (0 : Fin (k + 20)) ≠ sCall k i ∧ sA k ≠ sCall k i ∧ sC k ≠ sCall k i ∧ sT k ≠ sCall k i :=
  ⟨(sCall_ne_fixed i).1.symm, (sCall_ne_fixed i).2.1.symm, (sCall_ne_fixed i).2.2.1.symm,
    (sCall_ne_fixed i).2.2.2.symm⟩
@[local simp] theorem sPair_ne_sUnpair (i : Fin 9) (j : Fin 6) : sPair k i ≠ sUnpair k j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem sPair_ne_sCall (i : Fin 9) (j : Fin (k + 1)) : sPair k i ≠ sCall k j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem sUnpair_ne_sCall (i : Fin 6) (j : Fin (k + 1)) : sUnpair k i ≠ sCall k j := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[local simp] theorem sUnpair_ne_sPair (j : Fin 6) (i : Fin 9) : sUnpair k j ≠ sPair k i :=
  (sPair_ne_sUnpair i j).symm
@[local simp] theorem sCall_ne_sPair (j : Fin (k + 1)) (i : Fin 9) : sCall k j ≠ sPair k i :=
  (sPair_ne_sCall i j).symm
@[local simp] theorem sCall_ne_sUnpair (j : Fin (k + 1)) (i : Fin 6) : sCall k j ≠ sUnpair k i :=
  (sUnpair_ne_sCall i j).symm
variable (Cf : Program (k + 1))
def rfindPairUp : Program (k + 20) :=
  seq (copy (sA k) (sPair k 0) (sT k))
    (seq (copy (sC k) (sPair k 1) (sT k)) (renameRegs (sPair k) pairMachine))
def rfindSeedCall : Program (k + 20) :=
  seq (copy (sPair k 2) (sCall k 0) (sT k))
    (seq (clear (sPair k 0)) (seq (clear (sPair k 1)) (clear (sPair k 2))))
def rfindBody : Program (k + 20) :=
  seq (rfindPairUp (k := k)) (seq (rfindSeedCall (k := k)) (renameRegs (sCall k) Cf))
def rfindLoop : Program (k + 20) :=
  rfindBody (k := k) Cf ++
    [Instr.dec (sCall k 0) ((rfindBody (k := k) Cf).length + 1)
        ((rfindBody (k := k) Cf).length + 3),
      Instr.dec (sCall k 0) ((rfindBody (k := k) Cf).length + 1)
        ((rfindBody (k := k) Cf).length + 2),
      Instr.inc (sC k) 0]
theorem length_rfindLoop :
    (rfindLoop (k := k) Cf).length = (rfindBody (k := k) Cf).length + 3 := by
  simp [rfindLoop]
def rfindSplit : Program (k + 20) :=
  seq (copy 0 (sUnpair k 0) (sT k)) (renameRegs (sUnpair k) unpairLoop)
def rfindSeed : Program (k + 20) :=
  seq (move (sUnpair k 1) (sA k)) (seq (move (sUnpair k 2) (sC k)) (clear 0))
def rfindFinish : Program (k + 20) := seq (clear (sA k)) (move (sC k) 0)
def rfindController : Program (k + 20) :=
  seq (rfindSplit (k := k))
    (seq (rfindSeed (k := k)) (seq (rfindLoop (k := k) Cf) (rfindFinish (k := k))))
variable {Cf}
def searchState (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sA k then a else if r = sC k then c else 0
def searchPaired (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sA k then a else if r = sC k then c
    else if r = sPair k 0 then a else if r = sPair k 1 then c
    else if r = sPair k 2 then Nat.pair a c else 0
def searchSeeded (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sA k then a else if r = sC k then c
    else if r = sCall k 0 then Nat.pair a c else 0
def searchAnswered (a c z : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sA k then a else if r = sC k then c
    else if r = sCall k 0 then z else 0
def searchPairA (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sPair k 0 then a
    else if r = sA k then a else if r = sC k then c else 0
def searchPairB (a c : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sPair k 1 then c else if r = sPair k 0 then a
    else if r = sA k then a else if r = sC k then c else 0
theorem searchPairB_comp_sPair (a c : ℕ) :
    searchPairB (k := k) a c ∘ sPair k = fun i => if i = 0 then a else if i = 1 then c else 0 := by
  funext i
  fin_cases i <;> simp [searchPairB, sPair_injective.eq_iff]
theorem run_rfindPairUp_copyA (a c : ℕ) :
    ∃ N, (∀ m < N, (run (copy (sA k) (sPair k 0) (sT k)) ⟨0, searchState a c⟩ m).pc <
        (copy (sA k) (sPair k 0) (sT k)).length) ∧
      run (copy (sA k) (sPair k 0) (sT k)) ⟨0, searchState a c⟩ N =
        ⟨(copy (sA k) (sPair k 0) (sT k)).length, searchPairA a c⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := sA k) (s := sPair k 0) (t := sT k) (by simp) (by simp) (by simp)
      (searchState (k := k) a c)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [searchState, searchPairA, sPair_injective.eq_iff]
theorem run_rfindPairUp_copyC (a c : ℕ) :
    ∃ N, (∀ m < N, (run (copy (sC k) (sPair k 1) (sT k)) ⟨0, searchPairA a c⟩ m).pc <
        (copy (sC k) (sPair k 1) (sT k)).length) ∧
      run (copy (sC k) (sPair k 1) (sT k)) ⟨0, searchPairA a c⟩ N =
        ⟨(copy (sC k) (sPair k 1) (sT k)).length, searchPairB a c⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    realises_copy (r := sC k) (s := sPair k 1) (t := sT k) (by simp) (by simp) (by simp)
      (searchPairA (k := k) a c)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [searchPairA, searchPairB, sPair_injective.eq_iff]
theorem run_rfindPairUp_pair (a c : ℕ) :
    ∃ N, (∀ m < N, (run (renameRegs (sPair k) pairMachine) ⟨0, searchPairB a c⟩ m).pc <
        (renameRegs (sPair k) pairMachine).length) ∧
      run (renameRegs (sPair k) pairMachine) ⟨0, searchPairB a c⟩ N =
        ⟨(renameRegs (sPair k) pairMachine).length, searchPaired a c⟩ := by
  obtain ⟨N, hin, hex⟩ :=
    (realises_pairMachine.renameRegs_blockState sPair_injective) (searchPairB (k := k) a c)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_of_not_mem _ _ (fun i => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_apply sPair_injective, searchPairB_comp_sPair]
    simp only [searchPaired]
    fin_cases i <;> simp [sPair_injective.eq_iff]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [searchPairB, searchPaired]
  · rw [blockState_of_not_mem _ _ (fun j => by simp)]; simp [searchPairB, searchPaired]
theorem run_rfindPairUp (a c : ℕ) :
    ∃ N, (∀ m < N, (run (rfindPairUp (k := k)) ⟨0, searchState a c⟩ m).pc <
        (rfindPairUp (k := k)).length) ∧
      run (rfindPairUp (k := k)) ⟨0, searchState a c⟩ N =
        ⟨(rfindPairUp (k := k)).length, searchPaired a c⟩ := by
  rw [rfindPairUp]
  obtain ⟨N1, i1, e1⟩ := run_rfindPairUp_copyA (k := k) a c
  obtain ⟨N2, i2, e2⟩ := run_rfindPairUp_copyC (k := k) a c
  obtain ⟨N3, i3, e3⟩ := run_rfindPairUp_pair (k := k) a c
  obtain ⟨j23, f23⟩ := join_exit i2 e2 i3 e3
  exact ⟨N1 + (N2 + N3), join_exit i1 e1 j23 f23⟩
theorem run_rfindSeedCall (a c : ℕ) :
    ∃ N, (∀ m < N, (run (rfindSeedCall (k := k)) ⟨0, searchPaired a c⟩ m).pc <
        (rfindSeedCall (k := k)).length) ∧
      run (rfindSeedCall (k := k)) ⟨0, searchPaired a c⟩ N =
        ⟨(rfindSeedCall (k := k)).length, searchSeeded a c⟩ := by
  rw [rfindSeedCall]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_copy (r := sPair k 2) (s := sCall k 0) (t := sT k)
        (by simp) (by simp) (by simp)).seq
      ((realises_clear (sPair k 0)).seq
        ((realises_clear (sPair k 1)).seq (realises_clear (sPair k 2)))))
      (searchPaired (k := k) a c)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · fin_cases i <;> simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
  · by_cases hi : i = 0
    · subst hi; simp [searchPaired, searchSeeded, sPair_injective.eq_iff]
    · simp [searchPaired, searchSeeded, sCall_injective.eq_iff, hi]
theorem callState_searchSeeded (a c z : ℕ) :
    callState (sCall k) (searchSeeded (k := k) a c) z = searchAnswered a c z := by
  classical
  funext r
  by_cases hrng : ∃ i, r = sCall k i
  · obtain ⟨i, rfl⟩ := hrng
    rw [callState_apply sCall_injective]
    by_cases hi : i = 0
    · subst hi; simp [searchAnswered]
    · rw [unaryConfig_of_ne hi]
      simp [searchAnswered, sCall_injective.eq_iff, hi]
  · push Not at hrng
    rw [callState_of_not_mem _ _ hrng]
    simp [searchSeeded, searchAnswered, hrng 0]
theorem run_rfindBody {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a c z : ℕ)
    (hz : z ∈ f (Nat.pair a c)) :
    ∃ N, (∀ m < N, (run (rfindBody (k := k) Cf) ⟨0, searchState a c⟩ m).pc <
        (rfindBody (k := k) Cf).length) ∧
      run (rfindBody (k := k) Cf) ⟨0, searchState a c⟩ N =
        ⟨(rfindBody (k := k) Cf).length, searchAnswered a c z⟩ := by
  rw [rfindBody]
  obtain ⟨N1, i1, e1⟩ := run_rfindPairUp (k := k) a c
  obtain ⟨N2, i2, e2⟩ := run_rfindSeedCall (k := k) a c
  obtain ⟨N3, i3, e3⟩ :=
    hf.call_exit sCall_injective (regs := searchSeeded (k := k) a c)
      (x := Nat.pair a c) (by simp [searchSeeded])
      (fun i hi => by simp [searchSeeded, sCall_injective.eq_iff, hi]) hz
  rw [callState_searchSeeded] at e3
  obtain ⟨j23, f23⟩ := join_exit i2 e2 i3 e3
  exact ⟨N1 + (N2 + N3), join_exit i1 e1 j23 f23⟩
private theorem getElem?_sBranch :
    (rfindLoop (k := k) Cf)[(rfindBody (k := k) Cf).length]? =
      some (Instr.dec (sCall k 0) ((rfindBody (k := k) Cf).length + 1)
        ((rfindBody (k := k) Cf).length + 3)) := by
  rw [rfindLoop, List.getElem?_append_right (Nat.le_refl _)]
  simp
private theorem getElem?_sDrain :
    (rfindLoop (k := k) Cf)[(rfindBody (k := k) Cf).length + 1]? =
      some (Instr.dec (sCall k 0) ((rfindBody (k := k) Cf).length + 1)
        ((rfindBody (k := k) Cf).length + 2)) := by
  rw [rfindLoop, List.getElem?_append_right (by omega)]
  simp
private theorem getElem?_sInc :
    (rfindLoop (k := k) Cf)[(rfindBody (k := k) Cf).length + 2]? =
      some (Instr.inc (sC k) 0) := by
  rw [rfindLoop, List.getElem?_append_right (by omega)]
  simp
private theorem run_body_in_loop {S : Fin (k + 20) → ℕ} {N : ℕ}
    (hin : ∀ m < N, (run (rfindBody (k := k) Cf) ⟨0, S⟩ m).pc <
      (rfindBody (k := k) Cf).length) (m : ℕ) (hm : m ≤ N) :
    run (rfindLoop (k := k) Cf) ⟨0, S⟩ m = run (rfindBody (k := k) Cf) ⟨0, S⟩ m := by
  rw [rfindLoop, run_append_of_lt (fun j hj => hin j (by omega))]
theorem run_rfindTurn_zero {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a c : ℕ)
    (hz : 0 ∈ f (Nat.pair a c)) :
    ∃ N, (∀ m < N, (run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ m).pc <
        (rfindLoop (k := k) Cf).length) ∧
      run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ N =
        ⟨(rfindLoop (k := k) Cf).length, searchState a c⟩ := by
  obtain ⟨N, hin, hex⟩ := run_rfindBody (k := k) hf a c 0 hz
  have hb : run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ N =
      ⟨(rfindBody (k := k) Cf).length, searchAnswered a c 0⟩ := by
    rw [run_body_in_loop hin N (Nat.le_refl _), hex]
  refine ⟨N + 1, fun j hj => ?_, ?_⟩
  · rcases (show j ≤ N by omega).lt_or_eq with hlt | rfl
    · rw [run_body_in_loop hin j (by omega), length_rfindLoop]
      have := hin j hlt
      omega
    · rw [hb, length_rfindLoop]
      exact show (rfindBody (k := k) Cf).length < (rfindBody (k := k) Cf).length + 3 by omega
  · rw [show N + 1 = N + 1 from rfl, run_add, hb, run_one,
      step_dec_zero (getElem?_sBranch (Cf := Cf)) (by simp [searchAnswered]), length_rfindLoop]
    refine congrArg _ (funext fun r => ?_)
    rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [searchAnswered, searchState]
theorem run_rfindTurn_ne {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a c z : ℕ)
    (hzm : z ∈ f (Nat.pair a c)) (hz : z ≠ 0) :
    ∃ N, 0 < N ∧ (∀ m < N, (run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ m).pc <
        (rfindLoop (k := k) Cf).length) ∧
      run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ N = ⟨0, searchState a (c + 1)⟩ := by
  obtain ⟨N, hin, hex⟩ := run_rfindBody (k := k) hf a c z hzm
  have hval : searchAnswered (k := k) a c z (sCall k 0) = z := by simp [searchAnswered]
  have hb : run (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩ N =
      ⟨(rfindBody (k := k) Cf).length, searchAnswered a c z⟩ := by
    rw [run_body_in_loop hin N (Nat.le_refl _), hex]
  have hstep : step (rfindLoop (k := k) Cf)
      ⟨(rfindBody (k := k) Cf).length, searchAnswered a c z⟩ =
      ⟨(rfindBody (k := k) Cf).length + 1,
        Function.update (searchAnswered (k := k) a c z) (sCall k 0) (z - 1)⟩ := by
    rw [step_dec_pos (getElem?_sBranch (Cf := Cf)) (by rw [hval]; exact hz), hval]
  have hdrain : run (rfindLoop (k := k) Cf)
      ⟨(rfindBody (k := k) Cf).length + 1,
        Function.update (searchAnswered (k := k) a c z) (sCall k 0) (z - 1)⟩ z =
      ⟨(rfindBody (k := k) Cf).length + 2,
        Function.update (searchAnswered (k := k) a c z) (sCall k 0) 0⟩ := by
    have h := run_drain (getElem?_sDrain (Cf := Cf))
      (Function.update (searchAnswered (k := k) a c z) (sCall k 0) (z - 1))
    rw [Function.update_self, Function.update_idem,
      show z - 1 + 1 = z from by omega] at h
    exact h
  refine ⟨N + (1 + (z + 1)), by omega, fun j hj => ?_, ?_⟩
  · rcases (show j ≤ N ∨ (N + 1 ≤ j ∧ j ≤ N + z) ∨ j = N + 1 + z by omega)
      with hle | ⟨h1, h2⟩ | rfl
    · rcases hle.lt_or_eq with hlt | rfl
      · rw [run_body_in_loop hin j (by omega), length_rfindLoop]
        have := hin j hlt
        omega
      · rw [hb, length_rfindLoop]
        exact show (rfindBody (k := k) Cf).length < (rfindBody (k := k) Cf).length + 3 by omega
    · rw [show j = N + 1 + (j - N - 1) by omega, run_add, run_add, run_one, hb, hstep,
        run_drain_partial (getElem?_sDrain (Cf := Cf)) _ (j - N - 1)
          (by rw [Function.update_self]; omega), length_rfindLoop]
      exact show (rfindBody (k := k) Cf).length + 1 <
        (rfindBody (k := k) Cf).length + 3 by omega
    · rw [show N + 1 + z = N + 1 + z from rfl, run_add, run_add, run_one, hb, hstep, hdrain,
        length_rfindLoop]
      exact show (rfindBody (k := k) Cf).length + 2 <
        (rfindBody (k := k) Cf).length + 3 by omega
  · rw [show N + (1 + (z + 1)) = N + 1 + z + 1 by omega, run_add, run_add, run_add,
      run_one, run_one, hb, hstep, hdrain, step_inc (getElem?_sInc (Cf := Cf))]
    refine congrArg _ (funext fun r => ?_)
    rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · simp [searchAnswered, searchState]
    · by_cases hi : i = 0
      · subst hi; simp [searchAnswered, searchState]
      · simp [searchAnswered, searchState, sCall_injective.eq_iff, hi]
theorem rfindLoop_call_dom {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a c : ℕ)
    (hh : Halts (rfindLoop (k := k) Cf) ⟨0, searchState a c⟩) : (f (Nat.pair a c)).Dom := by
  have hbody : Halts (rfindBody (k := k) Cf) ⟨0, searchState a c⟩ := by
    rw [rfindLoop] at hh
    exact halts_prefix_of_halts_append hh
  rw [rfindBody] at hbody
  obtain ⟨N1, i1, e1⟩ := run_rfindPairUp (k := k) a c
  have h1 := (halts_append_of_exits i1 (by rw [e1])).mp hbody
  rw [show (run (rfindPairUp (k := k)) ⟨0, searchState a c⟩ N1).regs =
    searchPaired a c from by rw [e1]] at h1
  obtain ⟨N2, i2, e2⟩ := run_rfindSeedCall (k := k) a c
  have h2 := (halts_append_of_exits i2 (by rw [e2])).mp h1
  rw [show (run (rfindSeedCall (k := k)) ⟨0, searchPaired a c⟩ N2).regs =
    searchSeeded a c from by rw [e2]] at h2
  exact (hf.call_halts_iff sCall_injective (regs := searchSeeded (k := k) a c)
    (x := Nat.pair a c) (by simp [searchSeeded])
    (fun i hi => by simp [searchSeeded, sCall_injective.eq_iff, hi])).mp h2
theorem rfindLoop_sound_at {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a m : ℕ) :
    ∀ N q, Halted (rfindLoop (k := k) Cf)
        (run (rfindLoop (k := k) Cf) ⟨0, searchState a (q + m)⟩ N) →
      ∃ d, 0 ∈ f (Nat.pair a (d + m)) ∧ q ≤ d ∧
        ∀ j, q ≤ j → j < d → ∃ z ∈ f (Nat.pair a (j + m)), z ≠ 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro q hN
    have hdom := rfindLoop_call_dom (k := k) hf a (q + m) ⟨N, hN⟩
    by_cases hz : (f (Nat.pair a (q + m))).get hdom = 0
    · exact ⟨q, hz ▸ Part.get_mem hdom, Nat.le_refl q,
        fun j h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
    · obtain ⟨steps, hpos, hin, hex⟩ :=
        run_rfindTurn_ne (k := k) hf a (q + m) _ (Part.get_mem hdom) hz
      have hle : steps ≤ N := by
        by_contra hlt
        exact absurd hN (Nat.not_le.mpr (hin N (Nat.not_le.mp hlt)))
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [run_add, hex] at hN
      have hnext : Halted (rfindLoop (k := k) Cf)
          (run (rfindLoop (k := k) Cf) ⟨0, searchState a (q + 1 + m)⟩ t) := by
        rw [show q + 1 + m = q + m + 1 from by omega]
        exact hN
      obtain ⟨d, hd0, hdq, hdj⟩ := ih t (by omega) (q + 1) hnext
      refine ⟨d, hd0, by omega, fun j h1 h2 => ?_⟩
      rcases (show j = q ∨ q + 1 ≤ j by omega) with rfl | h3
      · exact ⟨_, Part.get_mem hdom, hz⟩
      · exact hdj j h3 h2
theorem run_rfindFailures {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a m : ℕ) :
    ∀ q, (∀ j < q, ∃ z ∈ f (Nat.pair a (j + m)), z ≠ 0) →
      ∃ steps, (∀ s < steps, (run (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ s).pc <
          (rfindLoop (k := k) Cf).length) ∧
        run (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ steps =
          ⟨0, searchState a (q + m)⟩ := by
  intro q
  induction q with
  | zero =>
    intro _
    refine ⟨0, fun s hs => absurd hs (Nat.not_lt_zero s), ?_⟩
    rw [run_zero, show (0 : ℕ) + m = m from Nat.zero_add m]
  | succ q ih =>
    intro hfail
    obtain ⟨s1, i1, e1⟩ := ih (fun j hj => hfail j (by omega))
    obtain ⟨z, hz, hz0⟩ := hfail q (by omega)
    obtain ⟨s2, _, i2, e2⟩ := run_rfindTurn_ne (k := k) hf a (q + m) z hz hz0
    rw [show q + m + 1 = q + 1 + m from by omega] at e2
    exact ⟨s1 + s2, run_segment_trans i1 e1 i2 e2⟩
theorem run_rfindLoop {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a m y : ℕ)
    (hy : y ∈ rfindSem f a m) :
    ∃ N, (∀ s < N, (run (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ s).pc <
        (rfindLoop (k := k) Cf).length) ∧
      run (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ N =
        ⟨(rfindLoop (k := k) Cf).length, searchState a y⟩ := by
  obtain ⟨q, rfl, hq, hmin⟩ := mem_rfindSem.mp hy
  obtain ⟨s1, i1, e1⟩ := run_rfindFailures (k := k) hf a m q hmin
  obtain ⟨s2, i2, e2⟩ := run_rfindTurn_zero (k := k) hf a (q + m) hq
  exact ⟨s1 + s2, run_segment_trans i1 e1 i2 e2⟩
theorem rfindLoop_halts_iff {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) (a m : ℕ) :
    Halts (rfindLoop (k := k) Cf) ⟨0, searchState a m⟩ ↔ (rfindSem f a m).Dom := by
  constructor
  · rintro ⟨N, hN⟩
    have hN' : Halted (rfindLoop (k := k) Cf)
        (run (rfindLoop (k := k) Cf) ⟨0, searchState a (0 + m)⟩ N) := by
      rw [show (0 : ℕ) + m = m from Nat.zero_add m]
      exact hN
    obtain ⟨d, hd0, _, hdj⟩ := rfindLoop_sound_at (k := k) hf a m N 0 hN'
    exact Part.dom_iff_mem.mpr ⟨d + m,
      mem_rfindSem.mpr ⟨d, rfl, hd0, fun j hj => hdj j (Nat.zero_le j) hj⟩⟩
  · intro hd
    obtain ⟨N, _, hex⟩ :=
      run_rfindLoop (k := k) hf a m ((rfindSem f a m).get hd) (Part.get_mem hd)
    exact ⟨N, by rw [hex]; exact Nat.le_refl _⟩
def rfindCtlA (x : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sUnpair k 0 then x else if r = 0 then x else 0
def rfindCtlB (x : ℕ) : Fin (k + 20) → ℕ :=
  fun r => if r = sUnpair k 1 then x.unpair.1 else if r = sUnpair k 2 then x.unpair.2
    else if r = 0 then x else 0
theorem run_rfindSplit (x : ℕ) :
    ∃ N, (∀ m < N, (run (rfindSplit (k := k)) ⟨0, unaryConfig (k + 19) x⟩ m).pc <
        (rfindSplit (k := k)).length) ∧
      run (rfindSplit (k := k)) ⟨0, unaryConfig (k + 19) x⟩ N =
        ⟨(rfindSplit (k := k)).length, rfindCtlB x⟩ := by
  rw [rfindSplit]
  obtain ⟨N1, i1, e1⟩ :=
    realises_copy (r := (0 : Fin (k + 20))) (s := sUnpair k 0) (t := sT k)
      (by simp) (by simp) (by simp) (unaryConfig (k + 19) x)
  have e1' : run (copy 0 (sUnpair k 0) (sT k)) ⟨0, unaryConfig (k + 19) x⟩ N1 =
      ⟨(copy 0 (sUnpair k 0) (sT k)).length, rfindCtlA x⟩ := by
    rw [e1]
    refine congrArg _ (funext fun r => ?_)
    rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [unaryConfig, rfindCtlA, sUnpair_injective.eq_iff]
  obtain ⟨N2, hu2, hu3⟩ := run_unpairLoop x
  obtain ⟨i2, e2⟩ :=
    run_renameRegs_of_exit sUnpair_injective hu2 hu3 (regs := rfindCtlA (k := k) x)
      (fun i => by
        rcases (show i = 0 ∨ i ≠ 0 by tauto) with rfl | hi
        · simp [rfindCtlA, unaryConfig]
        · simp [rfindCtlA, unaryConfig, sUnpair_injective.eq_iff, hi])
  have e2' : run (renameRegs (sUnpair k) unpairLoop) ⟨0, rfindCtlA x⟩ N2 =
      ⟨(renameRegs (sUnpair k) unpairLoop).length, rfindCtlB x⟩ := by
    rw [e2]
    refine congrArg _ (funext fun r => ?_)
    rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (sUnpair_ne_fixed i).1 hi)]
      simp [rfindCtlA, rfindCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (sUnpair_ne_fixed i).2.1 hi)]
      simp [rfindCtlA, rfindCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (sUnpair_ne_fixed i).2.2.1 hi)]
      simp [rfindCtlA, rfindCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact (sUnpair_ne_fixed i).2.2.2 hi)]
      simp [rfindCtlA, rfindCtlB]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨j, hj⟩; exact (sUnpair_ne_sPair j i) hj)]
      simp [rfindCtlA, rfindCtlB]
    · rw [sUnpair_injective.extend_apply]
      simp only [rfindCtlB]
      fin_cases i <;> simp [sUnpair_injective.eq_iff]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨j, hj⟩; exact (sUnpair_ne_sCall j i) hj)]
      simp [rfindCtlA, rfindCtlB]
  exact ⟨N1 + N2, join_exit i1 e1' i2 e2'⟩
theorem run_rfindSeed (x : ℕ) :
    ∃ N, (∀ m < N, (run (rfindSeed (k := k)) ⟨0, rfindCtlB x⟩ m).pc <
        (rfindSeed (k := k)).length) ∧
      run (rfindSeed (k := k)) ⟨0, rfindCtlB x⟩ N =
        ⟨(rfindSeed (k := k)).length, searchState x.unpair.1 x.unpair.2⟩ := by
  rw [rfindSeed]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_move (r := sUnpair k 1) (s := sA k) (by simp)).seq
      ((realises_move (r := sUnpair k 2) (s := sC k) (by simp)).seq
        (realises_clear (0 : Fin (k + 20))))) (rfindCtlB (k := k) x)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · fin_cases i <;> simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
  · simp [rfindCtlB, searchState, sUnpair_injective.eq_iff]
theorem run_rfindFinish (a y : ℕ) :
    ∃ N, (∀ m < N, (run (rfindFinish (k := k)) ⟨0, searchState a y⟩ m).pc <
        (rfindFinish (k := k)).length) ∧
      run (rfindFinish (k := k)) ⟨0, searchState a y⟩ N =
        ⟨(rfindFinish (k := k)).length, unaryConfig (k + 19) y⟩ := by
  rw [rfindFinish]
  obtain ⟨N, hin, hex⟩ :=
    ((realises_clear (sA k)).seq
      (realises_move (r := sC k) (s := (0 : Fin (k + 20))) (by simp)))
      (searchState (k := k) a y)
  refine ⟨N, hin, ?_⟩
  rw [hex]
  clear hex hin
  refine congrArg _ (funext fun r => ?_)
  rcases sLayout_cases r with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [searchState, unaryConfig]
theorem CleanPartComputesUnary.rfind' {f : ℕ →. ℕ} (hf : CleanPartComputesUnary Cf f) :
    CleanPartComputesUnary (rfindController (k := k) Cf)
      fun x => rfindSem f x.unpair.1 x.unpair.2 := by
  intro x
  refine ⟨fun y hy => ?_, fun hh => ?_⟩
  · obtain ⟨N1, i1, e1⟩ := run_rfindSplit (k := k) x
    obtain ⟨N2, i2, e2⟩ := run_rfindSeed (k := k) x
    obtain ⟨N3, i3, e3⟩ := run_rfindLoop (k := k) hf x.unpair.1 x.unpair.2 y hy
    obtain ⟨N4, i4, e4⟩ := run_rfindFinish (k := k) x.unpair.1 y
    obtain ⟨j34, f34⟩ := join_exit i3 e3 i4 e4
    obtain ⟨j234, f234⟩ := join_exit i2 e2 j34 f34
    exact ⟨N1 + (N2 + (N3 + N4)), join_exit i1 e1 j234 f234⟩
  · obtain ⟨N1, i1, e1⟩ := run_rfindSplit (k := k) x
    have h1 := (halts_append_of_exits i1 (by rw [e1])).mp hh
    rw [show (run (rfindSplit (k := k)) ⟨0, unaryConfig (k + 19) x⟩ N1).regs =
      rfindCtlB x from by rw [e1]] at h1
    obtain ⟨N2, i2, e2⟩ := run_rfindSeed (k := k) x
    have h2 := (halts_append_of_exits i2 (by rw [e2])).mp h1
    rw [show (run (rfindSeed (k := k)) ⟨0, rfindCtlB x⟩ N2).regs =
      searchState x.unpair.1 x.unpair.2 from by rw [e2]] at h2
    exact (rfindLoop_halts_iff (k := k) hf x.unpair.1 x.unpair.2).mp
      (halts_prefix_of_halts_append h2)
theorem CleanPartComputesUnary.codeRfind {cf : Code} (hf : CleanPartComputesUnary Cf cf.eval) :
    CleanPartComputesUnary (rfindController (k := k) Cf) (Code.rfind' cf).eval :=
  (CleanPartComputesUnary.rfind' (k := k) hf).congr fun x => (eval_rfind_unpair cf x).symm
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.CodeMachine
section
namespace Hilbert10
namespace RegisterMachine
open Nat.Partrec (Code)
theorem exists_cleanMachine (c : Code) :
    ∃ (k : ℕ) (P : Program (k + 1)), CleanPartComputesUnary P c.eval := by
  induction c with
  | zero =>
    exact ⟨0, zeroMachine 0, computesUnary_zeroMachine.toPart.toClean.congr fun x => rfl⟩
  | succ =>
    exact ⟨0, succMachine 0, computesUnary_succMachine.toPart.toClean.congr fun x => rfl⟩
  | left => exact ⟨5, leftMachine, cleanPartComputesUnary_leftMachine.congr fun x => rfl⟩
  | right => exact ⟨5, rightMachine, cleanPartComputesUnary_rightMachine.congr fun x => rfl⟩
  | pair cf cg ihf ihg =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    obtain ⟨kg, Pg, hg⟩ := ihg
    exact ⟨kf + kg + 12, _, hf.codePair hg⟩
  | comp cf cg ihf ihg =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    obtain ⟨kg, Pg, hg⟩ := ihg
    have hf' := hf.widen (k' := max kf kg)
      (σ := Fin.castLE (by omega)) (Fin.castLE_injective _) (by simp)
    have hg' := hg.widen (k' := max kf kg)
      (σ := Fin.castLE (by omega)) (Fin.castLE_injective _) (by simp)
    exact ⟨max kf kg, _, (hg'.comp hf').congr fun x => rfl⟩
  | prec cf cg ihf ihg =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    obtain ⟨kg, Pg, hg⟩ := ihg
    exact ⟨kf + kg + 31, _, CleanPartComputesUnary.codePrec (k := kf) (k' := kg) Pf Pg hf hg⟩
  | rfind' cf ihf =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    exact ⟨kf + 19, _, CleanPartComputesUnary.codeRfind hf⟩
theorem exists_machine_graph (c : Code) :
    ∃ (k : ℕ) (P : Program (k + 1)), ∀ x y, Accepts P x y ↔ y ∈ c.eval x := by
  obtain ⟨k, P, h⟩ := exists_cleanMachine c
  exact ⟨k, P, fun x y => h.accepts_iff x y⟩
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.ConfigCoding
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
def configField (w code i : ℕ) : ℕ := code / (2 ^ w) ^ i % 2 ^ w
theorem configField_zero (w x : ℕ) : configField w x 0 = x % 2 ^ w := by
  simp [configField]
theorem configField_succ (w x i : ℕ) : configField w x (i + 1) = configField w (x / 2 ^ w) i := by
  rw [configField, configField, Nat.div_div_eq_div_mul,
    show (2 ^ w) ^ (i + 1) = 2 ^ w * (2 ^ w) ^ i by ring]
theorem configField_lt (w x i : ℕ) : configField w x i < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)
theorem configField_of_mod {w x i j : ℕ} (hj : j < i) :
    configField w (x % (2 ^ w) ^ i) j = configField w x j := by
  have key : ∀ y : ℕ, configField w y j = y % (2 ^ w) ^ (j + 1) / (2 ^ w) ^ j := by
    intro y
    rw [configField, show (2 ^ w) ^ (j + 1) = (2 ^ w) ^ j * 2 ^ w by ring,
      Nat.mod_mul_right_div_self]
  rw [key, key, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hj)]
theorem configField_div {w x i j : ℕ} (h : i < j) :
    configField w (x / (2 ^ w) ^ (i + 1)) (j - (i + 1)) = configField w x j := by
  rw [configField, configField, Nat.div_div_eq_div_mul, ← pow_add,
    show i + 1 + (j - (i + 1)) = j by omega]
def setField (w code i value : ℕ) : ℕ :=
  code % (2 ^ w) ^ i + value * (2 ^ w) ^ i + code / (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (i + 1)
theorem setField_eq (w code i value : ℕ) :
    setField w code i value
      = code % (2 ^ w) ^ i + (value + code / (2 ^ w) ^ (i + 1) * 2 ^ w) * (2 ^ w) ^ i := by
  rw [setField, show (2 ^ w) ^ (i + 1) = (2 ^ w) ^ i * 2 ^ w by ring]
  ring
theorem setField_mod (w code i value : ℕ) :
    setField w code i value % (2 ^ w) ^ i = code % (2 ^ w) ^ i := by
  rw [setField_eq, Nat.add_mul_mod_self_right, Nat.mod_mod_of_dvd _ dvd_rfl]
theorem setField_div {w code i value : ℕ} (hv : value < 2 ^ w) :
    setField w code i value / (2 ^ w) ^ (i + 1) = code / (2 ^ w) ^ (i + 1) := by
  have hlow : code % (2 ^ w) ^ i + value * (2 ^ w) ^ i < (2 ^ w) ^ (i + 1) := by
    calc code % (2 ^ w) ^ i + value * (2 ^ w) ^ i
        < (2 ^ w) ^ i + value * (2 ^ w) ^ i :=
          by have := Nat.mod_lt code (y := (2 ^ w) ^ i) (pow_pos (Nat.two_pow_pos w) i); omega
      _ = (value + 1) * (2 ^ w) ^ i := by ring
      _ ≤ 2 ^ w * (2 ^ w) ^ i := Nat.mul_le_mul_right _ hv
      _ = (2 ^ w) ^ (i + 1) := by ring
  rw [show setField w code i value
      = code % (2 ^ w) ^ i + value * (2 ^ w) ^ i
        + code / (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (i + 1) from rfl,
    Nat.add_mul_div_right _ _ (pow_pos (Nat.two_pow_pos w) (i + 1)), Nat.div_eq_of_lt hlow,
    Nat.zero_add]
theorem configField_setField_self {w code i value : ℕ} (hv : value < 2 ^ w) :
    configField w (setField w code i value) i = value := by
  rw [configField, setField_eq,
    Nat.add_mul_div_right _ _ (pow_pos (Nat.two_pow_pos w) i),
    Nat.div_eq_of_lt (Nat.mod_lt code (y := (2 ^ w) ^ i) (pow_pos (Nat.two_pow_pos w) i)),
    Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
theorem configField_setField_of_ne {w code i value j : ℕ} (hv : value < 2 ^ w) (hj : j ≠ i) :
    configField w (setField w code i value) j = configField w code j := by
  rcases Nat.lt_or_ge j i with h | h
  · rw [← configField_of_mod h, setField_mod, configField_of_mod h]
  · have h : i < j := by omega
    rw [← configField_div h, setField_div hv, configField_div h]
theorem setField_lt {w n code i value : ℕ} (hc : code < (2 ^ w) ^ n) (hi : i < n)
    (hv : value < 2 ^ w) : setField w code i value < (2 ^ w) ^ n := by
  have hlow : code % (2 ^ w) ^ i + value * (2 ^ w) ^ i < (2 ^ w) ^ (i + 1) := by
    calc code % (2 ^ w) ^ i + value * (2 ^ w) ^ i
        < (2 ^ w) ^ i + value * (2 ^ w) ^ i :=
          by have := Nat.mod_lt code (y := (2 ^ w) ^ i) (pow_pos (Nat.two_pow_pos w) i); omega
      _ = (value + 1) * (2 ^ w) ^ i := by ring
      _ ≤ 2 ^ w * (2 ^ w) ^ i := Nat.mul_le_mul_right _ hv
      _ = (2 ^ w) ^ (i + 1) := by ring
  have hhigh : code / (2 ^ w) ^ (i + 1) < (2 ^ w) ^ (n - (i + 1)) := by
    refine Nat.div_lt_of_lt_mul ?_
    calc code < (2 ^ w) ^ n := hc
      _ = (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (n - (i + 1)) := by
          rw [← pow_add]; congr 1; omega
  calc setField w code i value
      = code % (2 ^ w) ^ i + value * (2 ^ w) ^ i
        + code / (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (i + 1) := rfl
    _ < (2 ^ w) ^ (i + 1) + code / (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (i + 1) := by omega
    _ = (code / (2 ^ w) ^ (i + 1) + 1) * (2 ^ w) ^ (i + 1) := by ring
    _ ≤ (2 ^ w) ^ (n - (i + 1)) * (2 ^ w) ^ (i + 1) := Nat.mul_le_mul_right _ hhigh
    _ = (2 ^ w) ^ n := by rw [← pow_add]; congr 1; omega
def fieldsCode (w : ℕ) : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => f 0 + 2 ^ w * fieldsCode w (f ∘ Fin.succ)
theorem fieldsCode_succ (w n : ℕ) (f : Fin (n + 1) → ℕ) :
    fieldsCode w f = f 0 + 2 ^ w * fieldsCode w (f ∘ Fin.succ) := rfl
theorem fieldsCode_lt {w : ℕ} : ∀ {n : ℕ} {f : Fin n → ℕ}, (∀ i, f i < 2 ^ w) →
    fieldsCode w f < (2 ^ w) ^ n := by
  intro n
  induction n with
  | zero => intro f _; simp [fieldsCode]
  | succ n ih =>
    intro f hf
    have hrest : fieldsCode w (f ∘ Fin.succ) < (2 ^ w) ^ n := ih fun i => hf i.succ
    calc fieldsCode w f = f 0 + 2 ^ w * fieldsCode w (f ∘ Fin.succ) := rfl
      _ < 2 ^ w + 2 ^ w * fieldsCode w (f ∘ Fin.succ) := by have := hf 0; omega
      _ = 2 ^ w * (fieldsCode w (f ∘ Fin.succ) + 1) := by ring
      _ ≤ 2 ^ w * (2 ^ w) ^ n := Nat.mul_le_mul_left _ hrest
      _ = (2 ^ w) ^ (n + 1) := by ring
@[simp] theorem fieldsCode_const_zero (w : ℕ) : ∀ {n : ℕ}, fieldsCode w (fun _ : Fin n => 0) = 0
  | 0 => rfl
  | n + 1 => by
    rw [fieldsCode_succ, show ((fun _ : Fin (n + 1) => 0) ∘ Fin.succ) = fun _ : Fin n => 0 from rfl,
      fieldsCode_const_zero w]
    simp
theorem field_fieldsCode {w : ℕ} : ∀ {n : ℕ} {f : Fin n → ℕ}, (∀ i, f i < 2 ^ w) →
    ∀ i : Fin n, configField w (fieldsCode w f) i = f i := by
  intro n
  induction n with
  | zero => intro f _ i; exact i.elim0
  | succ n ih =>
    intro f hf i
    refine Fin.cases ?_ ?_ i
    · rw [show ((0 : Fin (n + 1)) : ℕ) = 0 from rfl, fieldsCode_succ, configField_zero,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · intro j
      rw [Fin.val_succ, configField_succ, fieldsCode_succ,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt (hf 0), Nat.zero_add]
      exact ih (fun i => hf i.succ) j
theorem fieldsCode_configField {w : ℕ} : ∀ {n z : ℕ}, z < (2 ^ w) ^ n →
    fieldsCode w (fun i : Fin n => configField w z i) = z := by
  intro n
  induction n with
  | zero => intro z hz; simp only [pow_zero] at hz; simpa [fieldsCode] using (by omega : 0 = z)
  | succ n ih =>
    intro z hz
    have hz' : z / 2 ^ w < (2 ^ w) ^ n := by
      refine Nat.div_lt_of_lt_mul ?_
      calc z < (2 ^ w) ^ (n + 1) := hz
        _ = 2 ^ w * (2 ^ w) ^ n := by ring
    rw [fieldsCode_succ,
      show ((fun i : Fin (n + 1) => configField w z i) ∘ Fin.succ)
          = fun i : Fin n => configField w (z / 2 ^ w) i from by
        funext i; simp only [Function.comp_apply, Fin.val_succ]; exact configField_succ w z i,
      ih hz', show ((0 : Fin (n + 1)) : ℕ) = 0 from rfl, configField_zero]
    exact Nat.mod_add_div z (2 ^ w)
theorem eq_of_configField_eq {w n x y : ℕ} (hx : x < (2 ^ w) ^ n) (hy : y < (2 ^ w) ^ n)
    (h : ∀ i < n, configField w x i = configField w y i) : x = y := by
  rw [← fieldsCode_configField hx, ← fieldsCode_configField hy]
  exact congrArg _ (funext fun i => h i i.isLt)
def configCode (w : ℕ) (c : Config k) : ℕ := fieldsCode w (@Fin.cons k (fun _ => ℕ) c.pc c.regs)
def FitsConfig (w : ℕ) (c : Config k) : Prop := c.pc < 2 ^ w ∧ ∀ r, c.regs r < 2 ^ w
theorem configFields_lt {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    ∀ i : Fin (k + 1), @Fin.cons k (fun _ => ℕ) c.pc c.regs i < 2 ^ w := by
  intro i
  refine Fin.cases ?_ ?_ i
  · simpa using h.1
  · intro r; simpa using h.2 r
theorem field_configCode_zero {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configField w (configCode w c) 0 = c.pc := by
  have := field_fieldsCode (configFields_lt h) 0
  simpa [configCode] using this
theorem field_configCode_succ {w : ℕ} {c : Config k} (h : FitsConfig w c) (r : Fin k) :
    configField w (configCode w c) ((r : ℕ) + 1) = c.regs r := by
  have := field_fieldsCode (configFields_lt h) r.succ
  simpa [configCode] using this
theorem configCode_lt {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configCode w c < (2 ^ w) ^ (k + 1) :=
  fieldsCode_lt (configFields_lt h)
theorem configCode_lt_two_pow {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configCode w c < 2 ^ (w * (k + 1)) := by
  rw [pow_mul]; exact configCode_lt h
theorem configCode_injective {w : ℕ} {c₁ c₂ : Config k} (h₁ : FitsConfig w c₁)
    (h₂ : FitsConfig w c₂) (h : configCode w c₁ = configCode w c₂) : c₁ = c₂ := by
  have hpc : c₁.pc = c₂.pc := by
    rw [← field_configCode_zero h₁, ← field_configCode_zero h₂, h]
  have hregs : c₁.regs = c₂.regs := by
    funext r
    rw [← field_configCode_succ h₁ r, ← field_configCode_succ h₂ r, h]
  obtain ⟨p₁, r₁⟩ := c₁
  obtain ⟨p₂, r₂⟩ := c₂
  simp only [Config.mk.injEq]
  exact ⟨hpc, hregs⟩
theorem index_cases {i : ℕ} (hi : i < k + 1) : i = 0 ∨ ∃ r : Fin k, (r : ℕ) + 1 = i := by
  cases i with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr ⟨⟨n, by omega⟩, rfl⟩
theorem configCode_setPc {w : ℕ} {c : Config k} (h : FitsConfig w c) {j : ℕ} (hj : j < 2 ^ w) :
    configCode w (⟨j, c.regs⟩ : Config k) = setField w (configCode w c) 0 j := by
  have hfit : FitsConfig w (⟨j, c.regs⟩ : Config k) := ⟨hj, h.2⟩
  refine eq_of_configField_eq (configCode_lt hfit)
    (setField_lt (configCode_lt h) (Nat.succ_pos k) hj) ?_
  intro i hi
  rcases index_cases hi with rfl | ⟨r, rfl⟩
  · rw [field_configCode_zero hfit, configField_setField_self hj]
  · rw [field_configCode_succ hfit r, configField_setField_of_ne hj (by omega),
      field_configCode_succ h r]
theorem configCode_update {w : ℕ} {c : Config k} (h : FitsConfig w c) {j : ℕ} (hj : j < 2 ^ w)
    (r : Fin k) {v : ℕ} (hv : v < 2 ^ w) :
    configCode w (⟨j, Function.update c.regs r v⟩ : Config k)
      = setField w (setField w (configCode w c) 0 j) ((r : ℕ) + 1) v := by
  have hfit : FitsConfig w (⟨j, Function.update c.regs r v⟩ : Config k) := by
    refine ⟨hj, fun s => ?_⟩
    rcases eq_or_ne s r with rfl | hs
    · simpa using hv
    · simpa [Function.update_of_ne hs] using h.2 s
  have hr : (r : ℕ) + 1 < k + 1 := by have := r.isLt; omega
  refine eq_of_configField_eq (configCode_lt hfit)
    (setField_lt (setField_lt (configCode_lt h) (Nat.succ_pos k) hj) hr hv) ?_
  intro i hi
  rcases index_cases hi with rfl | ⟨s, rfl⟩
  · rw [field_configCode_zero hfit, configField_setField_of_ne hv (by omega),
      configField_setField_self hj]
  · rw [field_configCode_succ hfit s]
    rcases eq_or_ne s r with rfl | hs
    · rw [configField_setField_self hv]
      simp
    · have hsr : (s : ℕ) ≠ (r : ℕ) := fun hh => hs (Fin.ext hh)
      rw [configField_setField_of_ne hv (by omega), configField_setField_of_ne hj (by omega),
        field_configCode_succ h s]
      simp [Function.update_of_ne hs]
def decodeConfig (w z : ℕ) : Config k :=
  ⟨configField w z 0, fun r => configField w z ((r : ℕ) + 1)⟩
theorem fits_decodeConfig {w z : ℕ} : FitsConfig w (decodeConfig (k := k) w z) :=
  ⟨configField_lt w z 0, fun r => configField_lt w z ((r : ℕ) + 1)⟩
theorem configCode_decodeConfig {w z : ℕ} (hz : z < 2 ^ (w * (k + 1))) :
    configCode w (decodeConfig (k := k) w z) = z := by
  rw [pow_mul] at hz
  rw [configCode,
    show @Fin.cons k (fun _ => ℕ) (decodeConfig (k := k) w z).pc (decodeConfig (k := k) w z).regs
        = fun i : Fin (k + 1) => configField w z i from by
      funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro r; rw [Fin.cons_succ, Fin.val_succ]; rfl]
  exact fieldsCode_configField hz
theorem decodeConfig_configCode {w : ℕ} {c : Config k} (hc : FitsConfig w c) :
    decodeConfig w (configCode w c) = c := by
  obtain ⟨p, r⟩ := c
  simp only [decodeConfig, Config.mk.injEq]
  exact ⟨field_configCode_zero hc, funext fun s => field_configCode_succ hc s⟩
def Instr.EncodedStep (w p : ℕ) : Instr k → ℕ → ℕ → Prop
  | .inc r j => fun b a =>
      configField w b 0 = p ∧ j < 2 ^ w ∧ configField w b ((r : ℕ) + 1) + 1 < 2 ^ w ∧
        a = setField w (setField w b 0 j) ((r : ℕ) + 1) (configField w b ((r : ℕ) + 1) + 1)
  | .dec r jpos jzero => fun b a =>
      configField w b 0 = p ∧
        ((configField w b ((r : ℕ) + 1) = 0 ∧ jzero < 2 ^ w ∧ a = setField w b 0 jzero) ∨
          (0 < configField w b ((r : ℕ) + 1) ∧ jpos < 2 ^ w ∧
            a = setField w (setField w b 0 jpos) ((r : ℕ) + 1)
              (configField w b ((r : ℕ) + 1) - 1)))
def encodedStepFrom (w : ℕ) : ℕ → Program k → ℕ → ℕ → Prop
  | _, [], _, _ => False
  | p, I :: rest, b, a => I.EncodedStep w p b a ∨ encodedStepFrom w (p + 1) rest b a
def EncodedStep (P : Program k) (w b a : ℕ) : Prop := encodedStepFrom w 0 P b a
theorem encodedStepFrom_iff (w : ℕ) : ∀ (L : Program k) (p b a : ℕ),
    encodedStepFrom w p L b a ↔ ∃ q, ∃ _ : q < L.length, (L[q]).EncodedStep w (p + q) b a := by
  intro L
  induction L with
  | nil => intro p b a; simp [encodedStepFrom]
  | cons I rest ih =>
    intro p b a
    rw [show encodedStepFrom w p (I :: rest) b a
        = (I.EncodedStep w p b a ∨ encodedStepFrom w (p + 1) rest b a) from rfl, ih]
    constructor
    · rintro (hI | ⟨q, hq, hstep⟩)
      · exact ⟨0, by simp, by simpa using hI⟩
      · exact ⟨q + 1, by simpa using hq, by simpa [Nat.add_assoc, Nat.add_comm 1 q] using hstep⟩
    · rintro ⟨q, hq, hstep⟩
      cases q with
      | zero => exact Or.inl (by simpa using hstep)
      | succ q =>
        refine Or.inr ⟨q, by simpa using hq, ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 q] using hstep
theorem encodedStep_iff_exists {P : Program k} {w b a : ℕ} :
    EncodedStep P w b a ↔ ∃ q, ∃ _ : q < P.length, (P[q]).EncodedStep w q b a := by
  rw [EncodedStep]
  simpa using encodedStepFrom_iff w P 0 b a
theorem instr_encodedStep_iff {P : Program k} {w : ℕ} {c : Config k} {z : ℕ}
    (hc : FitsConfig w c) (hpc : c.pc < P.length) :
    (P[c.pc]'hpc).EncodedStep w c.pc (configCode w c) z ↔
      FitsConfig w (step P c) ∧ z = configCode w (step P c) := by
  have hstep : step P c = (P[c.pc]'hpc).exec c.regs :=
    step_of_getElem? (List.getElem?_eq_getElem hpc)
  have hpc0 : configField w (configCode w c) 0 = c.pc := field_configCode_zero hc
  rcases hI : (P[c.pc]'hpc) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩
  ·
    have hexec : step P c = ⟨j, Function.update c.regs r (c.regs r + 1)⟩ := by
      rw [hstep, hI]; rfl
    have hreg : configField w (configCode w c) ((r : ℕ) + 1) = c.regs r :=
      field_configCode_succ hc r
    have hE : Instr.EncodedStep w c.pc (Instr.inc r j) (configCode w c) z ↔
        (j < 2 ^ w ∧ c.regs r + 1 < 2 ^ w ∧
          z = setField w (setField w (configCode w c) 0 j) ((r : ℕ) + 1) (c.regs r + 1)) := by
      rw [show Instr.EncodedStep w c.pc (Instr.inc r j) (configCode w c) z
          = (configField w (configCode w c) 0 = c.pc ∧ j < 2 ^ w ∧
              configField w (configCode w c) ((r : ℕ) + 1) + 1 < 2 ^ w ∧
              z = setField w (setField w (configCode w c) 0 j) ((r : ℕ) + 1)
                (configField w (configCode w c) ((r : ℕ) + 1) + 1)) from rfl, hreg]
      exact and_iff_right hpc0
    rw [hE, hexec]
    constructor
    · rintro ⟨hj, hv, hz⟩
      refine ⟨⟨hj, fun s => ?_⟩, by rw [hz, configCode_update hc hj r hv]⟩
      rcases eq_or_ne s r with rfl | hs
      · simpa using hv
      · simpa [Function.update_of_ne hs] using hc.2 s
    · rintro ⟨hfit, hz⟩
      have hj : j < 2 ^ w := hfit.1
      have hv : c.regs r + 1 < 2 ^ w := by simpa using hfit.2 r
      exact ⟨hj, hv, by rw [hz, configCode_update hc hj r hv]⟩
  ·
    have hreg : configField w (configCode w c) ((r : ℕ) + 1) = c.regs r :=
      field_configCode_succ hc r
    have hE : Instr.EncodedStep w c.pc (Instr.dec r jpos jzero) (configCode w c) z ↔
        ((c.regs r = 0 ∧ jzero < 2 ^ w ∧ z = setField w (configCode w c) 0 jzero) ∨
          (0 < c.regs r ∧ jpos < 2 ^ w ∧
            z = setField w (setField w (configCode w c) 0 jpos) ((r : ℕ) + 1)
              (c.regs r - 1))) := by
      rw [show Instr.EncodedStep w c.pc (Instr.dec r jpos jzero) (configCode w c) z
          = (configField w (configCode w c) 0 = c.pc ∧
              ((configField w (configCode w c) ((r : ℕ) + 1) = 0 ∧ jzero < 2 ^ w ∧
                  z = setField w (configCode w c) 0 jzero) ∨
                (0 < configField w (configCode w c) ((r : ℕ) + 1) ∧ jpos < 2 ^ w ∧
                  z = setField w (setField w (configCode w c) 0 jpos) ((r : ℕ) + 1)
                    (configField w (configCode w c) ((r : ℕ) + 1) - 1)))) from rfl,
        hreg]
      exact and_iff_right hpc0
    rw [hE]
    rcases Nat.eq_zero_or_pos (c.regs r) with hz | hz
    · have hexec : step P c = ⟨jzero, c.regs⟩ := by rw [hstep, hI]; simp [Instr.exec, hz]
      rw [hexec]
      constructor
      · rintro (⟨-, hj, h⟩ | ⟨h, -, -⟩)
        · exact ⟨⟨hj, hc.2⟩, by rw [h, configCode_setPc hc hj]⟩
        · omega
      · rintro ⟨hfit, h⟩
        exact Or.inl ⟨hz, hfit.1, by rw [h, configCode_setPc hc hfit.1]⟩
    · have hexec : step P c = ⟨jpos, Function.update c.regs r (c.regs r - 1)⟩ := by
        rw [hstep, hI]; simp [Instr.exec, Nat.ne_of_gt hz]
      have hv : c.regs r - 1 < 2 ^ w := by have := hc.2 r; omega
      rw [hexec]
      constructor
      · rintro (⟨h, -, -⟩ | ⟨-, hj, h⟩)
        · omega
        · refine ⟨⟨hj, fun s => ?_⟩, by rw [h, configCode_update hc hj r hv]⟩
          rcases eq_or_ne s r with rfl | hs
          · simpa using hv
          · simpa [Function.update_of_ne hs] using hc.2 s
      · rintro ⟨hfit, h⟩
        exact Or.inr ⟨hz, hfit.1, by rw [h, configCode_update hc hfit.1 r hv]⟩
theorem encodedStep_iff {P : Program k} {w : ℕ} {c : Config k} {z : ℕ}
    (hc : FitsConfig w c) (hpc : c.pc < P.length) :
    EncodedStep P w (configCode w c) z ↔
      FitsConfig w (step P c) ∧ z = configCode w (step P c) := by
  rw [encodedStep_iff_exists]
  constructor
  · rintro ⟨q, hq, hstep⟩
    have hqc : q = c.pc := by
      rcases hI : (P[q]'hq) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩ <;>
        · rw [hI] at hstep
          have := hstep.1
          rw [field_configCode_zero hc] at this
          omega
    subst hqc
    exact (instr_encodedStep_iff hc hpc).mp hstep
  · intro h
    exact ⟨c.pc, hpc, (instr_encodedStep_iff hc hpc).mpr h⟩
theorem FitsConfig.mono {w w' : ℕ} {c : Config k} (h : FitsConfig w c) (hw : w ≤ w') :
    FitsConfig w' c :=
  ⟨lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by norm_num) hw),
    fun r => lt_of_lt_of_le (h.2 r) (Nat.pow_le_pow_right (by norm_num) hw)⟩
theorem eq_configCode_step_of_encodedStep {P : Program k} {w : ℕ} {c : Config k} {z : ℕ}
    (hc : FitsConfig w c) (hpc : c.pc < P.length) (h : EncodedStep P w (configCode w c) z) :
    FitsConfig w (step P c) ∧ z = configCode w (step P c) :=
  (encodedStep_iff hc hpc).mp h
theorem encodedStep_configCode {P : Program k} {w : ℕ} {c : Config k} (hc : FitsConfig w c)
    (hs : FitsConfig w (step P c)) (hpc : c.pc < P.length) :
    EncodedStep P w (configCode w c) (configCode w (step P c)) :=
  (encodedStep_iff hc hpc).mpr ⟨hs, rfl⟩
theorem encodedStep_unique {P : Program k} {w : ℕ} {c : Config k} {z₁ z₂ : ℕ}
    (hc : FitsConfig w c) (hpc : c.pc < P.length)
    (h₁ : EncodedStep P w (configCode w c) z₁) (h₂ : EncodedStep P w (configCode w c) z₂) :
    z₁ = z₂ :=
  ((encodedStep_iff hc hpc).mp h₁).2.trans ((encodedStep_iff hc hpc).mp h₂).2.symm
theorem not_encodedStep_of_not_fits {P : Program k} {w : ℕ} {c : Config k}
    (hc : FitsConfig w c) (hpc : c.pc < P.length) (hs : ¬ FitsConfig w (step P c)) (z : ℕ) :
    ¬ EncodedStep P w (configCode w c) z :=
  fun h => hs ((encodedStep_iff hc hpc).mp h).1
example (z : ℕ) :
    ¬ EncodedStep ([.inc 0 1, .dec 1 2 2] : Program 2) 2
      (configCode 2 ⟨0, fun i : Fin 2 => if i = 0 then 3 else 0⟩) z := by
  refine not_encodedStep_of_not_fits ⟨by norm_num, fun r => ?_⟩ (by norm_num) (fun h => ?_) z
  · dsimp only; split <;> norm_num
  · have := h.2 0
    rw [show step ([.inc 0 1, .dec 1 2 2] : Program 2) ⟨0, fun i : Fin 2 => if i = 0 then 3 else 0⟩
        = ⟨1, Function.update (fun i : Fin 2 => if i = 0 then 3 else 0) 0 4⟩ from rfl] at this
    norm_num at this
theorem configField_zero_lt_of_encodedStep {P : Program k} {w b a : ℕ}
    (h : EncodedStep P w b a) : configField w b 0 < P.length := by
  obtain ⟨q, hq, hstep⟩ := encodedStep_iff_exists.mp h
  rcases hI : (P[q]'hq) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩ <;>
    · rw [hI] at hstep
      rw [hstep.1]
      exact hq
theorem decodeConfig_step_of_encodedStep {P : Program k} {w b a : ℕ}
    (hb : b < 2 ^ (w * (k + 1))) (h : EncodedStep P w b a) :
    decodeConfig w a = step P (decodeConfig (k := k) w b) := by
  have hc : FitsConfig w (decodeConfig (k := k) w b) := fits_decodeConfig
  have hcode : configCode w (decodeConfig (k := k) w b) = b := configCode_decodeConfig hb
  have hpc : (decodeConfig (k := k) w b).pc < P.length :=
    configField_zero_lt_of_encodedStep h
  rw [← hcode] at h
  obtain ⟨hfit, ha⟩ := (encodedStep_iff hc hpc).mp h
  rw [ha, decodeConfig_configCode hfit]
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.ExpDioph
section
namespace Hilbert10
variable {α β : Type}
inductive ExpTerm (α : Type) : Type
  | var : α → ExpTerm α
  | const : ℕ → ExpTerm α
  | add : ExpTerm α → ExpTerm α → ExpTerm α
  | mul : ExpTerm α → ExpTerm α → ExpTerm α
  | pow : ExpTerm α → ExpTerm α → ExpTerm α
  | div : ExpTerm α → ExpTerm α → ExpTerm α
  | mod : ExpTerm α → ExpTerm α → ExpTerm α
  | sub : ExpTerm α → ExpTerm α → ExpTerm α
namespace ExpTerm
def eval : ExpTerm α → (α → ℕ) → ℕ
  | var i, x => x i
  | const n, _ => n
  | add s t, x => s.eval x + t.eval x
  | mul s t, x => s.eval x * t.eval x
  | pow s t, x => s.eval x ^ t.eval x
  | div s t, x => s.eval x / t.eval x
  | mod s t, x => s.eval x % t.eval x
  | sub s t, x => s.eval x - t.eval x
theorem diophFn (t : ExpTerm α) : Dioph.DiophFn fun x => t.eval x := by
  induction t with
  | var i => exact Dioph.proj_dioph i
  | const n => exact Dioph.const_dioph n
  | add s t hs ht => exact Dioph.add_dioph hs ht
  | mul s t hs ht => exact Dioph.mul_dioph hs ht
  | pow s t hs ht => exact Dioph.pow_dioph hs ht
  | div s t hs ht => exact Dioph.div_dioph hs ht
  | mod s t hs ht => exact Dioph.mod_dioph hs ht
  | sub s t hs ht => exact Dioph.sub_dioph hs ht
def map (f : α → β) : ExpTerm α → ExpTerm β
  | var i => var (f i)
  | const n => const n
  | add s t => add (s.map f) (t.map f)
  | mul s t => mul (s.map f) (t.map f)
  | pow s t => pow (s.map f) (t.map f)
  | div s t => div (s.map f) (t.map f)
  | mod s t => mod (s.map f) (t.map f)
  | sub s t => sub (s.map f) (t.map f)
@[simp] theorem eval_map (f : α → β) (t : ExpTerm α) (x : β → ℕ) :
    (t.map f).eval x = t.eval (x ∘ f) := by
  induction t <;> simp_all [map, eval]
def subst (f : α → ExpTerm β) : ExpTerm α → ExpTerm β
  | var i => f i
  | const n => const n
  | add s t => add (s.subst f) (t.subst f)
  | mul s t => mul (s.subst f) (t.subst f)
  | pow s t => pow (s.subst f) (t.subst f)
  | div s t => div (s.subst f) (t.subst f)
  | mod s t => mod (s.subst f) (t.subst f)
  | sub s t => sub (s.subst f) (t.subst f)
@[simp] theorem eval_subst (f : α → ExpTerm β) (t : ExpTerm α) (v : β → ℕ) :
    (t.subst f).eval v = t.eval fun i => (f i).eval v := by
  induction t <;> simp_all [subst, eval]
end ExpTerm
def ExpDioph (S : Set (α → ℕ)) : Prop :=
  ∃ (β : Type) (s t : ExpTerm (α ⊕ β)),
    ∀ v, v ∈ S ↔ ∃ w : β → ℕ, s.eval (Sum.elim v w) = t.eval (Sum.elim v w)
namespace ExpDioph
theorem dioph {S : Set (α → ℕ)} (h : ExpDioph S) : Dioph S := by
  obtain ⟨β, s, t, hst⟩ := h
  have heq : Dioph {z : α ⊕ β → ℕ | s.eval z = t.eval z} :=
    Dioph.eq_dioph s.diophFn t.diophFn
  exact (Dioph.ex_dioph heq).ext fun v => (hst v).symm
theorem eq_iff_sub_add_sub {a b : ℕ} : a = b ↔ (a - b) + (b - a) = 0 := by omega
theorem and {S T : Set (α → ℕ)} (hS : ExpDioph S) (hT : ExpDioph T) : ExpDioph (S ∩ T) := by
  obtain ⟨β, s₁, t₁, h₁⟩ := hS
  obtain ⟨γ, s₂, t₂, h₂⟩ := hT
  let f₁ : α ⊕ β → α ⊕ (β ⊕ γ) := Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b))
  let f₂ : α ⊕ γ → α ⊕ (β ⊕ γ) := Sum.elim Sum.inl (fun c => Sum.inr (Sum.inr c))
  refine ⟨β ⊕ γ,
    .add (.add (.sub (s₁.map f₁) (t₁.map f₁)) (.sub (t₁.map f₁) (s₁.map f₁)))
      (.add (.sub (s₂.map f₂) (t₂.map f₂)) (.sub (t₂.map f₂) (s₂.map f₂))),
    .const 0, fun v => ?_⟩
  have key : ∀ (w : (β ⊕ γ) → ℕ),
      (Sum.elim v w ∘ f₁ = Sum.elim v (w ∘ Sum.inl)) ∧
        (Sum.elim v w ∘ f₂ = Sum.elim v (w ∘ Sum.inr)) := by
    intro w
    constructor <;> (funext z; cases z <;> rfl)
  constructor
  · rintro ⟨hv₁, hv₂⟩
    obtain ⟨w₁, hw₁⟩ := (h₁ v).mp hv₁
    obtain ⟨w₂, hw₂⟩ := (h₂ v).mp hv₂
    refine ⟨Sum.elim w₁ w₂, ?_⟩
    have e := key (Sum.elim w₁ w₂)
    simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2, Sum.elim_comp_inl, Sum.elim_comp_inr]
    omega
  · rintro ⟨w, hw⟩
    have e := key w
    simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2] at hw
    refine ⟨(h₁ v).mpr ⟨w ∘ Sum.inl, by omega⟩, (h₂ v).mpr ⟨w ∘ Sum.inr, by omega⟩⟩
theorem or {S T : Set (α → ℕ)} (hS : ExpDioph S) (hT : ExpDioph T) : ExpDioph (S ∪ T) := by
  obtain ⟨β, s₁, t₁, h₁⟩ := hS
  obtain ⟨γ, s₂, t₂, h₂⟩ := hT
  let f₁ : α ⊕ β → α ⊕ (β ⊕ γ) := Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b))
  let f₂ : α ⊕ γ → α ⊕ (β ⊕ γ) := Sum.elim Sum.inl (fun c => Sum.inr (Sum.inr c))
  refine ⟨β ⊕ γ,
    .mul (.add (.sub (s₁.map f₁) (t₁.map f₁)) (.sub (t₁.map f₁) (s₁.map f₁)))
      (.add (.sub (s₂.map f₂) (t₂.map f₂)) (.sub (t₂.map f₂) (s₂.map f₂))),
    .const 0, fun v => ?_⟩
  have key : ∀ (w : (β ⊕ γ) → ℕ),
      (Sum.elim v w ∘ f₁ = Sum.elim v (w ∘ Sum.inl)) ∧
        (Sum.elim v w ∘ f₂ = Sum.elim v (w ∘ Sum.inr)) := by
    intro w
    constructor <;> (funext z; cases z <;> rfl)
  constructor
  · rintro (hv | hv)
    · obtain ⟨w₁, hw₁⟩ := (h₁ v).mp hv
      refine ⟨Sum.elim w₁ (fun _ => 0), ?_⟩
      have e := key (Sum.elim w₁ (fun _ => 0))
      simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2, Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact Nat.mul_eq_zero.mpr (Or.inl (by omega))
    · obtain ⟨w₂, hw₂⟩ := (h₂ v).mp hv
      refine ⟨Sum.elim (fun _ => 0) w₂, ?_⟩
      have e := key (Sum.elim (fun _ => 0) w₂)
      simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2, Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact Nat.mul_eq_zero.mpr (Or.inr (by omega))
  · rintro ⟨w, hw⟩
    have e := key w
    simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2] at hw
    rcases Nat.mul_eq_zero.mp hw with h | h
    · exact Or.inl ((h₁ v).mpr ⟨w ∘ Sum.inl, by omega⟩)
    · exact Or.inr ((h₂ v).mpr ⟨w ∘ Sum.inr, by omega⟩)
theorem of_false : ExpDioph (∅ : Set (α → ℕ)) :=
  ⟨Empty, .const 0, .const 1, fun v => by simp [ExpTerm.eval]⟩
theorem congr {S T : Set (α → ℕ)} (h : ExpDioph S) (hST : ∀ v, v ∈ S ↔ v ∈ T) :
    ExpDioph T := by
  obtain ⟨β, s, t, hst⟩ := h
  exact ⟨β, s, t, fun v => (hST v).symm.trans (hst v)⟩
theorem reindex {S : Set (α → ℕ)} (h : ExpDioph S) (f : α → β) :
    ExpDioph {v : β → ℕ | (v ∘ f) ∈ S} := by
  obtain ⟨γ, s, t, hst⟩ := h
  refine ⟨γ, s.map (Sum.map f id), t.map (Sum.map f id), fun v => ?_⟩
  have e : ∀ w : γ → ℕ,
      Sum.elim v w ∘ Sum.map f id = Sum.elim (v ∘ f) w := by
    intro w
    funext z
    cases z <;> rfl
  simp only [Set.mem_ofPred_eq, ExpTerm.eval_map, e]
  exact hst (v ∘ f)
theorem ex {S : Set (α ⊕ β → ℕ)} (h : ExpDioph S) :
    ExpDioph {v : α → ℕ | ∃ w : β → ℕ, Sum.elim v w ∈ S} := by
  obtain ⟨γ, s, t, hst⟩ := h
  let f : (α ⊕ β) ⊕ γ → α ⊕ (β ⊕ γ) :=
    Sum.elim (Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b))) (fun c => Sum.inr (Sum.inr c))
  refine ⟨β ⊕ γ, s.map f, t.map f, fun v => ?_⟩
  have e : ∀ (w : β → ℕ) (u : γ → ℕ),
      Sum.elim v (Sum.elim w u) ∘ f = Sum.elim (Sum.elim v w) u := by
    intro w u
    funext z
    rcases z with (a | b) | c <;> rfl
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨u, hu⟩ := (hst (Sum.elim v w)).mp hw
    exact ⟨Sum.elim w u, by simpa only [ExpTerm.eval_map, e w u] using hu⟩
  · rintro ⟨wu, hwu⟩
    refine ⟨wu ∘ Sum.inl, (hst _).mpr ⟨wu ∘ Sum.inr, ?_⟩⟩
    have := hwu
    simp only [ExpTerm.eval_map] at this
    rwa [show Sum.elim v wu ∘ f
        = Sum.elim (Sum.elim v (wu ∘ Sum.inl)) (wu ∘ Sum.inr) by
      funext z; rcases z with (a | b) | c <;> rfl] at this
theorem of_le {s t : ExpTerm α} : ExpDioph {v | s.eval v ≤ t.eval v} := by
  refine ⟨Unit, .add (s.map Sum.inl) (.var (Sum.inr ())), t.map Sum.inl, fun v => ?_⟩
  simp only [Set.mem_ofPred_eq, ExpTerm.eval, ExpTerm.eval_map, Sum.elim_comp_inl]
  constructor
  · intro h
    exact ⟨fun _ => t.eval v - s.eval v, by simp [Sum.elim_inr]; omega⟩
  · rintro ⟨w, hw⟩
    simp only [Sum.elim_inr] at hw
    omega
theorem of_lt {s t : ExpTerm α} : ExpDioph {v | s.eval v < t.eval v} := by
  refine ⟨Unit, .add (.add (s.map Sum.inl) (.var (Sum.inr ()))) (.const 1),
    t.map Sum.inl, fun v => ?_⟩
  simp only [Set.mem_ofPred_eq, ExpTerm.eval, ExpTerm.eval_map, Sum.elim_comp_inl]
  constructor
  · intro h
    exact ⟨fun _ => t.eval v - s.eval v - 1, by simp [Sum.elim_inr]; omega⟩
  · rintro ⟨w, hw⟩
    simp only [Sum.elim_inr] at hw
    omega
theorem of_dvd {s t : ExpTerm α} : ExpDioph {v | s.eval v ∣ t.eval v} := by
  refine ⟨Unit, .mul (s.map Sum.inl) (.var (Sum.inr ())), t.map Sum.inl, fun v => ?_⟩
  simp only [Set.mem_ofPred_eq, ExpTerm.eval, ExpTerm.eval_map, Sum.elim_comp_inl]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun _ => c, by simp [Sum.elim_inr, hc]⟩
  · rintro ⟨w, hw⟩
    simp only [Sum.elim_inr] at hw
    exact ⟨w (), hw.symm⟩
theorem of_eq {s t : ExpTerm α} : ExpDioph {v | s.eval v = t.eval v} := by
  refine ⟨PEmpty, s.map Sum.inl, t.map Sum.inl, fun v => ?_⟩
  simp only [Set.mem_ofPred_eq, ExpTerm.eval_map]
  exact ⟨fun h => ⟨PEmpty.elim, by simpa using h⟩, fun ⟨_, hw⟩ => by simpa using hw⟩
theorem of_true : ExpDioph (Set.univ : Set (α → ℕ)) :=
  (of_eq (s := (.const 0 : ExpTerm α)) (t := .const 0)).congr fun _ => by simp
theorem list_and {ι : Type} {S : ι → Set (α → ℕ)} (h : ∀ i, ExpDioph (S i)) :
    ∀ l : List ι, ExpDioph {v | ∀ i ∈ l, v ∈ S i}
  | [] => of_true.congr fun _ => by simp
  | i :: l => (((h i).and (list_and h l)).congr fun v => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons]
      constructor
      · rintro ⟨hi, hl⟩ j (rfl | hj)
        · exact hi
        · exact hl j hj
      · intro hall
        exact ⟨hall i (Or.inl rfl), fun j hj => hall j (Or.inr hj)⟩)
theorem fin_and {ι : Type} [Finite ι] {S : ι → Set (α → ℕ)} (h : ∀ i, ExpDioph (S i)) :
    ExpDioph {v | ∀ i, v ∈ S i} := by
  have : Fintype ι := Fintype.ofFinite ι
  exact (list_and h (Finset.univ : Finset ι).toList).congr fun v => by
    simp [Finset.mem_toList]
end ExpDioph
namespace ExpTerm
noncomputable def sumTerm {ι : Type} [Fintype ι] (t : ι → ExpTerm α) : ExpTerm α :=
  (((Finset.univ : Finset ι).toList).map t).foldr ExpTerm.add (ExpTerm.const 0)
theorem eval_foldr_add (v : α → ℕ) :
    ∀ l : List (ExpTerm α),
      (l.foldr ExpTerm.add (ExpTerm.const 0)).eval v = (l.map (fun t => t.eval v)).sum
  | [] => rfl
  | t :: l => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, eval]
    rw [eval_foldr_add v l]
@[simp] theorem eval_sumTerm {ι : Type} [Fintype ι] (t : ι → ExpTerm α) (v : α → ℕ) :
    (sumTerm t).eval v = ∑ i, (t i).eval v := by
  rw [sumTerm, eval_foldr_add, List.map_map]
  exact Finset.sum_map_toList Finset.univ fun i => (t i).eval v
end ExpTerm
theorem expDioph_two_pow_two_pow {α : Type} (i j : α) :
    ExpDioph {v : α → ℕ | 2 ^ (2 ^ v i) = v j} :=
  ExpDioph.of_eq (s := .pow (.const 2) (.pow (.const 2) (.var i))) (t := .var j)
theorem dioph_two_pow_two_pow {α : Type} (i j : α) :
    Dioph {v : α → ℕ | 2 ^ (2 ^ v i) = v j} :=
  (expDioph_two_pow_two_pow i j).dioph
theorem dioph_mixed {α : Type} (i j : α) :
    Dioph {v : α → ℕ | (v i ^ v j + v i * v j) / (v j % 3 + 1) = v i} :=
  (ExpDioph.of_eq
    (s := .div (.add (.pow (.var i) (.var j)) (.mul (.var i) (.var j)))
      (.add (.mod (.var j) (.const 3)) (.const 1)))
    (t := .var i)).dioph
end Hilbert10
end

-- Hilbert10.Internal.ConfigCodingDioph
section
namespace Hilbert10
namespace RegisterMachine
variable {α : Type} {k : ℕ}
def widthTerm (W : ExpTerm α) : ExpTerm α := .pow (.const 2) W
def fieldTerm (W t : ExpTerm α) (i : ℕ) : ExpTerm α :=
  .mod (.div t (.pow (widthTerm W) (.const i))) (widthTerm W)
@[simp] theorem eval_fieldTerm (W t : ExpTerm α) (i : ℕ) (v : α → ℕ) :
    (fieldTerm W t i).eval v = configField (W.eval v) (t.eval v) i := rfl
def setFieldTerm (W t : ExpTerm α) (i : ℕ) (u : ExpTerm α) : ExpTerm α :=
  .add (.add (.mod t (.pow (widthTerm W) (.const i))) (.mul u (.pow (widthTerm W) (.const i))))
    (.mul (.div t (.pow (widthTerm W) (.const (i + 1)))) (.pow (widthTerm W) (.const (i + 1))))
@[simp] theorem eval_setFieldTerm (W t : ExpTerm α) (i : ℕ) (u : ExpTerm α) (v : α → ℕ) :
    (setFieldTerm W t i u).eval v = setField (W.eval v) (t.eval v) i (u.eval v) := rfl
theorem expDioph_instrEncodedStep (W b a : ExpTerm α) (p : ℕ) (I : Instr k) :
    ExpDioph {v : α → ℕ | I.EncodedStep (W.eval v) p (b.eval v) (a.eval v)} := by
  cases I with
  | inc r j =>
    refine ExpDioph.congr
      (ExpDioph.and (ExpDioph.of_eq (s := fieldTerm W b 0) (t := .const p))
        (ExpDioph.and (ExpDioph.of_lt (s := .const j) (t := widthTerm W))
          (ExpDioph.and
            (ExpDioph.of_lt (s := .add (fieldTerm W b ((r : ℕ) + 1)) (.const 1))
              (t := widthTerm W))
            (ExpDioph.of_eq (s := a)
              (t := setFieldTerm W (setFieldTerm W b 0 (.const j)) ((r : ℕ) + 1)
                (.add (fieldTerm W b ((r : ℕ) + 1)) (.const 1))))))) ?_
    intro v
    simp [Instr.EncodedStep, ExpTerm.eval, widthTerm]
  | dec r jpos jzero =>
    refine ExpDioph.congr
      (ExpDioph.and (ExpDioph.of_eq (s := fieldTerm W b 0) (t := .const p))
        (ExpDioph.or
          (ExpDioph.and (ExpDioph.of_eq (s := fieldTerm W b ((r : ℕ) + 1)) (t := .const 0))
            (ExpDioph.and (ExpDioph.of_lt (s := .const jzero) (t := widthTerm W))
              (ExpDioph.of_eq (s := a) (t := setFieldTerm W b 0 (.const jzero)))))
          (ExpDioph.and (ExpDioph.of_lt (s := .const 0) (t := fieldTerm W b ((r : ℕ) + 1)))
            (ExpDioph.and (ExpDioph.of_lt (s := .const jpos) (t := widthTerm W))
              (ExpDioph.of_eq (s := a)
                (t := setFieldTerm W (setFieldTerm W b 0 (.const jpos)) ((r : ℕ) + 1)
                  (.sub (fieldTerm W b ((r : ℕ) + 1)) (.const 1)))))))) ?_
    intro v
    simp [Instr.EncodedStep, ExpTerm.eval, widthTerm]
theorem expDioph_encodedStepFrom (W b a : ExpTerm α) : ∀ (L : Program k) (p : ℕ),
    ExpDioph {v : α → ℕ | encodedStepFrom (W.eval v) p L (b.eval v) (a.eval v)} := by
  intro L
  induction L with
  | nil =>
    intro p
    exact ExpDioph.congr ExpDioph.of_false fun v => by simp [encodedStepFrom]
  | cons I rest ih =>
    intro p
    refine ExpDioph.congr (ExpDioph.or (expDioph_instrEncodedStep W b a p I) (ih (p + 1))) ?_
    intro v
    simp [encodedStepFrom]
theorem expDioph_encodedStep (P : Program k) (W b a : ExpTerm α) :
    ExpDioph {v : α → ℕ | EncodedStep P (W.eval v) (b.eval v) (a.eval v)} :=
  expDioph_encodedStepFrom W b a P 0
theorem dioph_encodedStep (P : Program k) (W b a : ExpTerm α) :
    Dioph {v : α → ℕ | EncodedStep P (W.eval v) (b.eval v) (a.eval v)} :=
  (expDioph_encodedStep P W b a).dioph
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.ForMathlib.ChooseDigit
section
namespace Nat
private theorem ofDigits_range_map (u : ℕ) :
    ∀ (m : ℕ) (f : ℕ → ℕ),
      Nat.ofDigits u ((List.range m).map f) = ∑ i ∈ Finset.range m, f i * u ^ i := by
  intro m
  induction m with
  | zero => intro f; simp
  | succ m ih =>
    intro f
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.ofDigits_cons]
    simp only [Function.comp_def]
    rw [ih (fun i => f (i + 1)), Finset.sum_range_succ' (fun i => f i * u ^ i) m]
    simp only [pow_zero, mul_one, pow_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
private theorem digits_add_one_pow {u n : ℕ} (hu : 2 ^ n < u) :
    Nat.digits u ((u + 1) ^ n) = (List.range (n + 1)).map (n.choose ·) := by
  have hu1 : 1 < u := lt_of_le_of_lt (Nat.one_le_two_pow) hu
  have hval : Nat.ofDigits u ((List.range (n + 1)).map (n.choose ·)) = (u + 1) ^ n := by
    rw [ofDigits_range_map]
    rw [add_pow u 1 n]
    exact (Finset.sum_congr rfl fun i _ => by push_cast; ring).symm
  rw [← hval]
  refine Nat.digits_ofDigits u hu1 _ (fun l hl => ?_) (fun h => ?_)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact lt_of_le_of_lt (Nat.choose_le_two_pow n i) hu
  · rw [List.getLast_map, List.getLast_range]
    simp
theorem choose_eq_baseDigit (n k : ℕ) :
    n.choose k = ((2 ^ (n + 1) + 1) ^ n / (2 ^ (n + 1)) ^ k) % 2 ^ (n + 1) := by
  set u := 2 ^ (n + 1) with hu
  have hun : 2 ^ n < u := by
    rw [hu]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hu2 : 2 ≤ u := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hgetD := Nat.getD_digits ((u + 1) ^ n) k hu2
  rw [digits_add_one_pow hun] at hgetD
  rw [← hgetD]
  by_cases hk : k < n + 1
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using Nat.not_lt.mp hk)]
    exact Nat.choose_eq_zero_of_lt (show n < k by omega)
end Nat
end

-- Hilbert10.Internal.ForMathlib.BinarySubmask
section
namespace Nat
def IsBinarySubmask (a b : ℕ) : Prop := ∀ i, a.testBit i = true → b.testBit i = true
@[simp] theorem isBinarySubmask_zero_iff {x : ℕ} : IsBinarySubmask x 0 ↔ x = 0 := by
  constructor
  · intro h
    refine Nat.zero_of_testBit_eq_false fun i => ?_
    by_contra hc
    simpa using h i (by simpa using hc)
  · rintro rfl i hi
    simp at hi
theorem isBinarySubmask_refl (a : ℕ) : IsBinarySubmask a a := fun _ h => h
theorem IsBinarySubmask.trans {a b c : ℕ} (hab : IsBinarySubmask a b)
    (hbc : IsBinarySubmask b c) : IsBinarySubmask a c := fun i h => hbc i (hab i h)
theorem isBinarySubmask_two_pow_sub_one_iff {k x : ℕ} :
    IsBinarySubmask x (2 ^ k - 1) ↔ x < 2 ^ k := by
  simp only [IsBinarySubmask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  constructor
  · intro h
    refine Nat.lt_pow_two_of_testBit x fun i hi => ?_
    by_contra hc
    exact absurd (h i (by simpa using hc)) (by omega)
  · intro hx i hi
    by_contra hik
    have hle : (2 : ℕ) ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hle)] at hi
    simp at hi
theorem isBinarySubmask_add_mul_two_pow_iff {width x a b : ℕ} (ha : a < 2 ^ width) :
    IsBinarySubmask x (a + 2 ^ width * b) ↔
      IsBinarySubmask (x % 2 ^ width) a ∧ IsBinarySubmask (x / 2 ^ width) b := by
  have hmask : ∀ j, (a + 2 ^ width * b).testBit j =
      if j < width then a.testBit j else b.testBit (j - width) := by
    intro j
    have h : a + 2 ^ width * b = 2 ^ width * b + a := by omega
    rw [h, Nat.testBit_two_pow_mul_add b ha j]
  simp only [IsBinarySubmask, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i hi.2
      rw [hmask i, if_pos hi.1] at this
      exact this
    · have := h (i + width) hi
      rw [hmask _, if_neg (by omega)] at this
      simpa using this
  · rintro ⟨hlo, hhi⟩ i hi
    rw [hmask i]
    by_cases hiw : i < width
    · rw [if_pos hiw]
      exact hlo i ⟨hiw, hi⟩
    · rw [if_neg hiw]
      exact hhi (i - width) (by rwa [Nat.sub_add_cancel (by omega)])
end Nat
end

-- Hilbert10.Internal.ForMathlib.SubmaskChoose
section
namespace Nat
private theorem choose_bit_eq_one_iff (n k i : ℕ) :
    (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) = 1 ↔ (k.testBit i = true → n.testBit i = true) := by
  rw [← toNat_testBit, ← toNat_testBit]
  cases hn : n.testBit i <;> cases hk : k.testBit i <;> simp
private theorem submask_iff_forall_lt {k n a : ℕ} (hk : k < 2 ^ a) :
    IsBinarySubmask k n ↔ ∀ i < a, k.testBit i = true → n.testBit i = true := by
  constructor
  · intro h i _ hi
    exact h i hi
  · intro h i hi
    by_cases hia : i < a
    · exact h i hia hi
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hk
        (Nat.pow_le_pow_right (by omega) (by omega)))] at hi
      simp at hi
theorem isBinarySubmask_iff_odd_choose (k n : ℕ) :
    IsBinarySubmask k n ↔ Odd (n.choose k) := by
  classical
  set a := max n k + 1 with ha
  have hn : n < 2 ^ a := lt_of_le_of_lt (le_max_left n k) (by
    have := Nat.lt_two_pow_self (n := max n k)
    calc max n k < 2 ^ max n k := this
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega))
  have hk : k < 2 ^ a := lt_of_le_of_lt (le_max_right n k) (by
    have := Nat.lt_two_pow_self (n := max n k)
    calc max n k < 2 ^ max n k := this
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega))
  have hluc : n.choose k ≡ ∏ i ∈ Finset.range a,
      (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) [MOD 2] :=
    Choose.lucas_theorem_nat hn hk
  have hodd : Odd (n.choose k) ↔
      (∏ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)) % 2 = 1 := by
    rw [Nat.odd_iff]
    exact ⟨fun h => by rwa [← hluc], fun h => by rwa [hluc]⟩
  have hfac : ∀ i, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) ≤ 1 := by
    intro i
    rw [← toNat_testBit, ← toNat_testBit]
    cases n.testBit i <;> cases k.testBit i <;> simp
  have hprod : (∏ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)) % 2 = 1 ↔
      ∀ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) = 1 := by
    constructor
    · intro h i hi
      by_contra hne
      have hzero : (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) = 0 := by
        have := hfac i; omega
      rw [Finset.prod_eq_zero hi hzero] at h
      simp at h
    · intro h
      have hone : (∏ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)) = 1 := by
        rw [Finset.prod_congr rfl h]
        simp
      rw [hone]
  rw [hodd, hprod, submask_iff_forall_lt hk]
  exact ⟨fun h i hi => (choose_bit_eq_one_iff n k i).mpr (h i (Finset.mem_range.mp hi)),
    fun h i hi => (choose_bit_eq_one_iff n k i).mp (h i (Finset.mem_range.mpr hi))⟩
end Nat
end

-- Hilbert10.Internal.ExpDiophChoose
section
namespace Hilbert10
variable {α : Type}
namespace ExpTerm
private def chooseBase (n : ExpTerm α) : ExpTerm α := .pow (.const 2) (.add n (.const 1))
def chooseTerm (n k : ExpTerm α) : ExpTerm α :=
  .mod (.div (.pow (.add (chooseBase n) (.const 1)) n) (.pow (chooseBase n) k)) (chooseBase n)
@[simp] theorem eval_chooseTerm (n k : ExpTerm α) (v : α → ℕ) :
    (chooseTerm n k).eval v = (n.eval v).choose (k.eval v) := by
  simp only [chooseTerm, chooseBase, eval]
  exact (Nat.choose_eq_baseDigit (n.eval v) (k.eval v)).symm
end ExpTerm
namespace ExpDioph
theorem of_choose (n k r : ExpTerm α) :
    ExpDioph {v : α → ℕ | (n.eval v).choose (k.eval v) = r.eval v} := by
  refine (of_eq (s := ExpTerm.chooseTerm n k) (t := r)).congr fun v => ?_
  simp [Set.mem_ofPred_eq]
theorem of_isBinarySubmask (a b : ExpTerm α) :
    ExpDioph {v : α → ℕ | Nat.IsBinarySubmask (a.eval v) (b.eval v)} := by
  refine (of_eq (s := .mod (ExpTerm.chooseTerm b a) (.const 2)) (t := .const 1)).congr fun v => ?_
  simp only [Set.mem_ofPred_eq, ExpTerm.eval, ExpTerm.eval_chooseTerm]
  rw [Nat.isBinarySubmask_iff_odd_choose, Nat.odd_iff]
end ExpDioph
end Hilbert10
end

-- Hilbert10.Internal.BlockPacking
section
namespace Hilbert10
open Finset
def geom (b t : ℕ) : ℕ := ∑ i ∈ range t, b ^ i
theorem geom_succ (b n : ℕ) : geom b (n + 1) = 1 + b * geom b n := by
  simp only [geom, Finset.sum_range_succ']
  rw [Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]
theorem geom_spec (b t : ℕ) : geom b t * b + 1 = geom b t + b ^ t := by
  induction t with
  | zero => simp [geom]
  | succ t ih =>
    rw [geom_succ, pow_succ]
    nlinarith [ih]
theorem geom_unique {b t G : ℕ} (hb : 2 ≤ b) (h : G * b + 1 = G + b ^ t) :
    G = geom b t := by
  obtain ⟨C, hC⟩ : ∃ C, b = C + 1 := ⟨b - 1, by omega⟩
  have hC0 : 0 < C := by omega
  have h1 : G * C + 1 = b ^ t := by
    have h' : G * C + G + 1 = G + b ^ t := by
      calc G * C + G + 1 = G * (C + 1) + 1 := by ring
        _ = G + b ^ t := by rw [← hC]; exact h
    omega
  have h2 : geom b t * C + 1 = b ^ t := by
    have hg := geom_spec b t
    have h' : geom b t * C + geom b t + 1 = geom b t + b ^ t := by
      calc geom b t * C + geom b t + 1 = geom b t * (C + 1) + 1 := by ring
        _ = geom b t + b ^ t := by rw [← hC]; exact hg
    omega
  exact Nat.eq_of_mul_eq_mul_right hC0 (Nat.add_right_cancel (h1.trans h2.symm))
def dataBound (k : ℕ) : ℕ := 2 ^ k
def blockBase (k : ℕ) : ℕ := 2 ^ (k + 1)
theorem blockBase_eq (k : ℕ) : blockBase k = 2 * dataBound k := by
  simp [blockBase, dataBound, pow_succ, mul_comm]
theorem two_le_blockBase (k : ℕ) : 2 ≤ blockBase k := by
  simpa [blockBase] using Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
def guardMask (k t : ℕ) : ℕ := (dataBound k - 1) * geom (blockBase k) t
theorem guardMask_zero (k : ℕ) : guardMask k 0 = 0 := by simp [guardMask, geom]
theorem guardMask_succ (k t : ℕ) :
    guardMask k (t + 1) = (dataBound k - 1) + blockBase k * guardMask k t := by
  simp only [guardMask, geom_succ, Nat.mul_add, mul_one]
  ring
theorem isBinarySubmask_split {k x a b : ℕ} (ha : a < blockBase k) :
    Nat.IsBinarySubmask x (a + blockBase k * b) ↔
      Nat.IsBinarySubmask (x % blockBase k) a ∧ Nat.IsBinarySubmask (x / blockBase k) b :=
  Nat.isBinarySubmask_add_mul_two_pow_iff ha
theorem guardMask_eq (k t : ℕ) :
    guardMask k t = (dataBound k - 1) * geom (blockBase k) t := rfl
theorem isBinarySubmask_dataBound_sub_one_iff {k x : ℕ} :
    Nat.IsBinarySubmask x (dataBound k - 1) ↔ x < dataBound k :=
  Nat.isBinarySubmask_two_pow_sub_one_iff
theorem isBinarySubmask_guardMask_iff {k t R : ℕ} :
    Nat.IsBinarySubmask R (guardMask k t) ↔
      R < blockBase k ^ t ∧ ∀ i < t, (R / blockBase k ^ i) % blockBase k < dataBound k := by
  induction t generalizing R with
  | zero =>
    simp only [guardMask_zero, pow_zero, Nat.lt_one_iff, Nat.isBinarySubmask_zero_iff]
    constructor
    · intro h
      exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩
      exact h
  | succ t ih =>
    have hlow : dataBound k - 1 < blockBase k := by
      simp only [dataBound, blockBase]
      have h1 : 0 < 2 ^ k := Nat.two_pow_pos k
      have h2 : (2 : ℕ) ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    rw [guardMask_succ, isBinarySubmask_split hlow, isBinarySubmask_dataBound_sub_one_iff, ih]
    have hB : 0 < blockBase k := by simp [blockBase]
    constructor
    · rintro ⟨hmod, hdiv, hblk⟩
      refine ⟨?_, fun i hi => ?_⟩
      · rw [pow_succ]
        exact (Nat.div_lt_iff_lt_mul hB).mp hdiv
      · cases i with
        | zero => simpa using hmod
        | succ i =>
          have := hblk i (by omega)
          rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this
    · rintro ⟨hlt, hblk⟩
      refine ⟨by simpa using hblk 0 (by omega), ?_, fun i hi => ?_⟩
      · refine (Nat.div_lt_iff_lt_mul hB).mpr ?_
        rwa [← pow_succ]
      · have := hblk (i + 1) (by omega)
        rwa [Nat.div_div_eq_div_mul, ← pow_succ']
end Hilbert10
end

-- Hilbert10.Internal.RunWidth
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
def configWeight (c : Config k) : ℕ := c.pc + ∑ r, c.regs r
def Instr.jumpWeight : Instr k → ℕ
  | .inc _ j => j
  | .dec _ jpos jzero => jpos + jzero
def programWeight (P : Program k) : ℕ := P.length + (P.map Instr.jumpWeight).sum
def runWidth (P : Program k) (c : Config k) (n : ℕ) : ℕ :=
  programWeight P + ∑ i ∈ Finset.range (n + 1), configWeight (run P c i)
theorem pc_le_configWeight (c : Config k) : c.pc ≤ configWeight c := Nat.le_add_right _ _
theorem regs_le_configWeight (c : Config k) (r : Fin k) : c.regs r ≤ configWeight c :=
  le_trans (Finset.single_le_sum (f := c.regs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
    (Nat.le_add_left _ _)
theorem length_le_programWeight (P : Program k) : P.length ≤ programWeight P :=
  Nat.le_add_right _ _
theorem jumpWeight_le_programWeight {P : Program k} {I : Instr k} (hI : I ∈ P) :
    I.jumpWeight ≤ programWeight P :=
  le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hI))
    (Nat.le_add_left _ _)
theorem programWeight_le_runWidth (P : Program k) (c : Config k) (n : ℕ) :
    programWeight P ≤ runWidth P c n := Nat.le_add_right _ _
theorem configWeight_le_runWidth {P : Program k} {c : Config k} {i n : ℕ} (hi : i ≤ n) :
    configWeight (run P c i) ≤ runWidth P c n :=
  le_trans (Finset.single_le_sum (f := fun j => configWeight (run P c j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))) (Nat.le_add_left _ _)
theorem lt_two_pow_runWidth {P : Program k} {c : Config k} {n m : ℕ} (h : m ≤ runWidth P c n) :
    m < 2 ^ runWidth P c n :=
  lt_of_le_of_lt h Nat.lt_two_pow_self
theorem runWidth_mono {P : Program k} {c : Config k} {m n : ℕ} (h : m ≤ n) :
    runWidth P c m ≤ runWidth P c n := by
  refine Nat.add_le_add_left (Finset.sum_le_sum_of_subset ?_) _
  intro x hx
  simp only [Finset.mem_range] at hx ⊢
  omega
theorem fits_runWidth {P : Program k} {c : Config k} {i n : ℕ} (hi : i ≤ n) :
    FitsConfig (runWidth P c n) (run P c i) :=
  ⟨lt_two_pow_runWidth (le_trans (pc_le_configWeight _) (configWeight_le_runWidth hi)),
    fun r => lt_two_pow_runWidth
      (le_trans (regs_le_configWeight _ r) (configWeight_le_runWidth hi))⟩
theorem length_lt_two_pow_runWidth (P : Program k) (c : Config k) (n : ℕ) :
    P.length < 2 ^ runWidth P c n :=
  lt_two_pow_runWidth (le_trans (length_le_programWeight P) (programWeight_le_runWidth P c n))
theorem jumpWeight_lt_two_pow_runWidth {P : Program k} {I : Instr k} (hI : I ∈ P) (c : Config k)
    (n : ℕ) : I.jumpWeight < 2 ^ runWidth P c n :=
  lt_two_pow_runWidth (le_trans (jumpWeight_le_programWeight hI) (programWeight_le_runWidth P c n))
theorem exists_width (P : Program k) (c : Config k) (n : ℕ) :
    ∃ w, P.length < 2 ^ w
      ∧ (∀ (r : Fin k) (j : ℕ), Instr.inc r j ∈ P → j < 2 ^ w)
      ∧ (∀ (r : Fin k) (jpos jzero : ℕ), Instr.dec r jpos jzero ∈ P →
          jpos < 2 ^ w ∧ jzero < 2 ^ w)
      ∧ ∀ i ≤ n, FitsConfig w (run P c i) := by
  refine ⟨runWidth P c n, length_lt_two_pow_runWidth P c n, ?_, ?_, fun i hi => fits_runWidth hi⟩
  · intro r j hI
    have := jumpWeight_lt_two_pow_runWidth hI c n
    simpa [Instr.jumpWeight] using this
  · intro r jpos jzero hI
    have := jumpWeight_lt_two_pow_runWidth hI c n
    simp only [Instr.jumpWeight] at this
    omega
theorem encodedStep_run {P : Program k} {c : Config k} {i n : ℕ} (hi : i < n)
    (hpc : (run P c i).pc < P.length) :
    EncodedStep P (runWidth P c n) (configCode (runWidth P c n) (run P c i))
      (configCode (runWidth P c n) (run P c (i + 1))) := by
  have hstep : step P (run P c i) = run P c (i + 1) := (run_succ P c i).symm
  rw [← hstep]
  exact encodedStep_configCode (fits_runWidth (by omega))
    (hstep ▸ fits_runWidth (P := P) (c := c) (i := i + 1) (n := n) (by omega)) hpc
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.PackedRun
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
def EncodedRun (P : Program k) (w n R start finish : ℕ) : Prop :=
  Nat.IsBinarySubmask R (guardMask (w * (k + 1)) (n + 1)) ∧
    configField (w * (k + 1) + 1) R 0 = start ∧
      configField (w * (k + 1) + 1) R n = finish ∧
        ∀ i < n, EncodedStep P w (configField (w * (k + 1) + 1) R i)
          (configField (w * (k + 1) + 1) R (i + 1))
def packRun (P : Program k) (c : Config k) (w n : ℕ) : ℕ :=
  fieldsCode (w * (k + 1) + 1) fun i : Fin (n + 1) => configCode w (run P c i)
theorem configCode_lt_dataBound {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configCode w c < dataBound (w * (k + 1)) :=
  configCode_lt_two_pow h
theorem configCode_lt_blockBase {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configCode w c < 2 ^ (w * (k + 1) + 1) :=
  lt_trans (configCode_lt_two_pow h) (Nat.pow_lt_pow_right (by norm_num) (by omega))
theorem field_packRun {P : Program k} {c : Config k} {w n : ℕ}
    (hfit : ∀ i ≤ n, FitsConfig w (run P c i)) {i : ℕ} (hi : i ≤ n) :
    configField (w * (k + 1) + 1) (packRun P c w n) i = configCode w (run P c i) := by
  have := field_fieldsCode
    (w := w * (k + 1) + 1) (f := fun j : Fin (n + 1) => configCode w (run P c j))
    (fun j => configCode_lt_blockBase (hfit j (by omega))) ⟨i, by omega⟩
  simpa [packRun] using this
theorem packRun_lt {P : Program k} {c : Config k} {w n : ℕ}
    (hfit : ∀ i ≤ n, FitsConfig w (run P c i)) :
    packRun P c w n < blockBase (w * (k + 1)) ^ (n + 1) :=
  fieldsCode_lt fun j => configCode_lt_blockBase (hfit j (by omega))
theorem isBinarySubmask_packRun {P : Program k} {c : Config k} {w n : ℕ}
    (hfit : ∀ i ≤ n, FitsConfig w (run P c i)) :
    Nat.IsBinarySubmask (packRun P c w n) (guardMask (w * (k + 1)) (n + 1)) := by
  refine isBinarySubmask_guardMask_iff.mpr ⟨packRun_lt hfit, fun i hi => ?_⟩
  rw [show packRun P c w n / blockBase (w * (k + 1)) ^ i % blockBase (w * (k + 1))
      = configField (w * (k + 1) + 1) (packRun P c w n) i from rfl,
    field_packRun hfit (by omega)]
  exact configCode_lt_dataBound (hfit i (by omega))
theorem encodedRun_packRun {P : Program k} {c : Config k} {n : ℕ}
    (hin : ∀ i < n, (run P c i).pc < P.length) :
    EncodedRun P (runWidth P c n) n (packRun P c (runWidth P c n) n)
      (configCode (runWidth P c n) c) (configCode (runWidth P c n) (run P c n)) := by
  set w := runWidth P c n with hw
  have hfit : ∀ i ≤ n, FitsConfig w (run P c i) := fun i hi => fits_runWidth hi
  refine ⟨isBinarySubmask_packRun hfit, ?_, field_packRun hfit le_rfl, fun i hi => ?_⟩
  · rw [field_packRun hfit (Nat.zero_le n), run_zero]
  · rw [field_packRun hfit (by omega), field_packRun hfit (by omega)]
    exact encodedStep_run hi (hin i hi)
theorem exists_encodedRun_of_accepts {P : Program (k + 1)} {x y : ℕ} (h : Accepts P x y) :
    ∃ n w R, x < 2 ^ w ∧ y < 2 ^ w ∧ P.length < 2 ^ w ∧
      EncodedRun P w n R
        (configCode w (⟨0, unaryConfig k x⟩ : Config (k + 1)))
        (configCode w (⟨P.length, unaryConfig k y⟩ : Config (k + 1))) := by
  obtain ⟨n, hin, hex⟩ := h
  refine ⟨n, runWidth P ⟨0, unaryConfig k x⟩ n,
    packRun P ⟨0, unaryConfig k x⟩ (runWidth P ⟨0, unaryConfig k x⟩ n) n, ?_, ?_,
    length_lt_two_pow_runWidth P ⟨0, unaryConfig k x⟩ n, ?_⟩
  · have := (fits_runWidth (P := P) (c := ⟨0, unaryConfig k x⟩) (i := 0) (n := n)
      (Nat.zero_le n)).2 0
    rw [run_zero] at this
    simpa using this
  · have := (fits_runWidth (P := P) (c := ⟨0, unaryConfig k x⟩) (i := n) (n := n) le_rfl).2 0
    rw [hex] at this
    simpa using this
  · have := encodedRun_packRun (P := P) (c := ⟨0, unaryConfig k x⟩) (n := n) hin
    rwa [hex] at this
theorem configCode_unaryConfig (w p x : ℕ) :
    configCode w (⟨p, unaryConfig k x⟩ : Config (k + 1)) = p + 2 ^ w * x := by
  have h1 : (@Fin.cons (k + 1) (fun _ => ℕ) p (unaryConfig k x)) ∘ Fin.succ = unaryConfig k x := by
    funext i; simp
  have h2 : (unaryConfig k x) ∘ Fin.succ = fun _ : Fin k => 0 := by
    funext i; exact unaryConfig_of_ne (Fin.succ_ne_zero i)
  rw [configCode, fieldsCode_succ, h1, fieldsCode_succ, h2, fieldsCode_const_zero]
  simp
theorem encodedRun_sound {P : Program k} {w n R : ℕ} {start finish : Config k}
    (hs : FitsConfig w start) (hf : FitsConfig w finish)
    (h : EncodedRun P w n R (configCode w start) (configCode w finish)) :
    (∀ i < n, (run P start i).pc < P.length) ∧ run P start n = finish := by
  obtain ⟨hmask, h0, hn, hstep⟩ := h
  have hblk : ∀ i < n + 1, configField (w * (k + 1) + 1) R i < 2 ^ (w * (k + 1)) := fun i hi =>
    (isBinarySubmask_guardMask_iff.mp hmask).2 i hi
  have key : ∀ i, i ≤ n → decodeConfig w (configField (w * (k + 1) + 1) R i) = run P start i := by
    intro i
    induction i with
    | zero => intro _; rw [h0, decodeConfig_configCode hs, run_zero]
    | succ i ih =>
      intro hi
      rw [decodeConfig_step_of_encodedStep (hblk i (by omega)) (hstep i (by omega)),
        ih (by omega), run_succ]
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [← key i (by omega)]
    exact configField_zero_lt_of_encodedStep (hstep i hi)
  · rw [← key n le_rfl, hn, decodeConfig_configCode hf]
theorem fitsConfig_unaryConfig {w p x : ℕ} (hp : p < 2 ^ w) (hx : x < 2 ^ w) :
    FitsConfig w (⟨p, unaryConfig k x⟩ : Config (k + 1)) := by
  refine ⟨hp, fun i => ?_⟩
  rcases eq_or_ne i 0 with rfl | hi
  · simpa using hx
  · simp [unaryConfig_of_ne hi]
theorem accepts_iff_exists_encodedRun {P : Program (k + 1)} {x y : ℕ} :
    Accepts P x y ↔
      ∃ n w R, x < 2 ^ w ∧ y < 2 ^ w ∧ P.length < 2 ^ w ∧
        EncodedRun P w n R
          (configCode w (⟨0, unaryConfig k x⟩ : Config (k + 1)))
          (configCode w (⟨P.length, unaryConfig k y⟩ : Config (k + 1))) := by
  refine ⟨exists_encodedRun_of_accepts, ?_⟩
  rintro ⟨n, w, R, hx, hy, hlen, hrun⟩
  exact ⟨n, encodedRun_sound (fitsConfig_unaryConfig (Nat.two_pow_pos w) hx)
    (fitsConfig_unaryConfig hlen hy) hrun⟩
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.AcceptsDioph
section
namespace Hilbert10
namespace RegisterMachine
variable {α : Type} {k : ℕ}
def dataBaseTerm (k : ℕ) (W : ExpTerm α) : ExpTerm α :=
  .pow (.const 2) (.mul W (.const (k + 1)))
@[simp] theorem eval_dataBaseTerm (k : ℕ) (W : ExpTerm α) (v : α → ℕ) :
    (dataBaseTerm k W).eval v = 2 ^ (W.eval v * (k + 1)) := rfl
def outerBaseTerm (k : ℕ) (W : ExpTerm α) : ExpTerm α :=
  .pow (.const 2) (.add (.mul W (.const (k + 1))) (.const 1))
@[simp] theorem eval_outerBaseTerm (k : ℕ) (W : ExpTerm α) (v : α → ℕ) :
    (outerBaseTerm k W).eval v = 2 ^ (W.eval v * (k + 1) + 1) := rfl
def blockTerm (k : ℕ) (W R I : ExpTerm α) : ExpTerm α :=
  .mod (.div R (.pow (outerBaseTerm k W) I)) (outerBaseTerm k W)
@[simp] theorem eval_blockTerm (k : ℕ) (W R I : ExpTerm α) (v : α → ℕ) :
    (blockTerm k W R I).eval v
      = configField (W.eval v * (k + 1) + 1) (R.eval v) (I.eval v) := rfl
def StepBundle (P : Program k) (N W R : ExpTerm α) : Set (α → ℕ) :=
  {v : α → ℕ |
    P.length < 2 ^ W.eval v ∧
    Nat.IsBinarySubmask (R.eval v) (guardMask (W.eval v * (k + 1)) (N.eval v + 1)) ∧
    ∀ i < N.eval v,
      EncodedStep P (W.eval v)
        (configField (W.eval v * (k + 1) + 1) (R.eval v) i)
        (configField (W.eval v * (k + 1) + 1) (R.eval v) (i + 1))}
def Aggregation (k : ℕ) : Prop :=
  ∀ {α : Type} (P : Program k) (N W R : ExpTerm α), ExpDioph (StepBundle P N W R)
def runBody (P : Program (k + 1)) (X Y : ExpTerm α) : Set ((α ⊕ Fin 3) → ℕ) :=
  {u | (X.map Sum.inl).eval u < 2 ^ u (Sum.inr 1) ∧
    (Y.map Sum.inl).eval u < 2 ^ u (Sum.inr 1) ∧
    configField (u (Sum.inr 1) * (k + 1 + 1) + 1) (u (Sum.inr 2)) 0
      = 2 ^ u (Sum.inr 1) * (X.map Sum.inl).eval u ∧
    configField (u (Sum.inr 1) * (k + 1 + 1) + 1) (u (Sum.inr 2)) (u (Sum.inr 0))
      = P.length + 2 ^ u (Sum.inr 1) * (Y.map Sum.inl).eval u ∧
    (P.length < 2 ^ u (Sum.inr 1) ∧
      Nat.IsBinarySubmask (u (Sum.inr 2))
        (guardMask (u (Sum.inr 1) * (k + 1 + 1)) (u (Sum.inr 0) + 1)) ∧
      ∀ i < u (Sum.inr 0),
        EncodedStep P (u (Sum.inr 1))
          (configField (u (Sum.inr 1) * (k + 1 + 1) + 1) (u (Sum.inr 2)) i)
          (configField (u (Sum.inr 1) * (k + 1 + 1) + 1) (u (Sum.inr 2)) (i + 1)))}
theorem expDioph_runBody_of_bundle {P : Program (k + 1)}
    (hP : ∀ {β : Type} (N W R : ExpTerm β), ExpDioph (StepBundle P N W R)) (X Y : ExpTerm α) :
    ExpDioph (runBody P X Y) := by
  refine ExpDioph.congr (ExpDioph.and
    (ExpDioph.of_lt (s := X.map Sum.inl) (t := widthTerm (.var (Sum.inr 1)))) (ExpDioph.and
    (ExpDioph.of_lt (s := Y.map Sum.inl) (t := widthTerm (.var (Sum.inr 1)))) (ExpDioph.and
    (ExpDioph.of_eq
      (s := blockTerm (k + 1) (.var (Sum.inr 1)) (.var (Sum.inr 2)) (.const 0))
      (t := .mul (widthTerm (.var (Sum.inr 1))) (X.map Sum.inl))) (ExpDioph.and
    (ExpDioph.of_eq
      (s := blockTerm (k + 1) (.var (Sum.inr 1)) (.var (Sum.inr 2)) (.var (Sum.inr 0)))
      (t := .add (.const P.length) (.mul (widthTerm (.var (Sum.inr 1))) (Y.map Sum.inl))))
    (hP (.var (Sum.inr 0)) (.var (Sum.inr 1)) (.var (Sum.inr 2))))))) ?_
  intro u
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, runBody, StepBundle, widthTerm, ExpTerm.eval,
    eval_blockTerm]
theorem expDioph_runBody (hagg : Aggregation (k + 1)) (P : Program (k + 1)) (X Y : ExpTerm α) :
    ExpDioph (runBody P X Y) :=
  expDioph_runBody_of_bundle (fun {β} N W R => hagg (α := β) P N W R) X Y
theorem expDioph_accepts_of_bundle {P : Program (k + 1)}
    (hP : ∀ {β : Type} (N W R : ExpTerm β), ExpDioph (StepBundle P N W R)) (X Y : ExpTerm α) :
    ExpDioph {v : α → ℕ | Accepts P (X.eval v) (Y.eval v)} := by
  refine ExpDioph.congr (ExpDioph.ex (expDioph_runBody_of_bundle hP X Y)) fun v => ?_
  simp only [runBody, Set.mem_ofPred_eq, ExpTerm.eval_map, Sum.elim_comp_inl, Sum.elim_inr]
  rw [accepts_iff_exists_encodedRun]
  simp only [EncodedRun, configCode_unaryConfig, Nat.zero_add]
  constructor
  · rintro ⟨u, hx, hy, h0, hn, hlen, hmask, hstep⟩
    exact ⟨u 0, u 1, u 2, hx, hy, hlen, hmask, h0, hn, hstep⟩
  · rintro ⟨n, w, R, hx, hy, hlen, hmask, h0, hn, hstep⟩
    exact ⟨![n, w, R], hx, hy, h0, hn, hlen, hmask, hstep⟩
theorem expDioph_accepts (hagg : Aggregation (k + 1)) (P : Program (k + 1)) (X Y : ExpTerm α) :
    ExpDioph {v : α → ℕ | Accepts P (X.eval v) (Y.eval v)} :=
  expDioph_accepts_of_bundle (fun {β} N W R => hagg (α := β) P N W R) X Y
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.SelectorMask
section
namespace Hilbert10
namespace RegisterMachine
variable {W : ℕ}
theorem fieldsCode_add (W : ℕ) : ∀ {n : ℕ} (a c : Fin n → ℕ),
    fieldsCode W a + fieldsCode W c = fieldsCode W fun i => a i + c i
  | 0, _, _ => rfl
  | n + 1, a, c => by
    rw [fieldsCode_succ, fieldsCode_succ, fieldsCode_succ,
      show ((fun i => a i + c i) ∘ Fin.succ) = (fun i => (a ∘ Fin.succ) i + (c ∘ Fin.succ) i) from
        rfl,
      ← fieldsCode_add W (a ∘ Fin.succ) (c ∘ Fin.succ)]
    ring
theorem fieldsCode_smul (W m : ℕ) : ∀ {n : ℕ} (a : Fin n → ℕ),
    m * fieldsCode W a = fieldsCode W fun i => m * a i
  | 0, _ => by simp [fieldsCode]
  | n + 1, a => by
    rw [fieldsCode_succ, fieldsCode_succ,
      show ((fun i => m * a i) ∘ Fin.succ) = (fun i => m * (a ∘ Fin.succ) i) from rfl,
      ← fieldsCode_smul W m (a ∘ Fin.succ)]
    ring
theorem fieldsCode_injective {n : ℕ} {a c : Fin n → ℕ} (ha : ∀ i, a i < 2 ^ W)
    (hc : ∀ i, c i < 2 ^ W) (h : fieldsCode W a = fieldsCode W c) : a = c := by
  funext i
  rw [← field_fieldsCode ha i, ← field_fieldsCode hc i, h]
theorem fieldsCode_add_eq_iff {n : ℕ} {a c d : Fin n → ℕ} (h : ∀ i, a i + c i < 2 ^ W)
    (hd : ∀ i, d i < 2 ^ W) :
    fieldsCode W a + fieldsCode W c = fieldsCode W d ↔ ∀ i, a i + c i = d i := by
  rw [fieldsCode_add]
  constructor
  · intro heq i
    exact congrFun (fieldsCode_injective h hd heq) i
  · intro heq
    exact congrArg _ (funext heq)
theorem fieldsCode_smul_add_eq_iff {n m₁ m₂ : ℕ} {a c d : Fin n → ℕ}
    (h : ∀ i, m₁ * a i + m₂ * c i < 2 ^ W) (hd : ∀ i, d i < 2 ^ W) :
    m₁ * fieldsCode W a + m₂ * fieldsCode W c = fieldsCode W d ↔
      ∀ i, m₁ * a i + m₂ * c i = d i := by
  rw [fieldsCode_smul, fieldsCode_smul]
  exact fieldsCode_add_eq_iff h hd
theorem fieldsCode_sum {ι : Type} (W : ℕ) {n : ℕ} (s : Finset ι) (g : ι → Fin n → ℕ) :
    ∑ p ∈ s, fieldsCode W (g p) = fieldsCode W fun i => ∑ p ∈ s, g p i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, ih, fieldsCode_add]
    exact congrArg _ (funext fun i => (Finset.sum_insert (f := fun q => g q i) hp).symm)
theorem fieldsCode_three (W : ℕ) {n : ℕ} (a b c : ℕ) (f g h : Fin n → ℕ) :
    a * fieldsCode W f + b * fieldsCode W g + c * fieldsCode W h
      = fieldsCode W fun i => a * f i + b * g i + c * h i := by
  rw [fieldsCode_smul, fieldsCode_smul, fieldsCode_smul, fieldsCode_add, fieldsCode_add]
theorem fieldsCode_sum_smul {ι : Type} (W : ℕ) {n : ℕ} (s : Finset ι)
    (m : ι → ℕ) (g : ι → Fin n → ℕ) :
    ∑ p ∈ s, m p * fieldsCode W (g p) = fieldsCode W fun i => ∑ p ∈ s, m p * g p i := by
  rw [← fieldsCode_sum]
  exact Finset.sum_congr rfl fun p _ => fieldsCode_smul W (m p) (g p)
theorem fieldsCode_sum_smul_eq_iff {ι : Type} {W n : ℕ} {s : Finset ι}
    {m : ι → ℕ} {g : ι → Fin n → ℕ} {d : Fin n → ℕ}
    (h : ∀ i, ∑ p ∈ s, m p * g p i < 2 ^ W) (hd : ∀ i, d i < 2 ^ W) :
    ∑ p ∈ s, m p * fieldsCode W (g p) = fieldsCode W d ↔ ∀ i, ∑ p ∈ s, m p * g p i = d i := by
  rw [fieldsCode_sum_smul]
  constructor
  · intro heq i
    exact congrFun (fieldsCode_injective h hd heq) i
  · intro heq
    exact congrArg _ (funext heq)
theorem fieldsCode_selected_smul_eq_iff {ι : Type} {W n : ℕ} {s : Finset ι} {m : ι → ℕ}
    {sel : ι → Fin n → ℕ} {d : Fin n → ℕ}
    (hone : ∀ i, ∑ p ∈ s, sel p i = 1)
    (hfit : ∀ p ∈ s, (∀ i, sel p i = 0) ∨ m p < 2 ^ W)
    (hd : ∀ i, d i < 2 ^ W) :
    ∑ p ∈ s, m p * fieldsCode W (sel p) = fieldsCode W d ↔
      ∀ i, ∑ p ∈ s, m p * sel p i = d i := by
  classical
  refine fieldsCode_sum_smul_eq_iff (fun i => ?_) hd
  obtain ⟨p₀, hp₀s, hp₀⟩ : ∃ p ∈ s, sel p i ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, ne_eq, not_not] at hcon
    have h1 := hone i
    rw [Finset.sum_congr rfl fun p hp => hcon p hp] at h1
    simp at h1
  have hle : sel p₀ i ≤ ∑ p ∈ s, sel p i :=
    Finset.single_le_sum (f := fun p => sel p i) (fun _ _ => Nat.zero_le _) hp₀s
  rw [hone i] at hle
  have hp₀one : sel p₀ i = 1 := by omega
  have hsplit : sel p₀ i + ∑ p ∈ s.erase p₀, sel p i = 1 :=
    (Finset.add_sum_erase s (fun p => sel p i) hp₀s).trans (hone i)
  have hzero : ∑ p ∈ s.erase p₀, sel p i = 0 := by omega
  have herase : ∑ p ∈ s.erase p₀, m p * sel p i = 0 :=
    Finset.sum_eq_zero fun p hp => by rw [Finset.sum_eq_zero_iff.mp hzero p hp, mul_zero]
  have hval : ∑ p ∈ s, m p * sel p i = m p₀ := by
    rw [← Finset.add_sum_erase s (fun p => m p * sel p i) hp₀s, herase, hp₀one, mul_one]
    omega
  rw [hval]
  rcases hfit p₀ hp₀s with h | h
  · exact absurd (h i) hp₀
  · exact h
theorem fieldsCode_const (W v : ℕ) : ∀ {t : ℕ},
    fieldsCode W (fun _ : Fin t => v) = v * geom (2 ^ W) t
  | 0 => by simp [fieldsCode, geom]
  | t + 1 => by
    rw [fieldsCode_succ,
      show ((fun _ : Fin (t + 1) => v) ∘ Fin.succ) = fun _ : Fin t => v from rfl,
      fieldsCode_const W v, geom_succ]
    ring
theorem isBinarySubmask_constMask_iff {W v : ℕ} (hv : v ≤ W) : ∀ {t X : ℕ},
    Nat.IsBinarySubmask X ((2 ^ v - 1) * geom (2 ^ W) t) ↔
      X < (2 ^ W) ^ t ∧ ∀ i < t, configField W X i < 2 ^ v := by
  intro t
  induction t with
  | zero =>
    intro X
    simp only [geom, Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, Nat.lt_one_iff,
      Nat.isBinarySubmask_zero_iff]
    exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩
  | succ t ih =>
    intro X
    have hlow : 2 ^ v - 1 < 2 ^ W := by
      have h1 : (2 : ℕ) ^ v ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hv
      have h2 : 0 < (2 : ℕ) ^ v := Nat.two_pow_pos v
      omega
    have hB : 0 < (2 : ℕ) ^ W := Nat.two_pow_pos W
    rw [geom_succ, Nat.mul_add, mul_one,
      show (2 ^ v - 1) * (2 ^ W * geom (2 ^ W) t) = 2 ^ W * ((2 ^ v - 1) * geom (2 ^ W) t) by ring,
      Nat.isBinarySubmask_add_mul_two_pow_iff hlow,
      Nat.isBinarySubmask_two_pow_sub_one_iff, ih]
    constructor
    · rintro ⟨hmod, hlt, hblk⟩
      refine ⟨?_, fun i hi => ?_⟩
      · rw [pow_succ]
        exact (Nat.div_lt_iff_lt_mul hB).mp hlt
      · cases i with
        | zero => rwa [configField_zero]
        | succ i => rw [configField_succ]; exact hblk i (by omega)
    · rintro ⟨hlt, hblk⟩
      refine ⟨by have := hblk 0 (by omega); rwa [configField_zero] at this, ?_,
        fun i hi => ?_⟩
      · refine (Nat.div_lt_iff_lt_mul hB).mpr ?_
        rwa [← pow_succ]
      · have := hblk (i + 1) (by omega)
        rwa [configField_succ] at this
theorem packed_eq_fieldsCode {W v t X : ℕ} (hv : v ≤ W)
    (h : Nat.IsBinarySubmask X ((2 ^ v - 1) * geom (2 ^ W) t)) :
    X = fieldsCode W (fun i : Fin t => configField W X i) ∧
      ∀ i : Fin t, configField W X i < 2 ^ v := by
  obtain ⟨hlt, hblk⟩ := (isBinarySubmask_constMask_iff hv).mp h
  exact ⟨(fieldsCode_configField hlt).symm, fun i => hblk i i.isLt⟩
theorem fieldsCode_eq_sum (W : ℕ) : ∀ {n : ℕ} (f : Fin n → ℕ),
    fieldsCode W f = ∑ i : Fin n, (2 ^ W) ^ (i : ℕ) * f i := by
  intro n
  induction n with
  | zero => simp [fieldsCode]
  | succ n ih =>
    intro f
    rw [fieldsCode_succ, ih (f ∘ Fin.succ), Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Function.comp_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
theorem fieldsCode_configCode_eq_lanes {k : ℕ} (w : ℕ) {n : ℕ} (cs : Fin n → Config k) :
    fieldsCode (w * (k + 1) + 1) (fun i => configCode w (cs i))
      = ∑ j : Fin (k + 1), (2 ^ w) ^ (j : ℕ) *
          fieldsCode (w * (k + 1) + 1)
            (fun i => (@Fin.cons k (fun _ => ℕ) (cs i).pc (cs i).regs) j) := by
  rw [fieldsCode_sum_smul]
  exact congrArg _ (funext fun i => fieldsCode_eq_sum w _)
theorem fieldsCode_snoc (W : ℕ) : ∀ {n : ℕ} (f : Fin (n + 1) → ℕ),
    fieldsCode W f = fieldsCode W (Fin.init f) + (2 ^ W) ^ n * f (Fin.last n) := by
  intro n
  induction n with
  | zero =>
    intro f
    rw [fieldsCode_succ]
    simp [fieldsCode]
  | succ n ih =>
    intro f
    have h2 : ((Fin.init f) ∘ Fin.succ) = Fin.init (f ∘ Fin.succ) := by
      funext i
      exact congrArg f (Fin.ext (by simp))
    have h3 : (f ∘ Fin.succ) (Fin.last n) = f (Fin.last (n + 1)) :=
      congrArg f (Fin.ext (by simp))
    rw [fieldsCode_succ, fieldsCode_succ W n (Fin.init f), h2, ih (f ∘ Fin.succ), h3,
      show (Fin.init f) 0 = f 0 from congrArg f (Fin.ext (by simp))]
    ring
theorem fieldsCode_mod_pow {W n : ℕ} {f : Fin (n + 1) → ℕ} (hf : ∀ i, f i < 2 ^ W) :
    fieldsCode W f % (2 ^ W) ^ n = fieldsCode W (Fin.init f) := by
  rw [fieldsCode_snoc, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (fieldsCode_lt fun i => hf _)
theorem fieldsCode_mod_base (W : ℕ) {n : ℕ} (f : Fin (n + 1) → ℕ) (h0 : f 0 < 2 ^ W) :
    fieldsCode W f % 2 ^ W = f 0 := by
  rw [fieldsCode_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
theorem fieldsCode_div (W : ℕ) {n : ℕ} (f : Fin (n + 1) → ℕ) (h0 : f 0 < 2 ^ W) :
    fieldsCode W f / 2 ^ W = fieldsCode W (f ∘ Fin.succ) := by
  rw [fieldsCode_succ, Nat.add_mul_div_left _ _ (Nat.two_pow_pos W), Nat.div_eq_of_lt h0,
    Nat.zero_add]
theorem isBinarySubmask_fieldsCode_iff : ∀ {n : ℕ} {a c : Fin n → ℕ}, (∀ i, a i < 2 ^ W) →
    (∀ i, c i < 2 ^ W) →
      (Nat.IsBinarySubmask (fieldsCode W a) (fieldsCode W c) ↔
        ∀ i, Nat.IsBinarySubmask (a i) (c i)) := by
  intro n
  induction n with
  | zero =>
    intro a c _ _
    exact ⟨fun _ i => i.elim0, fun _ => Nat.isBinarySubmask_refl 0⟩
  | succ n ih =>
    intro a c ha hc
    rw [show fieldsCode W c = c 0 + 2 ^ W * fieldsCode W (c ∘ Fin.succ) from fieldsCode_succ W n c,
      Nat.isBinarySubmask_add_mul_two_pow_iff (hc 0), fieldsCode_mod_base W a (ha 0),
      fieldsCode_div W a (ha 0),
      ih (a := a ∘ Fin.succ) (c := c ∘ Fin.succ) (fun i => ha i.succ) (fun i => hc i.succ)]
    constructor
    · rintro ⟨h0, hs⟩ i
      exact Fin.cases h0 (fun j => hs j) i
    · intro h
      exact ⟨h 0, fun j => h j.succ⟩
theorem sum_indicator {L m : ℕ} (h : m < L) (f : Fin L → ℕ) :
    ∑ p : Fin L, (if (p : ℕ) = m then f p else 0) = f ⟨m, h⟩ := by
  rw [Finset.sum_congr rfl (g := fun p : Fin L => if p = ⟨m, h⟩ then f p else 0) fun p _ => ?_]
  · simp
  · by_cases hp : (p : ℕ) = m
    · rw [if_pos hp, if_pos (Fin.ext hp)]
    · rw [if_neg hp, if_neg (fun he : p = ⟨m, h⟩ => hp (by rw [he]))]
theorem sum_eq_of_vanishing {L : ℕ} {g : Fin L → ℕ} {q : Fin L} (h : ∀ p, p ≠ q → g p = 0) :
    ∑ p : Fin L, g p = g q :=
  Finset.sum_eq_single q (fun p _ hp => h p hp) (fun hq => absurd (Finset.mem_univ q) hq)
theorem exists_unique_of_sum_eq_one {L : ℕ} {g : Fin L → ℕ} (h : ∑ p : Fin L, g p = 1) :
    ∃ q, g q = 1 ∧ ∀ p, p ≠ q → g p = 0 := by
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ p : Fin L, g p ≠ 0)
  have hsplit : g q + ∑ p ∈ Finset.univ.erase q, g p = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ q)]; exact h
  refine ⟨q, by omega, fun p hp => ?_⟩
  have hz : ∑ p ∈ Finset.univ.erase q, g p = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp hz) p (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩)
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.SelectorRegs
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ}
namespace Instr
def jumpPos : Instr k → ℕ
  | .inc _ j => j
  | .dec _ jpos _ => jpos
def jumpZero : Instr k → ℕ
  | .inc _ _ => 0
  | .dec _ _ jzero => jzero
def branches : Instr k → ℕ
  | .inc _ _ => 0
  | .dec _ _ _ => 1
def testReg : Instr k → Fin k
  | .inc r _ => r
  | .dec r _ _ => r
def gainAt [DecidableEq (Fin k)] (r : Fin k) : Instr k → ℕ
  | .inc r' _ => if r' = r then 1 else 0
  | .dec _ _ _ => 0
def lossAt [DecidableEq (Fin k)] (r : Fin k) : Instr k → ℕ
  | .inc _ _ => 0
  | .dec r' _ _ => if r' = r then 1 else 0
theorem gainAt_le_one (r : Fin k) (I : Instr k) : gainAt r I ≤ 1 := by
  unfold gainAt; split <;> [split; skip] <;> omega
theorem lossAt_le_one (r : Fin k) (I : Instr k) : lossAt r I ≤ 1 := by
  unfold lossAt; split <;> [skip; split] <;> omega
end Instr
theorem config_ext {c₁ c₂ : Config k} (hpc : c₁.pc = c₂.pc) (hr : ∀ r, c₁.regs r = c₂.regs r) :
    c₁ = c₂ := by
  obtain ⟨p₁, r₁⟩ := c₁
  obtain ⟨p₂, r₂⟩ := c₂
  simp only [Config.mk.injEq]
  exact ⟨hpc, funext hr⟩
theorem subSum_le_one {L : ℕ} {A Z g : Fin L → ℕ} (hg : ∀ p, g p ≤ 1)
    (hone : (∑ p : Fin L, (A p + Z p)) = 1) :
    (∑ p : Fin L, g p * A p) ≤ 1 ∧ (∑ p : Fin L, g p * Z p) ≤ 1 := by
  constructor
  · calc (∑ p : Fin L, g p * A p) ≤ ∑ p : Fin L, (A p + Z p) :=
          Finset.sum_le_sum fun p _ => by
            calc g p * A p ≤ 1 * A p := Nat.mul_le_mul_right _ (hg p)
              _ = A p := one_mul _
              _ ≤ A p + Z p := Nat.le_add_right _ _
      _ = 1 := hone
  · calc (∑ p : Fin L, g p * Z p) ≤ ∑ p : Fin L, (A p + Z p) :=
          Finset.sum_le_sum fun p _ => by
            calc g p * Z p ≤ 1 * Z p := Nat.mul_le_mul_right _ (hg p)
              _ = Z p := one_mul _
              _ ≤ A p + Z p := Nat.le_add_left _ _
      _ = 1 := hone
def BlockStepK (P : Program (k + 1)) (w pcHere pcNext : ℕ)
    (regsHere regsNext res : Fin (k + 1) → ℕ) (A Z : Fin P.length → ℕ) : Prop :=
  (∑ p : Fin P.length, (A p + Z p)) = 1 ∧
  pcHere = ∑ p : Fin P.length, (p : ℕ) * (A p + Z p) ∧
  pcNext = ∑ p : Fin P.length, ((P.get p).jumpPos * A p + (P.get p).jumpZero * Z p) ∧
  (∀ r, regsNext r + ∑ p : Fin P.length, (P.get p).lossAt r * A p
    = regsHere r + ∑ p : Fin P.length, (P.get p).gainAt r * A p) ∧
  (∀ p, Z p ≤ (P.get p).branches) ∧
  (∀ r, (∑ p : Fin P.length, (P.get p).lossAt r * Z p) = 1 → regsHere r = 0) ∧
  (∀ r, regsHere r = res r + ∑ p : Fin P.length, (P.get p).lossAt r * A p) ∧
  (∀ r, res r < 2 ^ w) ∧
  (∀ p, A p = 1 → (P.get p).jumpPos < 2 ^ w) ∧
  (∀ p, Z p = 1 → (P.get p).jumpZero < 2 ^ w) ∧
  pcNext < 2 ^ w ∧ (∀ r, regsNext r < 2 ^ w)
private def ordFlagK (P : Program (k + 1)) (c : Config (k + 1)) (p : Fin P.length) : ℕ :=
  if (P.get p).branches = 1 ∧ c.regs ((P.get p).testReg) = 0 then 0 else 1
theorem ordFlagK_le_one (P : Program (k + 1)) (c : Config (k + 1)) (p : Fin P.length) :
    ordFlagK P c p ≤ 1 := by
  unfold ordFlagK; split <;> omega
theorem blockStepK_iff (P : Program (k + 1)) (w n : ℕ) (cs : ℕ → Config (k + 1))
    (hfit : ∀ i, FitsConfig w (cs i)) :
    (∀ i < n, EncodedStep P w (configCode w (cs i)) (configCode w (cs (i + 1)))) ↔
      ∃ A Z : ℕ → Fin P.length → ℕ, ∃ res : ℕ → Fin (k + 1) → ℕ, ∀ i < n,
        BlockStepK P w (cs i).pc (cs (i + 1)).pc (cs i).regs (cs (i + 1)).regs (res i)
          (A i) (Z i) := by
  constructor
  · intro h
    refine ⟨fun i p => if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0,
      fun i p => if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0,
      fun i r => (cs i).regs r - ∑ p : Fin P.length, (P.get p).lossAt r *
        (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0), ?_⟩
    intro i hi
    dsimp only
    have hstep := h i hi
    have hpc : (cs i).pc < P.length := by
      have := configField_zero_lt_of_encodedStep hstep
      rwa [field_configCode_zero (hfit i)] at this
    obtain ⟨hfits, hz⟩ := (encodedStep_iff (hfit i) hpc).mp hstep
    have hnext : cs (i + 1) = step P (cs i) :=
      configCode_injective (hfit (i + 1)) hfits hz
    set q : Fin P.length := ⟨(cs i).pc, hpc⟩ with hq
    have hget : step P (cs i) = (P.get q).exec (cs i).regs :=
      step_of_getElem? (by simp [hq])
    have hsumA : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0))
          = f q * ordFlagK P (cs i) q := by
      intro f
      have e : (fun p : Fin P.length =>
          f p * (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0))
          = fun p : Fin P.length =>
            if (p : ℕ) = (cs i).pc then f p * ordFlagK P (cs i) p else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · rw [if_pos hp, if_pos hp]
        · rw [if_neg hp, if_neg hp, Nat.mul_zero]
      rw [show (∑ p : Fin P.length,
          f p * (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0))
          = ∑ p : Fin P.length,
            (if (p : ℕ) = (cs i).pc then f p * ordFlagK P (cs i) p else 0) from by rw [e],
        sum_indicator hpc]
    have hsumZ : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = f q * (1 - ordFlagK P (cs i) q) := by
      intro f
      have e : (fun p : Fin P.length =>
          f p * (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = fun p : Fin P.length =>
            if (p : ℕ) = (cs i).pc then f p * (1 - ordFlagK P (cs i) p) else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · rw [if_pos hp, if_pos hp]
        · rw [if_neg hp, if_neg hp, Nat.mul_zero]
      rw [show (∑ p : Fin P.length,
          f p * (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = ∑ p : Fin P.length,
            (if (p : ℕ) = (cs i).pc then f p * (1 - ordFlagK P (cs i) p) else 0) from by rw [e],
        sum_indicator hpc]
    have hsum1 : (∑ p : Fin P.length,
        ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
          + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))) = 1 := by
      have e : (fun p : Fin P.length =>
          (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = fun p : Fin P.length => if (p : ℕ) = (cs i).pc then 1 else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hle := ordFlagK_le_one P (cs i) p
          rw [if_pos hp, if_pos hp, if_pos hp]
          omega
        · rw [if_neg hp, if_neg hp, if_neg hp]
      rw [show (∑ p : Fin P.length,
          ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0)))
          = ∑ p : Fin P.length, (if (p : ℕ) = (cs i).pc then 1 else 0) from by rw [e]]
      simpa using sum_indicator hpc (fun _ => 1)
    have hsumPc : (∑ p : Fin P.length, (p : ℕ) *
        ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
          + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))) = (cs i).pc := by
      have e : (fun p : Fin P.length => (p : ℕ) *
          ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0)))
          = fun p : Fin P.length => if (p : ℕ) = (cs i).pc then (p : ℕ) else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hle := ordFlagK_le_one P (cs i) p
          rw [if_pos hp, if_pos hp, if_pos hp,
            show ordFlagK P (cs i) p + (1 - ordFlagK P (cs i) p) = 1 from by omega, Nat.mul_one]
        · rw [if_neg hp, if_neg hp, if_neg hp]
          simp
      rw [show (∑ p : Fin P.length, (p : ℕ) *
          ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0)))
          = ∑ p : Fin P.length, (if (p : ℕ) = (cs i).pc then (p : ℕ) else 0) from by rw [e],
        sum_indicator hpc (fun p => (p : ℕ))]
    have hbr : ∀ r, (cs i).regs r < 2 ^ w := (hfit i).2
    have hb0 : (cs (i + 1)).pc < 2 ^ w := (hfit (i + 1)).1
    have hb1 : ∀ r, (cs (i + 1)).regs r < 2 ^ w := (hfit (i + 1)).2
    rcases hinstr : (P.get q) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩
    ·
      have hord : ordFlagK P (cs i) q = 1 := by
        unfold ordFlagK
        rw [hinstr]
        simp [Instr.branches]
      have hexec : cs (i + 1) = ⟨j, Function.update (cs i).regs r ((cs i).regs r + 1)⟩ := by
        rw [hnext, hget, hinstr]
        rfl
      have hpcn : (cs (i + 1)).pc = j := by rw [hexec]
      have hrn : ∀ s, (cs (i + 1)).regs s
          = (cs i).regs s + (if r = s then 1 else 0) := by
        intro s
        rw [hexec]
        by_cases hs : s = r
        · subst hs; simp
        · simp [Function.update_of_ne hs, Ne.symm hs]
      refine ⟨hsum1, hsumPc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩ <;>
        (try dsimp only)
      · rw [Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
          hsumZ (fun p => (P.get p).jumpZero), hord, hinstr]
        simp [Instr.jumpPos, hpcn]
      · intro s
        rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hord,
          hinstr, hrn s]
        simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one]
        split <;> omega
      · intro p
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hpq : p = q := Fin.ext hp
          rw [if_pos hp, hpq, hord]
          simp
        · simp [hp]
      · intro s hzs
        exfalso
        rw [hsumZ (fun p => (P.get p).lossAt s), hord] at hzs
        simp at hzs
      · intro s
        rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
        simp [Instr.lossAt]
      · intro s
        rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
        simp only [Instr.lossAt, Nat.mul_one, Nat.sub_zero]
        exact hbr s
      · intro p hA
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hpq : p = q := Fin.ext hp
          rw [hpq, hinstr]
          simpa [Instr.jumpPos, hpcn] using hb0
        · rw [if_neg hp] at hA; omega
      · intro p hZ
        by_cases hp : (p : ℕ) = (cs i).pc
        · rw [if_pos hp, show p = q from Fin.ext hp, hord] at hZ; omega
        · rw [if_neg hp] at hZ; omega
      · exact hb1
    ·
      rcases eq_or_ne ((cs i).regs r) 0 with hz0 | hz0
      ·
        have hord : ordFlagK P (cs i) q = 0 := by
          unfold ordFlagK
          rw [hinstr]
          simp [Instr.branches, Instr.testReg, hz0]
        have hexec : cs (i + 1) = ⟨jzero, (cs i).regs⟩ := by
          rw [hnext, hget, hinstr]
          simp only [Instr.exec]
          rw [if_pos hz0]
        have hpcn : (cs (i + 1)).pc = jzero := by rw [hexec]
        have hrn : ∀ s, (cs (i + 1)).regs s = (cs i).regs s := by intro s; rw [hexec]
        refine ⟨hsum1, hsumPc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩ <;>
          (try dsimp only)
        · rw [Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
            hsumZ (fun p => (P.get p).jumpZero), hord, hinstr]
          simp [Instr.jumpZero, hpcn]
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hord,
            hrn s]
          simp
        · intro p
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [if_pos hp, hpq, hord, hinstr]
            simp [Instr.branches]
          · simp [hp]
        · intro s hzs
          rw [hsumZ (fun p => (P.get p).lossAt s), hord, hinstr] at hzs
          simp only [Instr.lossAt, Nat.sub_zero, Nat.mul_one] at hzs
          by_cases hs : r = s
          · subst hs; exact hz0
          · rw [if_neg hs] at hzs; omega
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord]
          simp
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord]
          simpa using hbr s
        · intro p hA
          by_cases hp : (p : ℕ) = (cs i).pc
          · rw [if_pos hp, show p = q from Fin.ext hp, hord] at hA; omega
          · rw [if_neg hp] at hA; omega
        · intro p hZ
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [hpq, hinstr]
            simpa [Instr.jumpZero, hpcn] using hb0
          · rw [if_neg hp] at hZ; omega
        · exact hb1
      ·
        have hord : ordFlagK P (cs i) q = 1 := by
          unfold ordFlagK
          rw [hinstr]
          simp [Instr.branches, Instr.testReg, hz0]
        have hexec : cs (i + 1)
            = ⟨jpos, Function.update (cs i).regs r ((cs i).regs r - 1)⟩ := by
          rw [hnext, hget, hinstr]
          simp only [Instr.exec]
          rw [if_neg hz0]
        have hpcn : (cs (i + 1)).pc = jpos := by rw [hexec]
        have hpos : 0 < (cs i).regs r := Nat.pos_of_ne_zero hz0
        have hrn : ∀ s, (cs (i + 1)).regs s + (if r = s then 1 else 0) = (cs i).regs s := by
          intro s
          rw [hexec]
          by_cases hs : s = r
          · subst hs; simp; omega
          · simp [Function.update_of_ne hs, Ne.symm hs]
        refine ⟨hsum1, hsumPc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩ <;>
          (try dsimp only)
        · rw [Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
            hsumZ (fun p => (P.get p).jumpZero), hord, hinstr]
          simp [Instr.jumpPos, hpcn]
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hord,
            hinstr]
          simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one, Nat.add_zero]
          exact hrn s
        · intro p
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [if_pos hp, hpq, hord, hinstr]
            simp [Instr.branches]
          · simp [hp]
        · intro s hzs
          exfalso
          rw [hsumZ (fun p => (P.get p).lossAt s), hord] at hzs
          simp at hzs
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
          simp only [Instr.lossAt, Nat.mul_one]
          have := hrn s
          by_cases hs : r = s
          · subst hs; rw [if_pos rfl] at this ⊢; omega
          · rw [if_neg hs] at this ⊢; omega
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
          simp only [Instr.lossAt, Nat.mul_one]
          have := hbr s
          omega
        · intro p hA
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [hpq, hinstr]
            simpa [Instr.jumpPos, hpcn] using hb0
          · rw [if_neg hp] at hA; omega
        · intro p hZ
          by_cases hp : (p : ℕ) = (cs i).pc
          · rw [if_pos hp, show p = q from Fin.ext hp, hord] at hZ; omega
          · rw [if_neg hp] at hZ; omega
        · exact hb1
  · rintro ⟨A, Z, res, h⟩ i hi
    obtain ⟨hone, hpcH, hpcN, hupd, hzb, hzero, hres, hresb, htA, htZ, hpb, hrb⟩ := h i hi
    obtain ⟨q, hq1, hq0⟩ := exists_unique_of_sum_eq_one hone
    have hcollapse : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * (A i p + Z i p)) = f q * (A i q + Z i q) :=
      fun f => sum_eq_of_vanishing fun p hp => by
        have := hq0 p hp; rw [show A i p + Z i p = 0 from by omega, Nat.mul_zero]
    have hpcq : (cs i).pc = (q : ℕ) := by
      rw [hpcH, show (∑ p : Fin P.length, (p : ℕ) * (A i p + Z i p))
        = (q : ℕ) * (A i q + Z i q) from hcollapse _, hq1, mul_one]
    have hpcLt : (cs i).pc < P.length := by rw [hpcq]; exact q.isLt
    have hAZ : (A i q = 1 ∧ Z i q = 0) ∨ (A i q = 0 ∧ Z i q = 1) := by omega
    have hsumA : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * A i p) = f q * A i q :=
      fun f => sum_eq_of_vanishing fun p hp => by
        have := hq0 p hp; rw [show A i p = 0 from by omega, Nat.mul_zero]
    have hsumZ : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * Z i p) = f q * Z i q :=
      fun f => sum_eq_of_vanishing fun p hp => by
        have := hq0 p hp; rw [show Z i p = 0 from by omega, Nat.mul_zero]
    have hget : step P (cs i) = (P.get ⟨(cs i).pc, hpcLt⟩).exec (cs i).regs :=
      step_of_getElem? (by simp)
    have hqe : (⟨(cs i).pc, hpcLt⟩ : Fin P.length) = q := Fin.ext hpcq
    rw [hqe] at hget
    have hnext : cs (i + 1) = step P (cs i) := by
      rw [hget]
      rcases hinstr : (P.get q) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩
      ·
        have hZq : Z i q = 0 := by
          have := hzb q
          rw [hinstr] at this
          simpa [Instr.branches] using this
        have hAq : A i q = 1 := by omega
        have hpcn : (cs (i + 1)).pc = j := by
          rw [hpcN, Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
            hsumZ (fun p => (P.get p).jumpZero), hAq, hZq, hinstr]
          simp [Instr.jumpPos]
        have hrn : ∀ s, (cs (i + 1)).regs s
            = (cs i).regs s + (if r = s then 1 else 0) := by
          intro s
          have hu := hupd s
          rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hAq,
            hinstr] at hu
          simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one, Nat.add_zero] at hu
          exact hu
        simp only [Instr.exec]
        refine config_ext (by simpa using hpcn) fun s => ?_
        change (cs (i + 1)).regs s = Function.update (cs i).regs r ((cs i).regs r + 1) s
        rcases eq_or_ne s r with rfl | hs
        · rw [Function.update_self]
          have h1 := hrn s
          rw [if_pos rfl] at h1
          omega
        · rw [Function.update_of_ne hs]
          have h1 := hrn s
          rw [if_neg (Ne.symm hs)] at h1
          omega
      · rcases hAZ with ⟨hAq, hZq⟩ | ⟨hAq, hZq⟩
        ·
          have hloss : (∑ p : Fin P.length, (P.get p).lossAt r * A i p) = 1 := by
            rw [hsumA (fun p => (P.get p).lossAt r), hAq, hinstr]
            simp [Instr.lossAt]
          have hpos : 0 < (cs i).regs r := by have := hres r; omega
          have hpcn : (cs (i + 1)).pc = jpos := by
            rw [hpcN, Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
              hsumZ (fun p => (P.get p).jumpZero), hAq, hZq, hinstr]
            simp [Instr.jumpPos]
          have hrn : ∀ s, (cs (i + 1)).regs s + (if r = s then 1 else 0) = (cs i).regs s := by
            intro s
            have hu := hupd s
            rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hAq,
              hinstr] at hu
            simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one, Nat.add_zero] at hu
            exact hu
          simp only [Instr.exec]
          rw [if_neg (by omega : ¬ (cs i).regs r = 0)]
          refine config_ext (by simpa using hpcn) fun s => ?_
          change (cs (i + 1)).regs s = Function.update (cs i).regs r ((cs i).regs r - 1) s
          rcases eq_or_ne s r with rfl | hs
          · rw [Function.update_self]
            have h1 := hrn s
            rw [if_pos rfl] at h1
            omega
          · rw [Function.update_of_ne hs]
            have h1 := hrn s
            rw [if_neg (Ne.symm hs)] at h1
            omega
        ·
          have hzsum : (∑ p : Fin P.length, (P.get p).lossAt r * Z i p) = 1 := by
            rw [hsumZ (fun p => (P.get p).lossAt r), hZq, hinstr]
            simp [Instr.lossAt]
          have hr0 : (cs i).regs r = 0 := hzero r hzsum
          have hpcn : (cs (i + 1)).pc = jzero := by
            rw [hpcN, Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
              hsumZ (fun p => (P.get p).jumpZero), hAq, hZq, hinstr]
            simp [Instr.jumpZero]
          have hrn : ∀ s, (cs (i + 1)).regs s = (cs i).regs s := by
            intro s
            have hu := hupd s
            rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s),
              hAq] at hu
            simp only [Nat.mul_zero, Nat.add_zero] at hu
            exact hu
          simp only [Instr.exec]
          rw [if_pos hr0]
          exact config_ext (by simpa using hpcn) fun s => by simpa using hrn s
    have hfits : FitsConfig w (step P (cs i)) := by rw [← hnext]; exact hfit (i + 1)
    have := encodedStep_configCode (hfit i) hfits hpcLt
    rwa [← hnext] at this
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.SelectorRegsGlobal
section
namespace Hilbert10
namespace RegisterMachine
variable {k : ℕ} {P : Program (k + 1)} {w n R : ℕ}
def laneMaskAt (W w t : ℕ) : ℕ := (2 ^ w - 1) * geom (2 ^ W) t
def bitMaskAt (W t : ℕ) : ℕ := geom (2 ^ W) t
theorem lane_normAt {W w t X : ℕ} (hv : w ≤ W) (h : Nat.IsBinarySubmask X (laneMaskAt W w t)) :
    X = fieldsCode W (fun i : Fin t => configField W X i) ∧
      ∀ i : Fin t, configField W X i < 2 ^ w :=
  packed_eq_fieldsCode hv h
theorem selector_normAt {W t S : ℕ} (hW : 1 ≤ W)
    (h : Nat.IsBinarySubmask S (bitMaskAt W t)) :
    S = fieldsCode W (fun i : Fin t => configField W S i) ∧
      ∀ i : Fin t, configField W S i < 2 := by
  have hb : Nat.IsBinarySubmask S ((2 ^ 1 - 1) * geom (2 ^ W) t) := by
    simpa [bitMaskAt] using h
  have := packed_eq_fieldsCode (v := 1) (W := W) hW hb
  simpa using this
theorem laneOfAt {W w t : ℕ} (hv : w ≤ W) (f : Fin t → ℕ) (hf : ∀ i, f i < 2 ^ w) :
    Nat.IsBinarySubmask (fieldsCode W f) (laneMaskAt W w t) := by
  have hlt : (2 : ℕ) ^ w ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hv
  rw [laneMaskAt]
  refine (isBinarySubmask_constMask_iff hv).mpr
    ⟨fieldsCode_lt (fun i => lt_of_lt_of_le (hf i) hlt), fun i hi => ?_⟩
  rw [field_fieldsCode (fun j => lt_of_lt_of_le (hf j) hlt) ⟨i, hi⟩]
  exact hf ⟨i, hi⟩
theorem bitOfAt {W t : ℕ} (hW : 1 ≤ W) (f : Fin t → ℕ) (hf : ∀ i, f i < 2) :
    Nat.IsBinarySubmask (fieldsCode W f) (bitMaskAt W t) := by
  have hlt : (2 : ℕ) ≤ 2 ^ W := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  rw [bitMaskAt, show geom (2 ^ W) t = (2 ^ 1 - 1) * geom (2 ^ W) t from by norm_num]
  refine (isBinarySubmask_constMask_iff (v := 1) hW).mpr
    ⟨fieldsCode_lt (fun i => lt_of_lt_of_le (hf i) hlt), fun i hi => ?_⟩
  rw [field_fieldsCode (fun j => lt_of_lt_of_le (hf j) hlt) ⟨i, hi⟩]
  simpa using hf ⟨i, hi⟩
def branchIdx (P : Program (k + 1)) : Fin P.length ⊕ Fin P.length → ℕ
  | .inl p => (p : ℕ)
  | .inr p => (p : ℕ)
def branchTgt (P : Program (k + 1)) : Fin P.length ⊕ Fin P.length → ℕ
  | .inl p => (P.get p).jumpPos
  | .inr p => (P.get p).jumpZero
theorem branchIdx_lt (hlen : P.length < 2 ^ w) (c : Fin P.length ⊕ Fin P.length) :
    branchIdx P c < 2 ^ w := by
  cases c with
  | inl p => exact lt_of_lt_of_le p.isLt (by omega)
  | inr p => exact lt_of_lt_of_le p.isLt (by omega)
theorem two_pow_lt_block (w k : ℕ) : 2 ^ w < 2 ^ (w * (k + 2) + 1) :=
  Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
theorem two_mul_length_lt_block (hlen : P.length < 2 ^ w) :
    2 * P.length < 2 ^ (w * (k + 2) + 1) := by
  have h1 : (2 : ℕ) ^ (w + 1) ≤ 2 ^ (w * (k + 2) + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h2 : (2 : ℕ) ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
  omega
theorem zero_carry_block {x s z : ℕ} (hx : x < 2 ^ w) (hs : s ≤ 1) (hz : z < 2 ^ w) :
    x + s * (2 ^ w - 1) + z < 2 ^ (w * (k + 2) + 1) := by
  have hpos : 0 < (2 : ℕ) ^ w := Nat.two_pow_pos w
  have hpos2 : 0 < (2 : ℕ) ^ (w * (k + 2) + 1) := Nat.two_pow_pos _
  have hdouble : (2 : ℕ) ^ (w * (k + 2) + 1) = 2 * 2 ^ (w * (k + 2)) := by rw [pow_succ]; ring
  have hsq : (2 : ℕ) ^ w * 2 ^ w ≤ 2 ^ (w * (k + 2)) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hsb : s * (2 ^ w - 1) ≤ 2 ^ w - 1 := by
    calc s * (2 ^ w - 1) ≤ 1 * (2 ^ w - 1) := Nat.mul_le_mul_right _ hs
      _ = 2 ^ w - 1 := one_mul _
  rcases Nat.lt_or_ge (2 ^ w) 2 with hsmall | hbig
  · have h1 : (2 : ℕ) ^ w = 1 := by omega
    have hzero : x + s * (2 ^ w - 1) + z = 0 := by rw [h1]; omega
    omega
  · have h4 : 2 * 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ hbig
    omega
def GlobalConditionsK (P : Program (k + 1)) (w n R : ℕ) (X : Fin (k + 2) → ℕ)
    (S : Fin P.length ⊕ Fin P.length → ℕ) (Res Zres : Fin (k + 1) → ℕ) : Prop :=
  P.length < 2 ^ w ∧
  (∀ j, Nat.IsBinarySubmask (X j) (laneMaskAt (w * (k + 2) + 1) w (n + 1))) ∧
  R = ∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * X j ∧
  (∀ c, Nat.IsBinarySubmask (S c) (bitMaskAt (w * (k + 2) + 1) n)) ∧
  (∑ c, S c) = bitMaskAt (w * (k + 2) + 1) n ∧
  X 0 % (2 ^ (w * (k + 2) + 1)) ^ n = ∑ c, branchIdx P c * S c ∧
  X 0 / 2 ^ (w * (k + 2) + 1) = ∑ c, branchTgt P c * S c ∧
  (∀ r, X r.succ / 2 ^ (w * (k + 2) + 1)
      + ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p)
    = X r.succ % (2 ^ (w * (k + 2) + 1)) ^ n
      + ∑ p : Fin P.length, (P.get p).gainAt r * S (.inl p)) ∧
  (∀ p, (P.get p).branches = 0 → S (.inr p) = 0) ∧
  (∀ r, X r.succ % (2 ^ (w * (k + 2) + 1)) ^ n
      + (∑ p : Fin P.length, (P.get p).lossAt r * S (.inr p)) * (2 ^ w - 1) + Zres r
    = laneMaskAt (w * (k + 2) + 1) w n) ∧
  (∀ r, Nat.IsBinarySubmask (Zres r) (laneMaskAt (w * (k + 2) + 1) w n)) ∧
  (∀ r, X r.succ % (2 ^ (w * (k + 2) + 1)) ^ n
    = Res r + ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p)) ∧
  (∀ r, Nat.IsBinarySubmask (Res r) (laneMaskAt (w * (k + 2) + 1) w n)) ∧
  (∀ c, S c = 0 ∨ branchTgt P c < 2 ^ w)
theorem globalConditionsK_sound {X : Fin (k + 2) → ℕ}
    {S : Fin P.length ⊕ Fin P.length → ℕ} {Res Zres : Fin (k + 1) → ℕ}
    (h : GlobalConditionsK P w n R X S Res Zres) :
    P.length < 2 ^ w ∧
      Nat.IsBinarySubmask R (guardMask (w * (k + 2)) (n + 1)) ∧
      ∀ i < n, EncodedStep P w (configField (w * (k + 2) + 1) R i)
        (configField (w * (k + 2) + 1) R (i + 1)) := by
  obtain ⟨hlen, hmX, hR, hmS, hsum, hpcEq, hjump, hupd, hzb, hzeq, hzm, hres, hresm, htgt⟩ := h
  have hwW : w ≤ w * (k + 2) + 1 := by nlinarith
  have h1W : 1 ≤ w * (k + 2) + 1 := by omega
  have hwlt : (2 : ℕ) ^ w < 2 ^ (w * (k + 2) + 1) := two_pow_lt_block w k
  have hpowmul : ((2 : ℕ) ^ w) ^ (k + 2) = 2 ^ (w * (k + 2)) := by rw [← pow_mul]
  have hstep : (2 : ℕ) ^ (w * (k + 2)) < 2 ^ (w * (k + 2) + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have eX : ∀ j, X j = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin (n + 1) => configField (w * (k + 2) + 1) (X j) i) :=
    fun j => (lane_normAt hwW (hmX j)).1
  have bX : ∀ j, ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) (X j) i < 2 ^ w :=
    fun j => (lane_normAt hwW (hmX j)).2
  have eS : ∀ c, S c = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i) :=
    fun c => (selector_normAt h1W (hmS c)).1
  have bS : ∀ c, ∀ i : Fin n, configField (w * (k + 2) + 1) (S c) i < 2 :=
    fun c => (selector_normAt h1W (hmS c)).2
  have eRes : ∀ r, Res r = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => configField (w * (k + 2) + 1) (Res r) i) :=
    fun r => (lane_normAt hwW (hresm r)).1
  have bRes : ∀ r, ∀ i : Fin n, configField (w * (k + 2) + 1) (Res r) i < 2 ^ w :=
    fun r => (lane_normAt hwW (hresm r)).2
  have bZres : ∀ r, ∀ i : Fin n, configField (w * (k + 2) + 1) (Zres r) i < 2 ^ w :=
    fun r => (lane_normAt hwW (hzm r)).2
  have eZres : ∀ r, Zres r = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => configField (w * (k + 2) + 1) (Zres r) i) :=
    fun r => (lane_normAt hwW (hzm r)).1
  have hbd : ∀ i : Fin (n + 1),
      fieldsCode w (fun j : Fin (k + 2) => configField (w * (k + 2) + 1) (X j) i)
        < 2 ^ (w * (k + 2) + 1) := by
    intro i
    have h1 := fieldsCode_lt (w := w) (fun j : Fin (k + 2) => bX j i)
    omega
  have hRe : R = fieldsCode (w * (k + 2) + 1) (fun i : Fin (n + 1) =>
      fieldsCode w (fun j : Fin (k + 2) => configField (w * (k + 2) + 1) (X j) i)) := by
    rw [hR, show (∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * X j)
        = ∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * fieldsCode (w * (k + 2) + 1)
          (fun i : Fin (n + 1) => configField (w * (k + 2) + 1) (X j) i) from
      Finset.sum_congr rfl fun j _ => congrArg _ (eX j),
      fieldsCode_sum_smul]
    exact congrArg _ (funext fun i => (fieldsCode_eq_sum w _).symm)
  have hblk : ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) R i
      = fieldsCode w (fun j : Fin (k + 2) => configField (w * (k + 2) + 1) (X j) i) := by
    intro i
    rw [hRe, field_fieldsCode hbd i]
  have hRblk : ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) R i < 2 ^ (w * (k + 2)) := by
    intro i
    rw [hblk i]
    have h1 := fieldsCode_lt (w := w) (fun j : Fin (k + 2) => bX j i)
    omega
  have hRlt : R < (2 ^ (w * (k + 2) + 1)) ^ (n + 1) := by
    rw [hRe]
    exact fieldsCode_lt hbd
  refine ⟨hlen, isBinarySubmask_guardMask_iff.mpr ⟨hRlt, fun i hi => hRblk ⟨i, hi⟩⟩, ?_⟩
  set cs : ℕ → Config (k + 1) :=
    fun i => decodeConfig w (configField (w * (k + 2) + 1) R i) with hcs
  have hcode : ∀ i : Fin (n + 1), configCode w (cs i) = configField (w * (k + 2) + 1) R i :=
    fun i => configCode_decodeConfig (by simpa using hRblk i)
  have hfitcs : ∀ i, FitsConfig w (cs i) := fun _ => fits_decodeConfig
  have hlane : ∀ (i : Fin (n + 1)) (j : Fin (k + 2)),
      configField w (configField (w * (k + 2) + 1) R i) (j : ℕ)
        = configField (w * (k + 2) + 1) (X j) i := by
    intro i j
    rw [hblk i, field_fieldsCode (fun j => bX j i) j]
  have hpcv : ∀ i : Fin (n + 1), (cs i).pc = configField (w * (k + 2) + 1) (X 0) i := by
    intro i
    change configField w (configField (w * (k + 2) + 1) R i) 0 = _
    exact hlane i 0
  have hregv : ∀ (i : Fin (n + 1)) (r : Fin (k + 1)),
      (cs i).regs r = configField (w * (k + 2) + 1) (X r.succ) i := by
    intro i r
    change configField w (configField (w * (k + 2) + 1) R i) ((r : ℕ) + 1) = _
    exact hlane i r.succ
  have hone : ∀ i : Fin n,
      (∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i) = 1 := by
    have hbit : bitMaskAt (w * (k + 2) + 1) n
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 1) := by
      rw [fieldsCode_const]; simp [bitMaskAt]
    have hkey : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => ∑ c : Fin P.length ⊕ Fin P.length,
          configField (w * (k + 2) + 1) (S c) i)
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 1) := by
      rw [← fieldsCode_sum (w * (k + 2) + 1) Finset.univ
        (fun c => fun i : Fin n => configField (w * (k + 2) + 1) (S c) i),
        show (∑ c : Fin P.length ⊕ Fin P.length, fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i))
            = ∑ c : Fin P.length ⊕ Fin P.length, S c from
          Finset.sum_congr rfl fun c _ => (eS c).symm, hsum, hbit]
    have hcard : Fintype.card (Fin P.length ⊕ Fin P.length) = 2 * P.length := by
      rw [Fintype.card_sum, Fintype.card_fin]; ring
    have h2L : 2 * P.length < 2 ^ (w * (k + 2) + 1) := two_mul_length_lt_block hlen
    have hbdd : ∀ i : Fin n,
        (∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i)
          < 2 ^ (w * (k + 2) + 1) := by
      intro i
      have hle : (∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i)
          ≤ ∑ _c : Fin P.length ⊕ Fin P.length, 1 :=
        Finset.sum_le_sum fun c _ => by have := bS c i; omega
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard] at hle
      omega
    have hone_lt : (1 : ℕ) < 2 ^ (w * (k + 2) + 1) := by
      calc (1 : ℕ) < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (w * (k + 2) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact fun i => congrFun (fieldsCode_injective hbdd (fun _ => hone_lt) hkey) i
  have honeL : ∀ i : Fin n, (∑ p : Fin P.length,
      (configField (w * (k + 2) + 1) (S (.inl p)) i
        + configField (w * (k + 2) + 1) (S (.inr p)) i)) = 1 := by
    intro i
    calc (∑ p : Fin P.length, (configField (w * (k + 2) + 1) (S (.inl p)) i
          + configField (w * (k + 2) + 1) (S (.inr p)) i))
        = (∑ p : Fin P.length, configField (w * (k + 2) + 1) (S (.inl p)) i)
            + ∑ p : Fin P.length, configField (w * (k + 2) + 1) (S (.inr p)) i :=
          Finset.sum_add_distrib
      _ = ∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i :=
          (Fintype.sum_sum_type (fun c => configField (w * (k + 2) + 1) (S c) i)).symm
      _ = 1 := hone i
  have hmod : ∀ j : Fin (k + 2), X j % (2 ^ (w * (k + 2) + 1)) ^ n
      = fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X j) i) := by
    intro j
    conv_lhs => rw [eX j]
    exact fieldsCode_mod_pow (fun i => lt_trans (bX j i) hwlt)
  have hdiv : ∀ j : Fin (k + 2), X j / 2 ^ (w * (k + 2) + 1)
      = fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X j) ((i : ℕ) + 1)) := by
    intro j
    conv_lhs => rw [eX j]
    exact fieldsCode_div _ _ (lt_trans (bX j 0) hwlt)
  have hsubA : ∀ (g : Fin P.length → ℕ), (∀ p, g p ≤ 1) → ∀ i : Fin n,
      (∑ p : Fin P.length, g p * configField (w * (k + 2) + 1) (S (.inl p)) i) ≤ 1 :=
    fun g hg i => (subSum_le_one hg (honeL i)).1
  have hsubZ : ∀ (g : Fin P.length → ℕ), (∀ p, g p ≤ 1) → ∀ i : Fin n,
      (∑ p : Fin P.length, g p * configField (w * (k + 2) + 1) (S (.inr p)) i) ≤ 1 :=
    fun g hg i => (subSum_le_one hg (honeL i)).2
  have hlossle : ∀ r : Fin (k + 1), ∀ p : Fin P.length, (P.get p).lossAt r ≤ 1 :=
    fun r p => Instr.lossAt_le_one r _
  have hgainle : ∀ r : Fin (k + 1), ∀ p : Fin P.length, (P.get p).gainAt r ≤ 1 :=
    fun r p => Instr.gainAt_le_one r _
  have hA : ∀ i : Fin n, configField (w * (k + 2) + 1) (X 0) i
      = ∑ p : Fin P.length, (p : ℕ) * (configField (w * (k + 2) + 1) (S (.inl p)) i
        + configField (w * (k + 2) + 1) (S (.inr p)) i) := by
    have heq : (∑ c : Fin P.length ⊕ Fin P.length, branchIdx P c * fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i))
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (X 0) i) := by
      rw [← hmod 0, hpcEq]
      exact Finset.sum_congr rfl fun c _ => congrArg _ (eS c).symm
    have hkey := (fieldsCode_selected_smul_eq_iff (m := branchIdx P) hone
      (fun c _ => Or.inr (lt_trans (branchIdx_lt hlen c) hwlt))
      (fun i => lt_trans (bX 0 i.castSucc) hwlt)).mp heq
    intro i
    calc configField (w * (k + 2) + 1) (X 0) i
        = ∑ c : Fin P.length ⊕ Fin P.length,
            branchIdx P c * configField (w * (k + 2) + 1) (S c) i := (hkey i).symm
      _ = (∑ p : Fin P.length,
            branchIdx P (.inl p) * configField (w * (k + 2) + 1) (S (.inl p)) i)
            + ∑ p : Fin P.length,
              branchIdx P (.inr p) * configField (w * (k + 2) + 1) (S (.inr p)) i :=
          Fintype.sum_sum_type (fun c => branchIdx P c * configField (w * (k + 2) + 1) (S c) i)
      _ = ∑ p : Fin P.length, ((p : ℕ) * configField (w * (k + 2) + 1) (S (.inl p)) i
            + (p : ℕ) * configField (w * (k + 2) + 1) (S (.inr p)) i) :=
          Finset.sum_add_distrib.symm
      _ = ∑ p : Fin P.length, (p : ℕ) * (configField (w * (k + 2) + 1) (S (.inl p)) i
            + configField (w * (k + 2) + 1) (S (.inr p)) i) :=
          Finset.sum_congr rfl fun p _ => (Nat.mul_add _ _ _).symm
  have hB : ∀ i : Fin n, configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1)
      = ∑ p : Fin P.length, ((P.get p).jumpPos * configField (w * (k + 2) + 1) (S (.inl p)) i
        + (P.get p).jumpZero * configField (w * (k + 2) + 1) (S (.inr p)) i) := by
    have heq : (∑ c : Fin P.length ⊕ Fin P.length, branchTgt P c * fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i))
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1)) := by
      rw [← hdiv 0, hjump]
      exact Finset.sum_congr rfl fun c _ => congrArg _ (eS c).symm
    have hkey := (fieldsCode_selected_smul_eq_iff (m := branchTgt P) hone
      (fun c _ => by
        rcases htgt c with hzero | hfit
        · exact Or.inl fun i => by rw [hzero]; simp [configField]
        · exact Or.inr (lt_trans hfit hwlt))
      (fun i => by
        have h1 : configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1) < 2 ^ w :=
          bX 0 ⟨(i : ℕ) + 1, by omega⟩
        exact lt_trans h1 hwlt)).mp heq
    intro i
    calc configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1)
        = ∑ c : Fin P.length ⊕ Fin P.length,
            branchTgt P c * configField (w * (k + 2) + 1) (S c) i := (hkey i).symm
      _ = (∑ p : Fin P.length,
            branchTgt P (.inl p) * configField (w * (k + 2) + 1) (S (.inl p)) i)
            + ∑ p : Fin P.length,
              branchTgt P (.inr p) * configField (w * (k + 2) + 1) (S (.inr p)) i :=
          Fintype.sum_sum_type (fun c => branchTgt P c * configField (w * (k + 2) + 1) (S c) i)
      _ = ∑ p : Fin P.length,
            ((P.get p).jumpPos * configField (w * (k + 2) + 1) (S (.inl p)) i
              + (P.get p).jumpZero * configField (w * (k + 2) + 1) (S (.inr p)) i) :=
          Finset.sum_add_distrib.symm
  have hC : ∀ (r : Fin (k + 1)) (i : Fin n),
      configField (w * (k + 2) + 1) (X r.succ) ((i : ℕ) + 1)
        + ∑ p : Fin P.length,
          (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i
      = configField (w * (k + 2) + 1) (X r.succ) i
        + ∑ p : Fin P.length,
          (P.get p).gainAt r * configField (w * (k + 2) + 1) (S (.inl p)) i := by
    intro r
    have heq : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) ((i : ℕ) + 1)
          + ∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i)
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) i
            + ∑ p : Fin P.length,
              (P.get p).gainAt r * configField (w * (k + 2) + 1) (S (.inl p)) i) := by
      rw [← fieldsCode_add, ← fieldsCode_add, ← fieldsCode_sum_smul, ← fieldsCode_sum_smul,
        ← hdiv r.succ, ← hmod r.succ,
        show (∑ p : Fin P.length, (P.get p).lossAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inl p)) i))
          = ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm,
        show (∑ p : Fin P.length, (P.get p).gainAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inl p)) i))
          = ∑ p : Fin P.length, (P.get p).gainAt r * S (.inl p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm]
      exact hupd r
    refine fun i => congrFun (fieldsCode_injective (fun i => ?_) (fun i => ?_) heq) i
    · have h1 : configField (w * (k + 2) + 1) (X r.succ) ((i : ℕ) + 1) < 2 ^ w :=
        bX r.succ ⟨(i : ℕ) + 1, by omega⟩
      have h2 := hsubA (fun p => (P.get p).lossAt r) (hlossle r) i
      omega
    · have h1 : configField (w * (k + 2) + 1) (X r.succ) (i : ℕ) < 2 ^ w :=
        bX r.succ i.castSucc
      have h2 := hsubA (fun p => (P.get p).gainAt r) (hgainle r) i
      omega
  have hD : ∀ (r : Fin (k + 1)) (i : Fin n),
      configField (w * (k + 2) + 1) (X r.succ) i
      + (∑ p : Fin P.length,
          (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) * (2 ^ w - 1)
      + configField (w * (k + 2) + 1) (Zres r) i = 2 ^ w - 1 := by
    intro r
    have hlaneEq : laneMaskAt (w * (k + 2) + 1) w n
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 2 ^ w - 1) :=
      (fieldsCode_const _ _).symm
    have heq : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) i
          + (∑ p : Fin P.length,
              (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) * (2 ^ w - 1)
          + configField (w * (k + 2) + 1) (Zres r) i)
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 2 ^ w - 1) := by
      rw [← fieldsCode_add, ← fieldsCode_add, ← hlaneEq, ← hzeq r, ← hmod r.succ, ← eZres r,
        show (fun i : Fin n => (∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) * (2 ^ w - 1))
          = (fun i : Fin n => (2 ^ w - 1) * ∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) from
            funext fun i => Nat.mul_comm _ _,
        ← fieldsCode_smul, ← fieldsCode_sum_smul,
        show (∑ p : Fin P.length, (P.get p).lossAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inr p)) i))
          = ∑ p : Fin P.length, (P.get p).lossAt r * S (.inr p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm]
      rw [Nat.mul_comm (2 ^ w - 1)
        (∑ p : Fin P.length, (P.get p).lossAt r * S (.inr p))]
    refine fun i => congrFun (fieldsCode_injective (fun i => ?_)
      (fun _ => lt_trans (by omega : 2 ^ w - 1 < 2 ^ w) hwlt) heq) i
    have h1 : configField (w * (k + 2) + 1) (X r.succ) (i : ℕ) < 2 ^ w := bX r.succ i.castSucc
    exact zero_carry_block h1 (hsubZ (fun p => (P.get p).lossAt r) (hlossle r) i) (bZres r i)
  have hE : ∀ (r : Fin (k + 1)) (i : Fin n),
      configField (w * (k + 2) + 1) (X r.succ) i
        = configField (w * (k + 2) + 1) (Res r) i
          + ∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i := by
    intro r
    have heq : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) i)
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (Res r) i
            + ∑ p : Fin P.length,
              (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i) := by
      rw [← fieldsCode_add, ← fieldsCode_sum_smul, ← hmod r.succ, ← eRes r,
        show (∑ p : Fin P.length, (P.get p).lossAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inl p)) i))
          = ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm]
      exact hres r
    refine fun i => congrFun (fieldsCode_injective
      (fun i => lt_trans (show configField (w * (k + 2) + 1) (X r.succ) (i : ℕ) < 2 ^ w from
        bX r.succ i.castSucc) hwlt) (fun i => ?_) heq) i
    have h1 : configField (w * (k + 2) + 1) (Res r) (i : ℕ) < 2 ^ w := bRes r i
    have h2 := hsubA (fun p => (P.get p).lossAt r) (hlossle r) i
    omega
  intro i hi
  rw [show configField (w * (k + 2) + 1) R i = configCode w (cs i) from (hcode ⟨i, by omega⟩).symm,
    show configField (w * (k + 2) + 1) R (i + 1) = configCode w (cs (i + 1)) from
      (hcode ⟨i + 1, by omega⟩).symm]
  refine (blockStepK_iff P w n cs hfitcs).mpr
    ⟨fun i p => configField (w * (k + 2) + 1) (S (.inl p)) i,
      fun i p => configField (w * (k + 2) + 1) (S (.inr p)) i,
      fun i r => configField (w * (k + 2) + 1) (Res r) i, ?_⟩ i hi
  intro j hj
  dsimp only
  refine ⟨honeL ⟨j, hj⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (cs j).pc = configField (w * (k + 2) + 1) (X 0) j from hpcv ⟨j, by omega⟩]
    exact hA ⟨j, hj⟩
  · rw [show (cs (j + 1)).pc = configField (w * (k + 2) + 1) (X 0) (j + 1) from
      hpcv ⟨j + 1, by omega⟩]
    exact hB ⟨j, hj⟩
  · intro r
    rw [show (cs (j + 1)).regs r = configField (w * (k + 2) + 1) (X r.succ) (j + 1) from
        hregv ⟨j + 1, by omega⟩ r,
      show (cs j).regs r = configField (w * (k + 2) + 1) (X r.succ) j from hregv ⟨j, by omega⟩ r]
    exact hC r ⟨j, hj⟩
  · intro p
    dsimp only
    rcases Nat.eq_zero_or_pos ((P.get p).branches) with hz | hz
    · rw [hzb p hz]
      simp [configField]
    · have h1 : configField (w * (k + 2) + 1) (S (.inr p)) j < 2 := bS (.inr p) ⟨j, hj⟩
      omega
  · intro r hzsum
    have hd := hD r ⟨j, hj⟩
    dsimp only at hd
    rw [hzsum, one_mul] at hd
    rw [show (cs j).regs r = configField (w * (k + 2) + 1) (X r.succ) j from hregv ⟨j, by omega⟩ r]
    have h1 : configField (w * (k + 2) + 1) (X r.succ) j < 2 ^ w :=
      bX r.succ (⟨j, by omega⟩ : Fin (n + 1))
    have h2 : configField (w * (k + 2) + 1) (Zres r) j < 2 ^ w := bZres r (⟨j, hj⟩ : Fin n)
    have h3 : 0 < (2 : ℕ) ^ w := Nat.two_pow_pos w
    omega
  · intro r
    rw [show (cs j).regs r = configField (w * (k + 2) + 1) (X r.succ) j from hregv ⟨j, by omega⟩ r]
    exact hE r ⟨j, hj⟩
  · exact fun r => bRes r ⟨j, hj⟩
  · intro p hA1
    dsimp only at hA1
    rcases htgt (.inl p) with hzero | hfit
    · rw [hzero] at hA1; simp [configField] at hA1
    · exact hfit
  · intro p hZ1
    dsimp only at hZ1
    rcases htgt (.inr p) with hzero | hfit
    · rw [hzero] at hZ1; simp [configField] at hZ1
    · exact hfit
  · exact (hfitcs (j + 1)).1
  · exact (hfitcs (j + 1)).2
theorem globalConditionsK_complete (hlen : P.length < 2 ^ w)
    (hmask : Nat.IsBinarySubmask R (guardMask (w * (k + 2)) (n + 1)))
    (hstep : ∀ i < n, EncodedStep P w (configField (w * (k + 2) + 1) R i)
      (configField (w * (k + 2) + 1) R (i + 1))) :
    ∃ (X : Fin (k + 2) → ℕ) (S : Fin P.length ⊕ Fin P.length → ℕ)
      (Res Zres : Fin (k + 1) → ℕ), GlobalConditionsK P w n R X S Res Zres := by
  have hwW : w ≤ w * (k + 2) + 1 := by nlinarith
  have h1W : 1 ≤ w * (k + 2) + 1 := by omega
  have hwlt : (2 : ℕ) ^ w < 2 ^ (w * (k + 2) + 1) := two_pow_lt_block w k
  obtain ⟨hRlt, hRblk⟩ := isBinarySubmask_guardMask_iff.mp hmask
  have hRlt' : R < (2 ^ (w * (k + 2) + 1)) ^ (n + 1) := hRlt
  set cs : ℕ → Config (k + 1) :=
    fun i => decodeConfig w (configField (w * (k + 2) + 1) R i) with hcs
  have hblkR : ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) R i < 2 ^ (w * (k + 2)) :=
    fun i => hRblk i i.isLt
  have hfitcs : ∀ i, FitsConfig w (cs i) := fun _ => fits_decodeConfig
  have hcode : ∀ i : Fin (n + 1), configCode w (cs i) = configField (w * (k + 2) + 1) R i :=
    fun i => configCode_decodeConfig (by simpa using hblkR i)
  have hstep' : ∀ i < n,
      EncodedStep P w (configCode w (cs i)) (configCode w (cs (i + 1))) := by
    intro i hi
    rw [show configCode w (cs i) = configField (w * (k + 2) + 1) R i from hcode ⟨i, by omega⟩,
      show configCode w (cs (i + 1)) = configField (w * (k + 2) + 1) R (i + 1) from
        hcode ⟨i + 1, by omega⟩]
    exact hstep i hi
  obtain ⟨A, Z, res, hbs⟩ := (blockStepK_iff P w n cs hfitcs).mp hstep'
  have hbs' : ∀ i : Fin n, BlockStepK P w (cs (i : ℕ)).pc (cs ((i : ℕ) + 1)).pc
      (cs (i : ℕ)).regs (cs ((i : ℕ) + 1)).regs (res (i : ℕ)) (A (i : ℕ)) (Z (i : ℕ)) :=
    fun i => hbs i i.isLt
  set lane : Fin (k + 2) → Fin (n + 1) → ℕ :=
    fun j i => (@Fin.cons (k + 1) (fun _ => ℕ) (cs (i : ℕ)).pc (cs (i : ℕ)).regs) j with hlane
  have hlaneb : ∀ (j : Fin (k + 2)) (i : Fin (n + 1)), lane j i < 2 ^ w := by
    intro j i
    refine Fin.cases ?_ ?_ j
    · simpa [hlane] using (hfitcs (i : ℕ)).1
    · intro r; simpa [hlane] using (hfitcs (i : ℕ)).2 r
  have hlane0 : ∀ i : Fin (n + 1), lane 0 i = (cs (i : ℕ)).pc := fun i => by simp [hlane]
  have hlaneS : ∀ (r : Fin (k + 1)) (i : Fin (n + 1)),
      lane r.succ i = (cs (i : ℕ)).regs r := fun r i => by simp [hlane]
  set selv : Fin P.length ⊕ Fin P.length → Fin n → ℕ :=
    Sum.elim (fun p i => A (i : ℕ) p) (fun p i => Z (i : ℕ) p) with hselv
  have hone : ∀ i : Fin n, (∑ c : Fin P.length ⊕ Fin P.length, selv c i) = 1 := by
    intro i
    calc (∑ c : Fin P.length ⊕ Fin P.length, selv c i)
        = (∑ p : Fin P.length, A (i : ℕ) p) + ∑ p : Fin P.length, Z (i : ℕ) p :=
          Fintype.sum_sum_type (fun c => selv c i)
      _ = ∑ p : Fin P.length, (A (i : ℕ) p + Z (i : ℕ) p) := Finset.sum_add_distrib.symm
      _ = 1 := (hbs' i).1
  have hbnd : ∀ (c : Fin P.length ⊕ Fin P.length) (i : Fin n), selv c i < 2 := by
    intro c i
    have hle : selv c i ≤ ∑ c' : Fin P.length ⊕ Fin P.length, selv c' i :=
      Finset.single_le_sum (f := fun c' => selv c' i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)
    rw [hone i] at hle
    omega
  have hbitEq : bitMaskAt (w * (k + 2) + 1) n
      = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 1) := by
    rw [fieldsCode_const]; simp [bitMaskAt]
  have hlaneEq : laneMaskAt (w * (k + 2) + 1) w n
      = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 2 ^ w - 1) :=
    (fieldsCode_const _ _).symm
  have hmod : ∀ j : Fin (k + 2),
      (fieldsCode (w * (k + 2) + 1) (lane j)) % (2 ^ (w * (k + 2) + 1)) ^ n
        = fieldsCode (w * (k + 2) + 1) (fun i : Fin n => lane j i.castSucc) :=
    fun j => fieldsCode_mod_pow (fun i => lt_trans (hlaneb j i) hwlt)
  have hdiv : ∀ j : Fin (k + 2),
      (fieldsCode (w * (k + 2) + 1) (lane j)) / 2 ^ (w * (k + 2) + 1)
        = fieldsCode (w * (k + 2) + 1) (fun i : Fin n => lane j i.succ) :=
    fun j => fieldsCode_div _ _ (lt_trans (hlaneb j 0) hwlt)
  have hzsum : ∀ (r : Fin (k + 1)) (i : Fin n),
      (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) ≤ 1 :=
    fun r i => (subSum_le_one (fun p => Instr.lossAt_le_one r _) (hbs' i).1).2
  have hzres : ∀ (r : Fin (k + 1)) (i : Fin n),
      (cs (i : ℕ)).regs r
        + (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) * (2 ^ w - 1)
        + ((2 ^ w - 1) - ((cs (i : ℕ)).regs r
          + (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) * (2 ^ w - 1)))
      = 2 ^ w - 1 := by
    intro r i
    have h1 : (cs (i : ℕ)).regs r < 2 ^ w := (hfitcs (i : ℕ)).2 r
    have h2 := hzsum r i
    rcases (by omega : (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) = 0
        ∨ (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) = 1) with h | h
    · rw [h]; omega
    · rw [h, (hbs' i).2.2.2.2.2.1 r h]; omega
  refine ⟨fun j => fieldsCode (w * (k + 2) + 1) (lane j),
    fun c => fieldsCode (w * (k + 2) + 1) (selv c),
    fun r => fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => res (i : ℕ) r),
    fun r => fieldsCode (w * (k + 2) + 1) (fun i : Fin n =>
      (2 ^ w - 1) - ((cs (i : ℕ)).regs r
        + (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) * (2 ^ w - 1))),
    hlen, fun j => laneOfAt hwW _ (hlaneb j), ?_, fun c => bitOfAt h1W _ (hbnd c), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin (n + 1) => configField (w * (k + 2) + 1) R i) = R :=
      fieldsCode_configField hRlt'
    calc R = fieldsCode (w * (k + 2) + 1) (fun i : Fin (n + 1) => configCode w (cs (i : ℕ))) := by
          rw [← h1]
          exact congrArg _ (funext fun i => (hcode i).symm)
      _ = ∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * fieldsCode (w * (k + 2) + 1) (lane j) :=
          fieldsCode_configCode_eq_lanes w (fun i : Fin (n + 1) => cs (i : ℕ))
  ·
    dsimp only
    rw [fieldsCode_sum (w * (k + 2) + 1) Finset.univ selv, hbitEq]
    exact congrArg _ (funext hone)
  ·
    dsimp only
    rw [hmod 0, fieldsCode_sum_smul]
    refine congrArg _ (funext fun i => ?_)
    calc lane 0 i.castSucc = (cs (i : ℕ)).pc := hlane0 i.castSucc
      _ = ∑ p : Fin P.length, (p : ℕ) * (A (i : ℕ) p + Z (i : ℕ) p) := (hbs' i).2.1
      _ = ∑ p : Fin P.length, ((p : ℕ) * A (i : ℕ) p + (p : ℕ) * Z (i : ℕ) p) :=
          Finset.sum_congr rfl fun p _ => Nat.mul_add _ _ _
      _ = (∑ p : Fin P.length, (p : ℕ) * A (i : ℕ) p)
            + ∑ p : Fin P.length, (p : ℕ) * Z (i : ℕ) p := Finset.sum_add_distrib
      _ = ∑ c : Fin P.length ⊕ Fin P.length, branchIdx P c * selv c i :=
          (Fintype.sum_sum_type (fun c => branchIdx P c * selv c i)).symm
  ·
    dsimp only
    rw [hdiv 0, fieldsCode_sum_smul]
    refine congrArg _ (funext fun i => ?_)
    calc lane 0 i.succ = (cs ((i : ℕ) + 1)).pc := hlane0 i.succ
      _ = ∑ p : Fin P.length, ((P.get p).jumpPos * A (i : ℕ) p
            + (P.get p).jumpZero * Z (i : ℕ) p) := (hbs' i).2.2.1
      _ = (∑ p : Fin P.length, (P.get p).jumpPos * A (i : ℕ) p)
            + ∑ p : Fin P.length, (P.get p).jumpZero * Z (i : ℕ) p := Finset.sum_add_distrib
      _ = ∑ c : Fin P.length ⊕ Fin P.length, branchTgt P c * selv c i :=
          (Fintype.sum_sum_type (fun c => branchTgt P c * selv c i)).symm
  ·
    intro r
    dsimp only
    rw [hdiv r.succ, hmod r.succ, fieldsCode_sum_smul, fieldsCode_sum_smul, fieldsCode_add,
      fieldsCode_add]
    refine congrArg _ (funext fun i => ?_)
    rw [hlaneS r i.succ, hlaneS r i.castSucc]
    exact (hbs' i).2.2.2.1 r
  ·
    intro p hp
    dsimp only
    have hz : ∀ i : Fin n, Z (i : ℕ) p = 0 := by
      intro i
      have := (hbs' i).2.2.2.2.1 p
      omega
    rw [show selv (.inr p) = (fun _ : Fin n => 0) from funext hz]
    simp
  ·
    intro r
    dsimp only
    rw [hmod r.succ, fieldsCode_sum_smul, Nat.mul_comm (fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => ∑ p : Fin P.length,
          (P.get p).lossAt r * selv (.inr p) i)) (2 ^ w - 1),
      fieldsCode_smul, fieldsCode_add, fieldsCode_add, hlaneEq]
    refine congrArg _ (funext fun i => ?_)
    rw [hlaneS r i.castSucc, Nat.mul_comm (2 ^ w - 1)]
    exact hzres r i
  · intro r
    exact laneOfAt hwW _ fun i => by have := (hfitcs (i : ℕ)).2 r; omega
  ·
    intro r
    dsimp only
    rw [hmod r.succ, fieldsCode_sum_smul, fieldsCode_add]
    refine congrArg _ (funext fun i => ?_)
    rw [hlaneS r i.castSucc]
    exact (hbs' i).2.2.2.2.2.2.1 r
  · intro r
    exact laneOfAt hwW _ fun i => (hbs' i).2.2.2.2.2.2.2.1 r
  ·
    intro c
    dsimp only
    by_cases hall : ∀ i : Fin n, selv c i = 0
    · left
      rw [show selv c = (fun _ : Fin n => 0) from funext hall]
      simp
    · right
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      have h1 : selv c i = 1 := by have := hbnd c i; omega
      cases c with
      | inl p => exact (hbs' i).2.2.2.2.2.2.2.2.1 p h1
      | inr p => exact (hbs' i).2.2.2.2.2.2.2.2.2.1 p h1
theorem globalConditionsK_iff (P : Program (k + 1)) (w n R : ℕ) :
    (P.length < 2 ^ w ∧ Nat.IsBinarySubmask R (guardMask (w * (k + 2)) (n + 1)) ∧
        ∀ i < n, EncodedStep P w (configField (w * (k + 2) + 1) R i)
          (configField (w * (k + 2) + 1) R (i + 1))) ↔
      ∃ (X : Fin (k + 2) → ℕ) (S : Fin P.length ⊕ Fin P.length → ℕ)
        (Res Zres : Fin (k + 1) → ℕ), GlobalConditionsK P w n R X S Res Zres := by
  constructor
  · rintro ⟨hlen, hmask, hstep⟩
    exact globalConditionsK_complete hlen hmask hstep
  · rintro ⟨_, _, _, _, h⟩
    exact globalConditionsK_sound h
end RegisterMachine
end Hilbert10
end

-- Hilbert10.Internal.SelectorRegsDioph
section
namespace Hilbert10
namespace RegisterMachine
variable {α : Type} {k : ℕ}
abbrev RegsWitness (P : Program (k + 1)) :=
  Fin (k + 2) ⊕ (Fin P.length ⊕ Fin P.length) ⊕ Fin (k + 1) ⊕ Fin (k + 1) ⊕ Unit
namespace RegsWitness
abbrev lane {P : Program (k + 1)} (j : Fin (k + 2)) : RegsWitness P := .inl j
abbrev sel {P : Program (k + 1)} (c : Fin P.length ⊕ Fin P.length) : RegsWitness P :=
  .inr (.inl c)
abbrev pos {P : Program (k + 1)} (r : Fin (k + 1)) : RegsWitness P := .inr (.inr (.inl r))
abbrev zero {P : Program (k + 1)} (r : Fin (k + 1)) : RegsWitness P :=
  .inr (.inr (.inr (.inl r)))
abbrev geo {P : Program (k + 1)} : RegsWitness P := .inr (.inr (.inr (.inr ())))
end RegsWitness
open RegsWitness in
def regsBody (P : Program (k + 1)) (N W R : ExpTerm α) :
    Set ((α ⊕ RegsWitness P) → ℕ) :=
  {u | u (.inr geo) * 2 ^ ((W.map Sum.inl).eval u * (k + 2) + 1) + 1
        = u (.inr geo)
          + (2 ^ ((W.map Sum.inl).eval u * (k + 2) + 1)) ^ (N.map Sum.inl).eval u ∧
      GlobalConditionsK P ((W.map Sum.inl).eval u) ((N.map Sum.inl).eval u)
        ((R.map Sum.inl).eval u) (fun j => u (.inr (lane j))) (fun c => u (.inr (sel c)))
        (fun r => u (.inr (pos r))) (fun r => u (.inr (zero r)))}
open RegsWitness in
theorem expDioph_regsBody (P : Program (k + 1)) (N W R : ExpTerm α) :
    ExpDioph (regsBody P N W R) := by
  set W' : ExpTerm (α ⊕ RegsWitness P) := W.map Sum.inl with hW'
  set N' : ExpTerm (α ⊕ RegsWitness P) := N.map Sum.inl with hN'
  set R' : ExpTerm (α ⊕ RegsWitness P) := R.map Sum.inl with hR'
  set pw : ExpTerm (α ⊕ RegsWitness P) := .pow (.const 2) W' with hpw
  set B : ExpTerm (α ⊕ RegsWitness P) :=
    .pow (.const 2) (.add (.mul W' (.const (k + 2))) (.const 1)) with hB
  set Bn : ExpTerm (α ⊕ RegsWitness P) := .pow B N' with hBn
  set vX : Fin (k + 2) → ExpTerm (α ⊕ RegsWitness P) :=
    fun j => .var (.inr (lane j)) with hvX
  set vS : Fin P.length ⊕ Fin P.length → ExpTerm (α ⊕ RegsWitness P) :=
    fun c => .var (.inr (sel c)) with hvS
  set vRes : Fin (k + 1) → ExpTerm (α ⊕ RegsWitness P) :=
    fun r => .var (.inr (pos r)) with hvRes
  set vZres : Fin (k + 1) → ExpTerm (α ⊕ RegsWitness P) :=
    fun r => .var (.inr (zero r)) with hvZres
  set vG : ExpTerm (α ⊕ RegsWitness P) := .var (.inr geo) with hvG
  set laneN : ExpTerm (α ⊕ RegsWitness P) := .mul (.sub pw (.const 1)) vG with hlaneN
  set laneS : ExpTerm (α ⊕ RegsWitness P) :=
    .mul (.sub pw (.const 1)) (.add (.const 1) (.mul B vG)) with hlaneS
  have c14 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ c, u (.inr (sel c)) = 0 ∨ branchTgt P c < 2 ^ W'.eval u} :=
    ExpDioph.fin_and fun c =>
      ExpDioph.or (ExpDioph.of_eq (s := vS c) (t := .const 0))
        (ExpDioph.of_lt (s := .const (branchTgt P c)) (t := pw))
  have c13 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, Nat.IsBinarySubmask (u (.inr (pos r))) (laneN.eval u)} :=
    ExpDioph.fin_and fun r => ExpDioph.of_isBinarySubmask (vRes r) laneN
  have c12 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, (ExpTerm.mod (vX r.succ) Bn).eval u
        = (ExpTerm.add (vRes r) (ExpTerm.sumTerm fun p : Fin P.length =>
            .mul (.const ((P.get p).lossAt r)) (vS (.inl p)))).eval u} :=
    ExpDioph.fin_and fun r => ExpDioph.of_eq
      (s := .mod (vX r.succ) Bn)
      (t := .add (vRes r) (ExpTerm.sumTerm fun p : Fin P.length =>
        .mul (.const ((P.get p).lossAt r)) (vS (.inl p))))
  have c11 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, Nat.IsBinarySubmask (u (.inr (zero r))) (laneN.eval u)} :=
    ExpDioph.fin_and fun r => ExpDioph.of_isBinarySubmask (vZres r) laneN
  have c10 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, (ExpTerm.add (.add (.mod (vX r.succ) Bn)
          (.mul (ExpTerm.sumTerm fun p : Fin P.length =>
            .mul (.const ((P.get p).lossAt r)) (vS (.inr p))) (.sub pw (.const 1))))
        (vZres r)).eval u = laneN.eval u} :=
    ExpDioph.fin_and fun r => ExpDioph.of_eq
      (s := .add (.add (.mod (vX r.succ) Bn)
        (.mul (ExpTerm.sumTerm fun p : Fin P.length =>
          .mul (.const ((P.get p).lossAt r)) (vS (.inr p))) (.sub pw (.const 1)))) (vZres r))
      (t := laneN)
  have c9 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ p, (P.get p).branches = 0 → u (.inr (sel (.inr p))) = 0} :=
    ExpDioph.fin_and fun p => by
      by_cases hp : (P.get p).branches = 0
      · exact (ExpDioph.of_eq (s := vS (.inr p)) (t := .const 0)).congr fun u => by
          simp only [Set.mem_ofPred_eq, hvS, ExpTerm.eval]
          exact ⟨fun h _ => h, fun h => h hp⟩
      · exact ExpDioph.of_true.congr fun u => by
          simp only [Set.mem_univ, true_iff]
          exact fun h => absurd h hp
  have c8 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, (ExpTerm.add (.div (vX r.succ) B) (ExpTerm.sumTerm fun p : Fin P.length =>
          .mul (.const ((P.get p).lossAt r)) (vS (.inl p)))).eval u
        = (ExpTerm.add (.mod (vX r.succ) Bn) (ExpTerm.sumTerm fun p : Fin P.length =>
          .mul (.const ((P.get p).gainAt r)) (vS (.inl p)))).eval u} :=
    ExpDioph.fin_and fun r => ExpDioph.of_eq
      (s := .add (.div (vX r.succ) B) (ExpTerm.sumTerm fun p : Fin P.length =>
        .mul (.const ((P.get p).lossAt r)) (vS (.inl p))))
      (t := .add (.mod (vX r.succ) Bn) (ExpTerm.sumTerm fun p : Fin P.length =>
        .mul (.const ((P.get p).gainAt r)) (vS (.inl p))))
  have c7 := ExpDioph.and (ExpDioph.of_eq (s := .div (vX 0) B)
    (t := ExpTerm.sumTerm fun c => .mul (.const (branchTgt P c)) (vS c)))
    (ExpDioph.and c8 (ExpDioph.and c9 (ExpDioph.and c10
      (ExpDioph.and c11 (ExpDioph.and c12 (ExpDioph.and c13 c14))))))
  have c6 := ExpDioph.and (ExpDioph.of_eq (s := .mod (vX 0) Bn)
    (t := ExpTerm.sumTerm fun c => .mul (.const (branchIdx P c)) (vS c))) c7
  have c5 := ExpDioph.and
    (ExpDioph.of_eq (s := ExpTerm.sumTerm fun c => vS c) (t := vG)) c6
  have c4 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ c, Nat.IsBinarySubmask (u (.inr (sel c))) (vG.eval u)} :=
    ExpDioph.fin_and fun c => ExpDioph.of_isBinarySubmask (vS c) vG
  have c3 := ExpDioph.and (ExpDioph.of_eq (s := R')
    (t := ExpTerm.sumTerm fun j : Fin (k + 2) =>
      .mul (.pow pw (.const (j : ℕ))) (vX j))) (ExpDioph.and c4 c5)
  have c2 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ j, Nat.IsBinarySubmask (u (.inr (lane j))) (laneS.eval u)} :=
    ExpDioph.fin_and fun j => ExpDioph.of_isBinarySubmask (vX j) laneS
  have c1 := ExpDioph.and (ExpDioph.of_lt (s := .const P.length) (t := pw))
    (ExpDioph.and c2 c3)
  have c0 := ExpDioph.and
    (ExpDioph.of_eq (s := .add (.mul vG B) (.const 1)) (t := .add vG Bn)) c1
  refine ExpDioph.congr c0 ?_
  intro u
  have hb : (2 : ℕ) ≤ 2 ^ (W'.eval u * (k + 2) + 1) := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (W'.eval u * (k + 2) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, regsBody, GlobalConditionsK, laneMaskAt,
    bitMaskAt, geom_succ, hlaneN, hlaneS, hpw, hB, hBn, hvX, hvS, hvRes, hvZres, hvG,
    hW', hN', hR', ExpTerm.eval, ExpTerm.eval_sumTerm]
  constructor
  · rintro ⟨hpin, rest⟩
    have hG := geom_unique hb hpin
    refine ⟨hpin, ?_⟩
    rw [← hG]
    exact rest
  · rintro ⟨hpin, rest⟩
    have hG := geom_unique hb hpin
    refine ⟨hpin, ?_⟩
    rw [← hG] at rest
    exact rest
open RegsWitness in
theorem expDioph_stepBundle_regs (P : Program (k + 1)) (N W R : ExpTerm α) :
    ExpDioph (StepBundle P N W R) := by
  refine ExpDioph.congr (ExpDioph.ex (expDioph_regsBody P N W R)) fun v => ?_
  simp only [StepBundle, regsBody, Set.mem_ofPred_eq, ExpTerm.eval_map, Sum.elim_comp_inl,
    Sum.elim_inr, show k + 1 + 1 = k + 2 from rfl]
  rw [globalConditionsK_iff]
  constructor
  · rintro ⟨u, _, h⟩
    exact ⟨fun j => u (lane j), fun c => u (sel c), fun r => u (pos r), fun r => u (zero r), h⟩
  · rintro ⟨X, S, Res, Zres, h⟩
    refine ⟨Sum.elim X (Sum.elim S (Sum.elim Res (Sum.elim Zres
      (fun _ => geom (2 ^ (W.eval v * (k + 2) + 1)) (N.eval v))))), geom_spec _ _, h⟩
theorem aggregation_succ (k : ℕ) : Aggregation (k + 1) :=
  fun P N W R => expDioph_stepBundle_regs P N W R
theorem expDioph_accepts_regs (P : Program (k + 1)) (X Y : ExpTerm α) :
    ExpDioph {v : α → ℕ | Accepts P (X.eval v) (Y.eval v)} :=
  expDioph_accepts (aggregation_succ k) P X Y
theorem dioph_accepts_regs (P : Program (k + 1)) (X Y : ExpTerm α) :
    Dioph {v : α → ℕ | Accepts P (X.eval v) (Y.eval v)} :=
  (expDioph_accepts_regs P X Y).dioph
end RegisterMachine
end Hilbert10
end

-- Hilbert10.DPRM
section
namespace Hilbert10
open Nat.Partrec (Code)
open RegisterMachine
private theorem dioph_code_graph (c : Code) :
    Dioph {v : Fin 2 → ℕ | v 1 ∈ c.eval (v 0)} := by
  obtain ⟨k, P, hP⟩ := exists_machine_graph c
  have hset : {v : Fin 2 → ℕ | v 1 ∈ c.eval (v 0)} = {v : Fin 2 → ℕ | Accepts P (v 0) (v 1)} :=
    Set.ext fun v => (hP (v 0) (v 1)).symm
  rw [hset]
  exact dioph_accepts_regs P (.var 0) (.var 1)
theorem Nat.Partrec.graph_dioph {f : ℕ →. ℕ} (hf : _root_.Nat.Partrec f) :
    Dioph {v : Fin 2 → ℕ | v 1 ∈ f (v 0)} := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf
  have hset : {v : Fin 2 → ℕ | v 1 ∈ f (v 0)} = {v : Fin 2 → ℕ | v 1 ∈ c.eval (v 0)} := by
    rw [hc]
  rw [hset]
  exact dioph_code_graph c
theorem Nat.Partrec.dom_dioph {f : ℕ →. ℕ} (hf : _root_.Nat.Partrec f) :
    Dioph {v : Fin 1 → ℕ | (f (v 0)).Dom} := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf
  obtain ⟨k, P, hP⟩ := exists_machine_graph c
  refine (ExpDioph.congr (ExpDioph.ex (expDioph_accepts_regs P
    (.var (Sum.inl 0)) (.var (Sum.inr ())))) fun v => ?_).dioph
  simp only [Set.mem_ofPred_eq, Part.dom_iff_mem]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w (), by rw [← hc]; exact (hP (v 0) (w ())).mp hw⟩
  · rintro ⟨y, hy⟩
    exact ⟨fun _ => y, (hP (v 0) y).mpr (by rw [hc]; exact hy)⟩
theorem REPred.dioph_nat {R : ℕ → Prop} (h : REPred R) : Dioph {v : Fin 1 → ℕ | R (v 0)} := by
  have hf : Partrec fun a : ℕ =>
      (Part.assert (R a) fun _ => Part.some ()).map fun _ => (0 : ℕ) :=
    h.map (Computable.const (0 : ℕ)).to₂
  set f : ℕ →. ℕ := fun a => (Part.assert (R a) fun _ => Part.some ()).map fun _ => (0 : ℕ)
    with hf_def
  have hdom : ∀ a, (f a).Dom ↔ R a := by
    intro a
    simp [hf_def, Part.assert]
  have hset : {v : Fin 1 → ℕ | R (v 0)} = {v : Fin 1 → ℕ | (f (v 0)).Dom} :=
    Set.ext fun v => (hdom (v 0)).symm
  rw [hset]
  exact Nat.Partrec.dom_dioph (Partrec.nat_iff.mp hf)
end Hilbert10
end


-- LengthUD.Core
section
namespace LengthUD
structure Vec where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq
def Pos (v : Vec) : Prop := 0 < v.a ∧ 0 < v.b ∧ 0 < v.c
def size (v : Vec) : ℤ := v.a + v.b + v.c
def diag (g : ℤ) : Vec := ⟨g, g, g⟩
def L0 (v : Vec) : Vec := ⟨size v, v.b, v.c⟩
def L1 (v : Vec) : Vec := ⟨v.a, size v, v.c⟩
def L2 (v : Vec) : Vec := ⟨v.a, v.b, size v⟩
def rot (v : Vec) : Vec := ⟨v.c, v.a, v.b⟩
def M (v : Vec) : Vec := ⟨size v, v.a, v.b⟩
def A (v : Vec) : Vec :=
  ⟨11*v.a+8*v.b+6*v.c, 6*v.a+5*v.b+2*v.c, 2*v.a+4*v.b+3*v.c⟩
def B (v : Vec) : Vec :=
  ⟨19*v.a+15*v.b+9*v.c, 9*v.a+10*v.b+6*v.c, 6*v.a+3*v.b+4*v.c⟩
inductive Cone : Vec → Prop where
  | base (g : ℤ) (hg : 0 < g) : Cone (diag g)
  | grow0 {v : Vec} : Cone v → Cone (L0 v)
  | grow1 {v : Vec} : Cone v → Cone (L1 v)
  | grow2 {v : Vec} : Cone v → Cone (L2 v)
def wrap (n x : ℤ) : ℤ := if x < n then x else x-n
def localSwap (a b c x : ℤ) : ℤ :=
  if x < a then x+a else
  if x < 2*a then x-a else
  if x < 2*a+b then x+b else
  if x < 2*a+2*b then x-b else
  if x < 2*a+2*b+c then x+c else x-c
def ar (a b c x : ℤ) : ℤ :=
  wrap (2*(a+b+c)) (localSwap a b c x+a+b+c)
def domain (a b c x : ℤ) : Prop := 0 ≤ x ∧ x < 2*(a+b+c)
def Reach {X : Type*} (f : X → X) (x y : X) : Prop := ∃ n : ℕ, (f^[n]) x = y
def Heads (v : Vec) : Prop :=
  Reach (ar v.a v.b v.c) 0 (2*v.a) ∧
  Reach (ar v.a v.b v.c) 0 (2*(v.a+v.b))
abbrev Word := List Bool
inductive Token (V : Type*) where
  | letter : Bool → Token V
  | var : V → Token V
  deriving DecidableEq
def evalWord {V : Type*} (rho : V → Word) (ts : List (Token V)) : Word :=
  ts.flatMap fun t => match t with
  | .letter b => [b]
  | .var v => rho v
def FixedSat {V : Type*} (len : V → ℕ) (lhs rhs : List (Token V)) : Prop :=
  ∃ rho : V → Word, (∀ v, (rho v).length = len v) ∧ evalWord rho lhs = evalWord rho rhs
end LengthUD
end

-- LengthUD.LinearSyntax
section
namespace LengthUD
inductive Lin (X : Type) where
  | const : ℤ → Lin X
  | var : X → Lin X
  | add : Lin X → Lin X → Lin X
  | scale : ℤ → Lin X → Lin X
namespace Lin
def eval {X : Type} (eta : X → ℤ) : Lin X → ℤ
  | .const k => k
  | .var x => eta x
  | .add a b => eval eta a + eval eta b
  | .scale k a => k * eval eta a
def subst {X Y : Type} (f : X → Lin Y) : Lin X → Lin Y
  | .const k => .const k
  | .var x => f x
  | .add a b => .add (subst f a) (subst f b)
  | .scale k a => .scale k (subst f a)
def rename {X Y : Type} (f : X → Y) : Lin X → Lin Y := subst (.var ∘ f)
@[simp] theorem eval_subst {X Y : Type} (f : X → Lin Y) (eta : Y → ℤ) (e : Lin X) :
    eval eta (subst f e) = eval (fun x => eval eta (f x)) e := by
  induction e <;> simp_all [eval, subst]
@[simp] theorem eval_rename {X Y : Type} (f : X → Y) (eta : Y → ℤ) (e : Lin X) :
    eval eta (rename f e) = eval (eta ∘ f) e := by
  simp [rename, Function.comp_def, eval]
theorem eval_congr {X : Type} (e : Lin X) {eta theta : X → ℤ}
    (h : ∀ x, eta x = theta x) : eval eta e = eval theta e := by
  have : eta = theta := funext h
  rw [this]
end Lin
inductive Presburger : Type → Type 1 where
  | equal {X : Type} : Lin X → Lin X → Presburger X
  | le {X : Type} : Lin X → Lin X → Presburger X
  | conj {X : Type} : Presburger X → Presburger X → Presburger X
  | existsInt {X : Type} : Presburger (Option X) → Presburger X
namespace Presburger
def Holds {X : Type} (eta : X → ℤ) : Presburger X → Prop
  | .equal a b => a.eval eta = b.eval eta
  | .le a b => a.eval eta ≤ b.eval eta
  | .conj p q => Holds eta p ∧ Holds eta q
  | .existsInt p => ∃ k : ℤ, Holds (Option.elim · k eta) p
def rename {X Y : Type} (f : X → Y) : Presburger X → Presburger Y
  | .equal a b => .equal (a.rename f) (b.rename f)
  | .le a b => .le (a.rename f) (b.rename f)
  | .conj p q => .conj (rename f p) (rename f q)
  | .existsInt p => .existsInt (rename (Option.map f) p)
@[simp] theorem holds_rename {X Y : Type} (f : X → Y) (eta : Y → ℤ) (p : Presburger X) :
    Holds eta (rename f p) ↔ Holds (eta ∘ f) p := by
  induction p generalizing Y with
  | equal a b => simp [rename, Holds]
  | le a b => simp [rename, Holds]
  | conj p q hp hq => simp [rename, Holds, hp, hq]
  | existsInt p hp =>
    simp only [rename, Holds]
    apply exists_congr
    intro k
    rw [hp]
    have he : (fun o => Option.elim (Option.map f o) k eta) =
        (fun o => Option.elim o k (eta ∘ f)) := by funext o; cases o <;> rfl
    change Holds (fun o => Option.elim (Option.map f o) k eta) p ↔ _
    rw [he]
end Presburger
inductive ConeFormula : Type → Type 1 where
  | equal {X : Type} : Lin X → Lin X → ConeFormula X
  | le {X : Type} : Lin X → Lin X → ConeFormula X
  | cone {X : Type} : Lin X → Lin X → Lin X → ConeFormula X
  | conj {X : Type} : ConeFormula X → ConeFormula X → ConeFormula X
  | existsInt {X : Type} : ConeFormula (Option X) → ConeFormula X
namespace ConeFormula
def Holds {X : Type} (eta : X → ℤ) : ConeFormula X → Prop
  | .equal a b => a.eval eta = b.eval eta
  | .le a b => a.eval eta ≤ b.eval eta
  | .cone a b c => Cone ⟨a.eval eta, b.eval eta, c.eval eta⟩
  | .conj p q => Holds eta p ∧ Holds eta q
  | .existsInt p => ∃ k : ℤ, Holds (Option.elim · k eta) p
def rename {X Y : Type} (f : X → Y) : ConeFormula X → ConeFormula Y
  | .equal a b => .equal (a.rename f) (b.rename f)
  | .le a b => .le (a.rename f) (b.rename f)
  | .cone a b c => .cone (a.rename f) (b.rename f) (c.rename f)
  | .conj p q => .conj (rename f p) (rename f q)
  | .existsInt p => .existsInt (rename (Option.map f) p)
@[simp] theorem holds_rename {X Y : Type} (f : X → Y) (eta : Y → ℤ) (p : ConeFormula X) :
    Holds eta (rename f p) ↔ Holds (eta ∘ f) p := by
  induction p generalizing Y with
  | equal a b => simp [rename, Holds]
  | le a b => simp [rename, Holds]
  | cone a b c => simp [rename, Holds]
  | conj p q hp hq => simp [rename, Holds, hp, hq]
  | existsInt p hp =>
    simp only [rename, Holds]
    apply exists_congr
    intro k
    rw [hp]
    have he : (fun o => Option.elim (Option.map f o) k eta) =
        (fun o => Option.elim o k (eta ∘ f)) := by funext o; cases o <;> rfl
    change Holds (fun o => Option.elim (Option.map f o) k eta) p ↔ _
    rw [he]
end ConeFormula
end LengthUD
end

-- LengthUD.WordAssembly
section
namespace LengthUD
namespace Assembly
def wordVars {V : Type} (ts : List (Token V)) : List V :=
  ts.filterMap (fun | .letter _ => none | .var v => some v)
def renToken {V W : Type} (f : V → W) : Token V → Token W
  | .letter b => .letter b
  | .var v => .var (f v)
def rename {V W : Type} (f : V → W) (ts : List (Token V)) := ts.map (renToken f)
@[simp] theorem wordVars_append {V : Type} (xs ys : List (Token V)) :
    wordVars (xs++ys) = wordVars xs ++ wordVars ys := by simp [wordVars]
@[simp] theorem wordVars_rename {V W : Type} (f : V → W) (ts : List (Token V)) :
    wordVars (rename f ts) = (wordVars ts).map f := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp_all [wordVars, rename, renToken]
@[simp] theorem eval_append {V : Type} (rho : V → Word) (xs ys : List (Token V)) :
    evalWord rho (xs++ys) = evalWord rho xs ++ evalWord rho ys := by
  simp [evalWord]
@[simp] theorem eval_rename {V W : Type} (f : V → W) (rho : W → Word) (ts : List (Token V)) :
    evalWord rho (rename f ts) = evalWord (rho ∘ f) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp_all [rename, renToken, evalWord]
theorem balanced_of_perm {V : Type} {lhs rhs : List (Token V)} (hp : lhs.Perm rhs)
    (rho : V → Word) : (evalWord rho lhs).length = (evalWord rho rhs).length := by
  exact (hp.flatMap (fun _ _ => List.Perm.refl _)).length_eq
theorem sum_nodup {V W : Type} (xs : List V) (ys : List W)
    (hx : xs.Nodup) (hy : ys.Nodup) :
    ((xs.map Sum.inl : List (V ⊕ W)) ++ ys.map Sum.inr).Nodup := by
  rw [List.nodup_append]
  refine ⟨hx.map Sum.inl_injective, hy.map Sum.inr_injective, ?_⟩
  intro a ha b hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
  exact Sum.inl_ne_inr
structure Model (P : Type) where
  V : Type
  decEq : DecidableEq V
  lhs : List (Token V)
  rhs : List (Token V)
  guard : Presburger (P ⊕ V)
  perm : lhs.Perm rhs
  nodup : (wordVars lhs).Nodup
  covers : ∀ v : V, v ∈ wordVars lhs
namespace Model
def valuation {P : Type} (m : Model P) (eta : P → ℤ) (rho : m.V → Word) : P ⊕ m.V → ℤ :=
  Sum.elim eta (fun v => (rho v).length)
def Realizes {P : Type} (m : Model P) (eta : P → ℤ) (rho : m.V → Word) : Prop :=
  evalWord rho m.lhs = evalWord rho m.rhs ∧ m.guard.Holds (m.valuation eta rho)
def Sat {P : Type} (m : Model P) (eta : P → ℤ) : Prop := ∃ rho, m.Realizes eta rho
theorem rhs_nodup {P : Type} (m : Model P) : (wordVars m.rhs).Nodup := by
  exact (m.perm.filterMap _).nodup_iff.mp m.nodup
theorem rhs_covers {P : Type} (m : Model P) (v : m.V) : v ∈ wordVars m.rhs := by
  exact (m.perm.filterMap _).mem_iff.mp (m.covers v)
def join {P : Type} (m n : Model P) : Model P where
  V := m.V ⊕ n.V
  decEq := by letI := m.decEq; letI := n.decEq; infer_instance
  lhs := rename Sum.inl m.lhs ++ rename Sum.inr n.lhs
  rhs := rename Sum.inl m.rhs ++ rename Sum.inr n.rhs
  guard := .conj
    (m.guard.rename (Sum.map id Sum.inl))
    (n.guard.rename (Sum.map id Sum.inr))
  perm := (m.perm.map _).append (n.perm.map _)
  nodup := by simp only [wordVars_append, wordVars_rename]; exact sum_nodup _ _ m.nodup n.nodup
  covers := by
    intro v
    cases v with
    | inl v => simp only [wordVars_append, wordVars_rename, List.mem_append];
                exact Or.inl (List.mem_map.mpr ⟨v,m.covers v,rfl⟩)
    | inr v => simp only [wordVars_append, wordVars_rename, List.mem_append];
                exact Or.inr (List.mem_map.mpr ⟨v,n.covers v,rfl⟩)
theorem join_realizes {P : Type} (m n : Model P) (eta : P → ℤ) (rho : m.V ⊕ n.V → Word) :
    (m.join n).Realizes eta rho ↔
      m.Realizes eta (rho ∘ Sum.inl) ∧ n.Realizes eta (rho ∘ Sum.inr) := by
  simp only [Realizes, join, eval_append, eval_rename, Presburger.Holds,
    Presburger.holds_rename]
  have hm : valuation m eta (rho ∘ Sum.inl) =
      (fun z => (Sum.elim eta (fun v => (rho v).length)) (Sum.map id Sum.inl z)) := by
    funext z; cases z <;> rfl
  have hn : valuation n eta (rho ∘ Sum.inr) =
      (fun z => (Sum.elim eta (fun v => (rho v).length)) (Sum.map id Sum.inr z)) := by
    funext z; cases z <;> rfl
  rw [hm,hn]
  have bal := balanced_of_perm m.perm (rho ∘ Sum.inl)
  constructor
  · rintro ⟨he,hg⟩
    have hh := List.append_inj he bal
    exact ⟨⟨hh.1,hg.1⟩,⟨hh.2,hg.2⟩⟩
  · rintro ⟨⟨he,hg⟩,⟨hf,hh⟩⟩
    exact ⟨by rw [he,hf],hg,hh⟩
@[simp] theorem join_sat {P : Type} (m n : Model P) (eta : P → ℤ) :
    (m.join n).Sat eta ↔ m.Sat eta ∧ n.Sat eta := by
  constructor
  · rintro ⟨rho,hr⟩
    have hh := (join_realizes m n eta rho).mp hr
    exact ⟨⟨rho ∘ Sum.inl,hh.1⟩,⟨rho ∘ Sum.inr,hh.2⟩⟩
  · rintro ⟨⟨rho,hr⟩,⟨sigma,hs⟩⟩
    refine ⟨Sum.elim rho sigma, (join_realizes m n eta _).mpr ?_⟩
    exact ⟨hr,hs⟩
def atom {P : Type} (p : Presburger P) : Model P where
  V := Empty
  decEq := inferInstance
  lhs := []
  rhs := []
  guard := p.rename Sum.inl
  perm := .nil
  nodup := .nil
  covers := by intro v; exact v.elim
@[simp] theorem atom_sat {P : Type} (p : Presburger P) (eta : P → ℤ) :
    (atom p).Sat eta ↔ p.Holds eta := by
  simp only [Sat, Realizes, atom, evalWord, List.flatMap_nil, true_and,
    Presburger.holds_rename]
  constructor
  · rintro ⟨_,h⟩; exact h
  · intro h; exact ⟨Empty.elim,h⟩
def bindMap {P V : Type} : Option P ⊕ V → Option (P ⊕ V)
  | .inl none => none
  | .inl (some p) => some (.inl p)
  | .inr v => some (.inr v)
def bind {P : Type} (m : Model (Option P)) : Model P where
  V := m.V
  decEq := m.decEq
  lhs := m.lhs
  rhs := m.rhs
  guard := .existsInt (m.guard.rename bindMap)
  perm := m.perm
  nodup := m.nodup
  covers := m.covers
@[simp] theorem bind_sat {P : Type} (m : Model (Option P)) (eta : P → ℤ) :
    m.bind.Sat eta ↔ ∃ k : ℤ, m.Sat (Option.elim · k eta) := by
  have hg (rho : m.V → Word) (k : ℤ) :
      (fun z => Option.elim (bindMap z) k (Sum.elim eta (fun v => (rho v).length))) =
      m.valuation (Option.elim · k eta) rho := by
    funext z
    cases z with
    | inl p => cases p <;> rfl
    | inr v => rfl
  simp only [Sat, Realizes, bind, Presburger.Holds, Presburger.holds_rename]
  constructor
  · rintro ⟨rho,he,k,hk⟩
    refine ⟨k,rho,he,?_⟩
    change m.guard.Holds ((fun o => Option.elim o k (Sum.elim eta (fun v => (rho v).length))) ∘ bindMap) at hk
    change m.guard.Holds (m.valuation (Option.elim · k eta) rho)
    simpa only [Function.comp_def, hg] using hk
  · rintro ⟨k,rho,he,hk⟩
    refine ⟨rho,he,k,?_⟩
    change m.guard.Holds ((fun o => Option.elim o k (Sum.elim eta (fun v => (rho v).length))) ∘ bindMap)
    simpa only [Function.comp_def, hg] using hk
end Model
end Assembly
end LengthUD
end

-- LengthUD.WordOrbit
section
namespace LengthUD
namespace WordOrbit
variable {X : Type*} {f : X → X} {p q : X}
def switch [DecidableEq X] (f : X → X) (p q x : X) : X :=
  if x = p then f q else if x = q then f p else f x
def Before (f : X → X) (x target stop : X) : Prop :=
  ∃ n : ℕ, (f^[n]) x = target ∧ ∀ i < n, (f^[i]) x ≠ stop
theorem before_self (_hne : p ≠ q) : Before f p p q :=
  ⟨0, rfl, by omega⟩
theorem not_before_stop (h : p ≠ q) : ¬Before f p q p := by
  rintro ⟨n, hit, avoid⟩
  cases n with
  | zero => exact h hit
  | succ n => exact avoid 0 (by omega) rfl
theorem before_incompatible {x} (h : p ≠ q) :
    Before f x p q → Before f x q p → False := by
  rintro ⟨n, en, an⟩ ⟨m, em, am⟩
  rcases lt_trichotomy n m with hnm | he | hmn
  · exact am n hnm en
  · exact h (en.symm.trans (he ▸ em))
  · exact an m hmn em
theorem before_step {x} (ht : x ≠ q) (hs : x ≠ p) :
    Before f x q p ↔ Before f (f x) q p := by
  constructor
  · rintro ⟨n, hn, ha⟩
    cases n with
    | zero => exact False.elim (ht hn)
    | succ k =>
      refine ⟨k, hn, ?_⟩
      intro i hi
      exact ha (i+1) (by omega)
  · rintro ⟨n, hn, ha⟩
    refine ⟨n+1, hn, ?_⟩
    intro i hi
    cases i with
    | zero => exact hs
    | succ i => exact ha i (by omega)
theorem before_after_departure (hne : p ≠ q) (h : Reach f p q) :
    Before f (f p) q p := by
  classical
  let n := Nat.find h
  have hit : (f^[n]) p = q := Nat.find_spec h
  have minimal : ∀ j, (f^[j]) p = q → n ≤ j := fun _ e => Nat.find_min' h e
  have hn : 0 < n := by
    by_contra! hz
    have e : n=0 := by omega
    rw [e] at hit
    exact hne hit
  refine ⟨n-1, ?_, ?_⟩
  · have e : n-1+1 = n := by omega
    change (f^[n-1+1]) p = q
    rw [e]; exact hit
  · intro i hi hp
    have hp' : (f^[i+1]) p = p := hp
    have le : i+1 ≤ n := by omega
    have tail : (f^[n-(i+1)]) p = q := calc
      _ = (f^[n-(i+1)]) ((f^[i+1]) p) := by rw [hp']
      _ = (f^[n-(i+1)+(i+1)]) p := (Function.iterate_add_apply ..).symm
      _ = q := by rw [Nat.sub_add_cancel le]; exact hit
    have := minimal _ tail
    omega
theorem reverse_on_period (h : Reach f p q) (period : ∃ k : ℕ, 0<k ∧ (f^[k]) p=p) :
    Reach f q p := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k,hk,loop⟩ := period
  have many (j : ℕ) : (f^[j*k]) p=p := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul, Function.iterate_add_apply, loop, ih]
  have bound : n ≤ (n+1)*k := by nlinarith
  refine ⟨(n+1)*k-n, ?_⟩
  rw [← hn, ← Function.iterate_add_apply, Nat.sub_add_cancel bound, many]
theorem switched_coloring [DecidableEq X] (D : X → Prop)
    (stable : ∀ x, D x → D (f x)) (dp : D p) (dq : D q) (hne : p ≠ q)
    (period : ∃ k : ℕ, 0<k ∧ (f^[k]) p=p) :
    (∃ c : X → Bool, c p=true ∧ c q=false ∧
      ∀ x, D x → c x = c (switch f p q x)) ↔ Reach f p q := by
  classical
  constructor
  · rintro ⟨c, cp, cq, inv⟩
    by_contra nohit
    obtain ⟨k,hk,loop⟩ := period
    have ret : ∃ n : ℕ, (f^[n]) (f p)=p := by
      cases k with
      | zero => omega
      | succ k => exact ⟨k,loop⟩
    let n := Nat.find ret
    have hit : (f^[n]) (f p) = p := Nat.find_spec ret
    have pathD (j : ℕ) : D ((f^[j]) (f p)) := by
      induction j with
      | zero => exact stable p dp
      | succ j ih => rw [Function.iterate_succ_apply']; exact stable _ ih
    have prop (j : ℕ) (hj : j ≤ n) : c ((f^[j]) (f p)) = c (f p) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have np : (f^[j]) (f p) ≠ p := fun e => by
          have := Nat.find_min' ret e
          change n ≤ j at this
          omega
        have nq : (f^[j]) (f p) ≠ q := fun e => nohit ⟨j+1,e⟩
        have step := inv _ (pathD j)
        simp [switch, np, nq] at step
        rw [Function.iterate_succ_apply', ← step]
        exact ih (by omega)
    have eqc := prop n (le_refl n)
    rw [hit] at eqc
    have eqp := inv q dq
    simp [switch, Ne.symm hne] at eqp
    simp_all
  · intro pq
    have qp := reverse_on_period pq period
    let c (x : X) : Bool := if Before f x q p then false else true
    have start := not_before_stop (f:=f) hne
    have finish := before_self (f:=f) (Ne.symm hne)
    refine ⟨c, by simp [c,start], by simp [c,finish], ?_⟩
    intro x _
    by_cases xp : x=p
    · subst x
      have n : ¬ Before f (f q) q p :=
        fun h => before_incompatible hne (before_after_departure (Ne.symm hne) qp) h
      simp [c,switch,start,n]
    by_cases xq : x=q
    · subst x
      have y := before_after_departure hne pq
      simp [c,switch,Ne.symm hne,finish,y]
    · simp [switch,xp,xq,c,before_step xq xp]
end WordOrbit
end LengthUD
end

-- LengthUD.WordTemplate
section
namespace LengthUD
inductive SevenBand where
  | al | x0 | x1 | x2 | be | x3 | x4 | x5 | x6
  deriving DecidableEq
namespace SevenBand
def token : SevenBand → Token (Fin 7)
  | .al => .letter true
  | .x0 => .var 0
  | .x1 => .var 1
  | .x2 => .var 2
  | .be => .letter false
  | .x3 => .var 3
  | .x4 => .var 4
  | .x5 => .var 5
  | .x6 => .var 6
def fromVar : Fin 7 → SevenBand := ![.x0,.x1,.x2,.x3,.x4,.x5,.x6]
def width (v : Vec) : SevenBand → ℤ
  | .al => 1
  | .x0 => v.b+v.c-1
  | .x1 => v.a
  | .x2 => size v
  | .be => 1
  | .x3 => v.b-1
  | .x4 => v.b
  | .x5 => v.c
  | .x6 => v.c
def leftOffset (v : Vec) : SevenBand → ℤ
  | .al => 0
  | .x0 => 1
  | .x1 => v.b+v.c
  | .x2 => size v
  | .be => 2*size v
  | .x3 => 2*size v+1
  | .x4 => 2*size v+v.b
  | .x5 => 2*size v+2*v.b
  | .x6 => 2*size v+2*v.b+v.c
def rightOffset (v : Vec) : SevenBand → ℤ
  | .al => v.a+v.b
  | .x0 => 2*size v+v.b+v.c+1
  | .x1 => 0
  | .x2 => size v+v.b+v.c
  | .be => 2*size v+v.b+v.c
  | .x3 => v.a+v.b+1
  | .x4 => v.a
  | .x5 => v.a+2*v.b+v.c
  | .x6 => v.a+2*v.b
def order (left : Bool) : List SevenBand :=
  if left then [.al, .x0, .x1, .x2, .be, .x3, .x4, .x5, .x6] else [.x1, .x4, .al, .x3, .x6, .x5, .x2, .be, .x0]
def offset (left : Bool) := if left then leftOffset else rightOffset
def leftIndex : SevenBand → ℕ
  | .al => 0
  | .x0 => 1
  | .x1 => 2
  | .x2 => 3
  | .be => 4
  | .x3 => 5
  | .x4 => 6
  | .x5 => 7
  | .x6 => 8
def rightIndex : SevenBand → ℕ
  | .al => 2
  | .x0 => 8
  | .x1 => 0
  | .x2 => 6
  | .be => 7
  | .x3 => 3
  | .x4 => 1
  | .x5 => 5
  | .x6 => 4
def index (left : Bool) := if left then leftIndex else rightIndex
def pre (left : Bool) (s : SevenBand) := (order left).take (index left s)
def post (left : Bool) (s : SevenBand) := (order left).drop (index left s + 1)
theorem parts (left : Bool) (s : SevenBand) :
    order left = pre left s ++ s :: post left s := by cases left <;> cases s <;> rfl
theorem nonneg (v : Vec) (hv : Pos v) (s : SevenBand) : 0  ≤  width v s := by
  rcases hv with ⟨ha,hb,hc⟩
  cases s <;> dsimp [width, size] <;> omega
def piece (rho : Fin 7 → Word) (s : SevenBand) : Word :=
  match s.token with
  | .letter b => [b]
  | .var i => rho i
def row (rho : Fin 7 → Word) (ss : List SevenBand) : Word := ss.flatMap (piece rho)
theorem eval_row (rho : Fin 7 → Word) (ss : List SevenBand) :
    evalWord rho (ss.map token) = row rho ss := by
  induction ss with
  | nil => rfl
  | cons h t ih =>
    simp only [List.map_cons,evalWord,row,List.flatMap_cons] at ih ⊢
    rw [ih]
    cases h <;> rfl
end SevenBand
open SevenBand
def sevenLeft := (order true).map token
def sevenRight := (order false).map token
def sevenLength (v : Vec) (i : Fin 7) := (width v (fromVar i)).toNat
def sevenFixed (v : Vec) := FixedSat (sevenLength v) sevenLeft sevenRight
def sevenTotal (v : Vec) := 2*(size v + v.b+v.c)
namespace SevenBand
theorem piece_width {v : Vec} (hv : Pos v) {rho : Fin 7 → Word}
    (h : ∀ i, (rho i).length = sevenLength v i) (s : SevenBand) :
    ((piece rho s).length : ℤ) = width v s := by
  rcases hv with ⟨ha,hb,hc⟩
  cases s <;> simp [piece, token, h, sevenLength, fromVar, width, size] <;> omega
theorem offset_length {v : Vec} (hv : Pos v) {rho : Fin 7 → Word}
    (h : ∀ i, (rho i).length = sevenLength v i) (left : Bool) (s : SevenBand) :
    ((row rho (pre left s)).length : ℤ) = offset left v s := by
  have W := piece_width hv h
  cases left <;> cases s <;>
    simp [pre,index,leftIndex,rightIndex,order,row,offset,leftOffset,rightOffset,List.take,
      W,width,size] <;> omega
theorem row_length {v : Vec} (hv : Pos v) {rho : Fin 7 → Word}
    (h : ∀ i, (rho i).length = sevenLength v i) (left : Bool) :
    ((row rho (order left)).length : ℤ) = sevenTotal v := by
  have W := piece_width hv h
  cases left <;> simp [order,row,W,width,sevenTotal,size] <;> omega
def readAt (w : Word) (x : ℤ) : Bool := (w[x.toNat]?).getD false
private theorem read_parts (l z r : Word) (i : ℤ) (hi : 0 ≤ i ∧ i<z.length) :
    readAt (l++(z++r)) (l.length+i) = readAt z i := by
  have E : (↑l.length+i : ℤ).toNat = l.length+i.toNat := by omega
  have B : i.toNat < z.length := by omega
  simp only [readAt, E]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left B]
theorem row_read {v : Vec} (hv : Pos v) {rho : Fin 7 → Word}
    (h : ∀ i, (rho i).length=sevenLength v i) (left : Bool) (s : SevenBand) (i : ℤ)
    (hi : 0 ≤ i ∧ i<width v s) :
    readAt (row rho (order left)) (offset left v s+i) = readAt (piece rho s) i := by
  rw [← offset_length hv h left s, parts left s]
  simp only [row,List.flatMap_append,List.flatMap_cons]
  apply read_parts
  have := piece_width hv h s
  omega
theorem covers {v : Vec} (hv : Pos v) (left : Bool) (x : ℤ)
    (hx : 0 ≤ x ∧ x<sevenTotal v) :
    ∃ s i, (0 ≤ i ∧ i<width v s) ∧ x=offset left v s+i := by
  rcases hv with ⟨ha,hb,hc⟩
  unfold sevenTotal at hx
  cases left
  ·
    by_cases h0 : x < v.a
    · exact ⟨.x1, x-(0), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h1 : x < v.a+v.b
    · exact ⟨.x4, x-(v.a), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h2 : x < v.a+v.b+1
    · exact ⟨.al, x-(v.a+v.b), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h3 : x < v.a+2*v.b
    · exact ⟨.x3, x-(v.a+v.b+1), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h4 : x < v.a+2*v.b+v.c
    · exact ⟨.x6, x-(v.a+2*v.b), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h5 : x < size v+v.b+v.c
    · exact ⟨.x5, x-(v.a+2*v.b+v.c), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h6 : x < 2*size v+v.b+v.c
    · exact ⟨.x2, x-(size v+v.b+v.c), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h7 : x < 2*size v+v.b+v.c+1
    · exact ⟨.be, x-(2*size v+v.b+v.c), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    exact ⟨.x0, x-(2*size v+v.b+v.c+1), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
  ·
    by_cases h0 : x < 1
    · exact ⟨.al, x-(0), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h1 : x < v.b+v.c
    · exact ⟨.x0, x-(1), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h2 : x < size v
    · exact ⟨.x1, x-(v.b+v.c), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h3 : x < 2*size v
    · exact ⟨.x2, x-(size v), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h4 : x < 2*size v+1
    · exact ⟨.be, x-(2*size v), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h5 : x < 2*size v+v.b
    · exact ⟨.x3, x-(2*size v+1), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h6 : x < 2*size v+2*v.b
    · exact ⟨.x4, x-(2*size v+v.b), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    by_cases h7 : x < 2*size v+2*v.b+v.c
    · exact ⟨.x5, x-(2*size v+2*v.b), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
    exact ⟨.x6, x-(2*size v+2*v.b+v.c), by dsimp [offset, leftOffset, rightOffset, width, size] at *; omega⟩
def paint (c : ℤ → Bool) (o : ℤ) (n : ℕ) : Word :=
  List.ofFn fun i : Fin n => c (o+i.val)
theorem paint_read (c : ℤ → Bool) (o : ℤ) (n : ℕ) (i : ℤ) (hi : 0 ≤ i ∧ i<n) :
    readAt (paint c o n) i = c (o+i) := by
  have h : i.toNat < (paint c o n).length := by simp [paint]; omega
  have hn : i.toNat < n := by omega
  simp [readAt,paint,hn,Int.toNat_of_nonneg hi.1]
def colorSpec (v : Vec) (c : ℤ → Bool) : Prop :=
  c 0=true ∧ c (2*size v)=false ∧ ∀ s i, (0 ≤ i ∧ i<width v s) →
    c (leftOffset v s+i)=c (rightOffset v s+i)
theorem literal_color (v : Vec) (hv : Pos v) :
    sevenFixed v ↔ ∃ c, colorSpec v c := by
  constructor
  · rintro ⟨rho, len, e⟩
    have eqrow : row rho (order true)=row rho (order false) := by
      simpa [sevenLeft,sevenRight,eval_row] using e
    let c := readAt (row rho (order true))
    have readL := row_read hv len true
    have readR := row_read hv len false
    refine ⟨c, ?_, ?_, ?_⟩
    · simpa [c,offset,leftOffset,piece,token,readAt] using (readL .al 0 (by norm_num [width]))
    · simpa [c,offset,leftOffset,piece,token,readAt] using (readL .be 0 (by norm_num [width]))
    · intro s i hi
      change readAt _ _ = readAt _ _
      rw [show readAt (row rho (order true)) (leftOffset v s+i)=_ from readL s i hi]
      rw [eqrow, ← readR s i hi]
      rfl
  · rintro ⟨c,cp,cq,align⟩
    let rho (i : Fin 7) := paint c (leftOffset v (fromVar i)) (sevenLength v i)
    have len (i) : (rho i).length=sevenLength v i := by simp [rho,paint]
    have atL (s : SevenBand) (i : ℤ) (hi : 0 ≤ i ∧ i<width v s) :
        readAt (piece rho s) i=c (leftOffset v s+i) := by
      cases s <;> simp only [width] at hi
      case al =>
        have e : i=0 := by omega
        subst i
        change true = c (0+0)
        simpa using cp.symm
      case be =>
        have e : i=0 := by omega
        subst i
        change false = c (2*size v+0)
        simpa using cq.symm
      all_goals apply paint_read; dsimp [rho,sevenLength,fromVar,width] at *; omega
    refine ⟨rho,len,?_⟩
    change evalWord rho ((order true).map token) = evalWord rho ((order false).map token)
    rw [eval_row,eval_row]
    have lengthL := row_length hv len true
    have lengthR := row_length hv len false
    apply List.ext_getElem (by omega)
    intro j hjl hjr
    have dom : 0 ≤ (j:ℤ) ∧ (j:ℤ)<sevenTotal v := by omega
    obtain ⟨s,i,hi,el⟩ := covers hv true j dom
    obtain ⟨t,k,hk,er⟩ := covers hv false j dom
    have l := row_read hv len true s i hi
    have r := row_read hv len false t k hk
    rw [← el, atL s i hi] at l
    rw [← er, atL t k hk, align t k hk] at r
    have sl : (j:ℤ) = leftOffset v s+i := el
    have sr : (j:ℤ) = rightOffset v t+k := er
    rw [← sl] at l
    rw [← sr] at r
    simpa [readAt,List.getElem?_eq_getElem hjl,List.getElem?_eq_getElem hjr] using l.trans r.symm
end SevenBand
end LengthUD
namespace LengthUD
open SevenBand WordOrbit
private theorem seven_jump (v : Vec) (hv : Pos v) (s : SevenBand) (i : ℤ)
    (hi : 0  ≤  i ∧ i < width v s) :
    switch (ar (size v) v.b v.c) 0 (2*size v) (leftOffset v s+i) = rightOffset v s+i := by
  rcases hv with ⟨ha,hb,hc⟩
  cases s <;> simp only [width,size] at hi <;>
    simp only [switch,ar,localSwap,wrap,leftOffset,rightOffset,size] <;> split_ifs <;> omega
private theorem slotIn (v : Vec) (hv : Pos v) (s : SevenBand) (i : ℤ)
    (hi : 0 ≤ i ∧ i<width v s) : domain (size v) v.b v.c (leftOffset v s+i) := by
  rcases hv with ⟨ha,hb,hc⟩
  cases s <;> dsimp [width,domain,leftOffset,size] at * <;> omega
private theorem arStableWord (u b c : ℤ) (hu : 0<u) (hb : 0<b) (hc : 0<c) (x : ℤ) :
    domain u b c x → domain u b c (ar u b c x) := by
  intro h
  unfold domain ar wrap localSwap at *
  split_ifs <;> omega
theorem seven_fixed_large (v : Vec) (hv : Pos v)
    (period : ∃ k : ℕ, 0<k ∧ ((ar (size v) v.b v.c)^[k]) 0=0) :
    sevenFixed v ↔ Reach (ar (size v) v.b v.c) 0 (2*size v) := by
  rw [SevenBand.literal_color v hv]
  have ⟨ha,hb,hc⟩ := hv
  have hu : 0 < size v := by dsimp [size]; omega
  rw [← switched_coloring (domain (size v) v.b v.c) (arStableWord _ _ _ hu hb hc)
    (p:=0) (q:=2*size v) (by unfold domain; omega) (by unfold domain; omega) (by omega) period]
  constructor
  · rintro ⟨c,cp,cq,align⟩
    refine ⟨c,cp,cq,?_⟩
    intro x hx
    obtain ⟨s,i,hi,hx'⟩ := covers hv true x hx
    change x=leftOffset v s+i at hx'
    rw [hx',seven_jump v hv s i hi]
    exact align s i hi
  · rintro ⟨c,cp,cq,inv⟩
    refine ⟨c,cp,cq,?_⟩
    intro s i hi
    rw [← seven_jump v hv s i hi]
    exact inv _ (slotIn v hv s i hi)
end LengthUD
end

-- LengthUD.Geometry
section
namespace LengthUD
namespace ArGeometry
open Function
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem rr {X : Type*} (f : X → X) (x : X) : Reach f x x := ⟨0,rfl⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem rt {X : Type*} {f : X → X} {x y z : X}
    (u : Reach f x y) (v : Reach f y z) : Reach f x z := by
  obtain ⟨i,hi⟩ := u
  obtain ⟨j,hj⟩ := v
  exact ⟨j+i, by rw [iterate_add_apply,hi,hj]⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem iter_closed {X : Type*} {D : X → Prop} {f : X → X}
    (hf : ∀ x, D x → D (f x)) {x : X} (hx : D x) (n : ℕ) : D (f^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply']; exact hf _ ih
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem iter_inj_on {X : Type*} {D : X → Prop} {f : X → X}
    (hf : ∀ x, D x → D (f x))
    (inj : ∀ x y, D x → D y → f x = f y → x = y)
    {x y : X} (hx : D x) (hy : D y) (n : ℕ) (e : f^[n] x = f^[n] y) : x=y := by
  induction n with
  | zero => exact e
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply'] at e
    exact ih (inj _ _ (iter_closed hf hx _) (iter_closed hf hy _) e)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem period_interval (N : ℤ) (f : ℤ → ℤ)
    (hf : ∀ x, 0 ≤ x ∧ x < N → 0 ≤ f x ∧ f x < N)
    (inj : ∀ x y, (0 ≤ x ∧ x < N) → (0 ≤ y ∧ y < N) → f x = f y → x=y)
    (x : ℤ) (hx : 0 ≤ x ∧ x < N) : ∃ n : ℕ, 0 < n ∧ (f^[n]) x = x := by
  let g (i : ℕ) : Fin N.toNat :=
    ⟨(f^[i] x).toNat, by have h := iter_closed hf hx i; omega⟩
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite g
  have e : f^[i] x = f^[j] x := by
    have h := congrArg Fin.val he
    change (f^[i] x).toNat = (f^[j] x).toNat at h
    have hi := iter_closed hf hx i
    have hj := iter_closed hf hx j
    omega
  have cut (a b : ℕ) (order : a < b) (eqv : f^[a] x = f^[b] x) :
      ∃ n : ℕ, 0 < n ∧ (f^[n]) x = x := by
    refine ⟨b-a,by omega,?_⟩
    apply iter_inj_on hf inj (iter_closed hf hx (b-a)) hx a
    rw [← iterate_add_apply, show a+(b-a)=b by omega]
    exact eqv.symm
  rcases lt_or_gt_of_ne hne with h|h
  · exact cut i j h e
  · exact cut j i h e.symm
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem rev_of_period {X : Type*} {f : X → X} {D : X → Prop}
    (hf : ∀ x, D x → D (f x))
    (per : ∀ x, D x → ∃ n : ℕ, 0 < n ∧ (f^[n]) x=x)
    {x y : X} (hx : D x) (hy : Reach f x y) : Reach f y x := by
  obtain ⟨i,rfl⟩ := hy
  induction i with
  | zero => exact rr f x
  | succ i ih =>
    rw [iterate_succ_apply']
    obtain ⟨k,hk,eh⟩ := per _ (iter_closed hf hx i)
    cases k with
    | zero => omega
    | succ k => exact rt (show Reach f (f (f^[i] x)) (f^[i] x) from ⟨k,eh⟩) ih
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem reach_shift {X : Type*} {D : X → Prop} {f : X → X}
    (hf : ∀ x, D x → D (f x)) (inj : ∀ x y, D x → D y → f x=f y → x=y)
    {x y : X} (hx : D x) (hy : D y) : Reach f (f x) (f y) ↔ Reach f x y := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,inj _ _ (iter_closed hf hx n) hy ?_⟩
    rw [← iterate_succ_apply' f n x,iterate_succ_apply]; exact hn
  · rintro ⟨n,rfl⟩
    exact ⟨n, by rw [← iterate_succ_apply f n x,iterate_succ_apply']⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem conjugate_reach {X Y : Type*} {D : X → Prop}
    (g : X → X) (r : Y → Y) (h : X → Y)
    (closed : ∀ x,D x → D (g x)) (conj : ∀ x,D x → r (h x)=h (g x))
    (inj : ∀ x y,D x → D y → h x=h y → x=y)
    {x y : X} (hx : D x) (hy : D y) : Reach r (h x) (h y) ↔ Reach g x y := by
  have step (n : ℕ) : r^[n] (h x)=h (g^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply',conj _ (iter_closed closed hx _)]
  constructor
  · rintro ⟨n,e⟩; rw [step] at e; exact ⟨n,inj _ _ (iter_closed closed hx n) hy e⟩
  · rintro ⟨n,e⟩; exact ⟨n,by rw [step,e]⟩
private def induced {X : Type*} (f : X → X) (S : X → Prop) [DecidablePred S] (x : X) : X :=
  if S (f x) then f x else f (f x)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem induced_equiv {X : Type*} (f : X → X) (S : X → Prop) [DecidablePred S]
    (closed : ∀ x,S x → S (induced f S x)) {x y : X} (hx : S x) (hy : S y) :
    Reach (induced f S) x y ↔ Reach f x y := by
  constructor
  · rintro ⟨n,rfl⟩
    clear hy
    induction n with
    | zero => exact rr f x
    | succ n ih =>
      rw [iterate_succ_apply']
      apply rt ih
      unfold induced
      split
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  · rintro ⟨n,e⟩
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      cases n with
      | zero => exact e ▸ rr (induced f S) x
      | succ n =>
        rw [iterate_succ_apply] at e
        by_cases test : S (f x)
        · have first : induced f S x=f x := if_pos test
          exact rt (show Reach (induced f S) x (f x) from ⟨1,first⟩)
            (ih n (by omega) test e)
        · have first : induced f S x=f (f x) := if_neg test
          cases n with
          | zero => exact False.elim (test (by rw [← e] at hy; exact hy))
          | succ m =>
            rw [iterate_succ_apply] at e
            have hff := closed x hx
            rw [first] at hff
            exact rt (show Reach (induced f S) x (f (f x)) from ⟨1,first⟩)
              (ih m (by omega) hff e)
private def embed (a b c y : ℤ) := wrap (2*a) (b+c+y)
private def ret (a b c x : ℤ) :=
  if ar a b c x < 2*a then ar a b c x else ar a b c (ar a b c x)
private def shift (a b c x : ℤ) := wrap (2*(a+b+c)) (x+2*a)
private def half (s x : ℤ) := wrap (2*s) (x+s)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem ar_range (a b c x : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a+b+c)
    (hx : domain a b c x) : domain a b c (ar a b c x) := by
  unfold domain at *; unfold ar localSwap wrap; constructor <;> omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem external_enters {a b c x : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a)
    (hx : 2*a ≤ x ∧ x < 2*(a+b+c)) : 0 ≤ ar a b c x ∧ ar a b c x < 2*a := by
  unfold ar localSwap wrap; constructor <;> omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem embed_range {a b c y : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a)
    (hy : 0 ≤ y ∧ y < 2*a) : 0 ≤ embed a b c y ∧ embed a b c y < 2*a := by
  unfold embed wrap; constructor <;> omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem embed_inj {a b c x y : ℤ} (_hb : 0 < b) (_hc : 0 < c) (_ha : b+c ≤ a)
    (hx : 0 ≤ x ∧ x < 2*a) (hy : 0 ≤ y ∧ y < 2*a) (e : embed a b c x=embed a b c y) : x=y := by
  unfold embed wrap at e; split_ifs at e <;> omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem shift_inj {a b c x y : ℤ} (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c)
    (hx : domain b c a x) (hy : domain b c a y) (e : shift a b c x=shift a b c y) : x=y := by
  unfold domain at hx hy; unfold shift wrap at e; split_ifs at e <;> omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem dominant_return {a b c y : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a)
    (hy : 0 ≤ y ∧ y < 2*a) : ret a b c (embed a b c y) = embed a b c (ar (a-b-c) b c y) := by
  unfold ret ar embed localSwap wrap; omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem cyclic_conjugacy {a b c x : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : domain b c a x) : ar a b c (shift a b c x) = shift a b c (ar b c a x) := by
  unfold domain at hx; unfold ar shift localSwap wrap; omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem head0 {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c < a) :
    ar a b c (embed a b c 0)=0 := by unfold ar embed localSwap wrap; omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem head1 {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a) :
    ar a b c (embed a b c (2*(a-b-c)))=2*a := by unfold ar embed localSwap wrap; omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem head2 {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a) :
    ar a b c (embed a b c (2*(a-c)))=2*(a+b) := by unfold ar embed localSwap wrap; omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem swap_inv {a b c x : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a+b+c)
    (hx : domain a b c x) : localSwap a b c (localSwap a b c x)=x := by
  unfold domain at hx; unfold localSwap; omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem swap_range {a b c x : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (_hs : 0 < a+b+c)
    (hx : domain a b c x) : domain a b c (localSwap a b c x) := by
  unfold domain at *;unfold localSwap; constructor <;> omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem half_inv {s x : ℤ} (hs : 0 < s) (hx : 0 ≤ x ∧ x < 2*s) : half s (half s x)=x := by
  unfold half wrap; omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem ar_injective {a b c x y : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a+b+c)
    (hx : domain a b c x) (hy : domain a b c y) (e : ar a b c x=ar a b c y) : x=y := by
  have H (z : ℤ) : ar a b c z=half (a+b+c) (localSwap a b c z) := by
    unfold ar half; congr 1; ring
  rw [H,H] at e
  have e' := congrArg (half (a+b+c)) e
  rw [half_inv hs (swap_range ha hb hc hs hx),half_inv hs (swap_range ha hb hc hs hy)] at e'
  have e'' := congrArg (localSwap a b c) e'
  rwa [swap_inv ha hb hc hs hx,swap_inv ha hb hc hs hy] at e''
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem period {a b c x : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a+b+c)
    (hx : domain a b c x) : ∃ n : ℕ, 0 < n ∧ (ar a b c)^[n] x=x := by
  exact period_interval _ _ (fun z=>ar_range a b c z ha hb hc hs)
    (fun _ _=>ar_injective ha hb hc hs) x hx
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem symmetric {a b c x y : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : domain a b c x) (R : Reach (ar a b c) x y) : Reach (ar a b c) y x := by
  exact rev_of_period (fun z=>ar_range a b c z (by omega) (by omega) (by omega) (by omega))
    (fun _ h=>period (by omega) (by omega) (by omega) (by omega) h) hx R
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem ret_section {a b c x : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a)
    (hx : 0 ≤ x ∧ x < 2*a) : 0 ≤ ret a b c x ∧ ret a b c x < 2*a := by
  have hx' : domain a b c x := by unfold domain; omega
  have h := ar_range a b c x (by omega) (by omega) (by omega) (by omega) hx'
  unfold domain at h
  unfold ret
  split
  · omega
  · apply external_enters hb hc ha; omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem section_equiv {a b c x y : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a)
    (hx : 0 ≤ x ∧ x < 2*a) (hy : 0 ≤ y ∧ y < 2*a) :
    Reach (ar a b c) (embed a b c x) (embed a b c y) ↔ Reach (ar (a-b-c) b c) x y := by
  let S (z : ℤ) := 0 ≤ z ∧ z < 2*a
  have agree (z : ℤ) (hz : S z) : induced (ar a b c) S z = ret a b c z := by
    have hz' : domain a b c z := by change 0 ≤ z ∧ z < 2*a at hz; unfold domain; omega
    have d := ar_range a b c z (by omega) (by omega) (by omega) (by omega) hz'
    unfold domain at d
    simp [induced,S,ret,d.1]
  have cl (z : ℤ) (hz : S z) : S (induced (ar a b c) S z) := by
    rw [agree z hz]; exact ret_section hb hc ha hz
  have E := induced_equiv (ar a b c) S cl (embed_range hb hc ha hx) (embed_range hb hc ha hy)
  rw [← E]
  apply conjugate_reach (D:=S) (ar (a-b-c) b c) (induced (ar a b c) S) (embed a b c)
  · intro z hz
    have hd : domain (a-b-c) b c z := by change 0 ≤ z ∧ z < 2*a at hz;unfold domain;omega
    have out := ar_range (a-b-c) b c z (by omega) (by omega) (by omega) (by omega) hd
    change 0 ≤ _ ∧ _ < 2*a;unfold domain at out;omega
  · intro z hz
    rw [agree _ (embed_range hb hc ha hz)]
    exact dominant_return hb hc ha hz
  · intro z w dz dw h
    exact embed_inj hb hc ha dz dw h
  · exact hx
  · exact hy
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem marked_equiv {a b c x y : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c ≤ a)
    (hx : 0 ≤ x ∧ x < 2*a) (hy : 0 ≤ y ∧ y < 2*a) :
    Reach (ar a b c) (ar a b c (embed a b c x)) (ar a b c (embed a b c y)) ↔
    Reach (ar (a-b-c) b c) x y := by
  have ex := embed_range hb hc ha hx
  have ey := embed_range hb hc ha hy
  have Dx : domain a b c (embed a b c x) := by unfold domain;omega
  have Dy : domain a b c (embed a b c y) := by unfold domain;omega
  exact (reach_shift (fun z=>ar_range a b c z (by omega) (by omega) (by omega) (by omega))
    (fun _ _=>ar_injective (by omega) (by omega) (by omega) (by omega)) Dx Dy).trans
    (section_equiv hb hc ha hx hy)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem subtract_first {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c < a) :
    Reach (ar a b c) 0 (2*a) ↔ Reach (ar (a-b-c) b c) 0 (2*(a-b-c)) := by
  have R := marked_equiv (a:=a) (x:=0) (y:=2*(a-b-c)) hb hc (by omega) (by omega) (by omega)
  rwa [head0 hb hc ha,head1 hb hc (by omega)] at R
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem heads_subtract {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : b+c < a) :
    Heads ⟨a,b,c⟩ ↔ Heads ⟨a-b-c,b,c⟩ := by
  have R := marked_equiv (a:=a) (x:=0) (y:=2*(a-c)) hb hc (by omega) (by omega) (by omega)
  rw [head0 hb hc ha,head2 hb hc (by omega)] at R
  have e : 2*(a-b-c+b)=2*(a-c) := by ring
  change (_ ∧ _) ↔ _ ∧ _
  simpa only [Heads, e] using and_congr (subtract_first hb hc ha) R
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem cycle_equiv {a b c x y : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : domain b c a x) (hy : domain b c a y) :
    Reach (ar a b c) (shift a b c x) (shift a b c y) ↔ Reach (ar b c a) x y := by
  exact conjugate_reach (ar b c a) (ar a b c) (shift a b c)
    (fun z=>ar_range b c a z (by omega) (by omega) (by omega) (by omega))
    (fun _ h=>cyclic_conjugacy ha hb hc h)
    (fun _ _ u v e=>shift_inj ha hb hc u v e) hx hy
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem shift_heads {a b c : ℤ} (_ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    shift a b c 0=2*a ∧ shift a b c (2*b)=2*(a+b) ∧ shift a b c (2*(b+c))=0 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold shift wrap <;> omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem heads_rotate {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Heads ⟨a,b,c⟩ ↔ Heads ⟨b,c,a⟩ := by
  obtain ⟨e0,e1,e2⟩ := shift_heads ha hb hc
  have R1 := cycle_equiv (x:=0) (y:=2*b) ha hb hc (by unfold domain; omega) (by unfold domain; omega)
  have R2 := cycle_equiv (x:=0) (y:=2*(b+c)) ha hb hc (by unfold domain;omega) (by unfold domain;omega)
  rw [e0,e1] at R1;rw [e0,e2] at R2
  constructor
  · rintro ⟨h1,h2⟩
    have back := symmetric ha hb hc (x:=0) (by unfold domain;omega) h1
    exact ⟨R1.mp (rt back h2),R2.mp back⟩
  · rintro ⟨h1,h2⟩
    have back := R2.mpr h2
    have h := symmetric ha hb hc (x:=2*a) (by unfold domain;omega) back
    exact ⟨h,rt h (R1.mpr h1)⟩
private def termCut (a b x : ℤ) : Prop :=
  (b ≤ x ∧ x < a+b) ∨ (2*a ≤ x ∧ x < 2*a+b) ∨ (3*a+b ≤ x ∧ x < 4*a)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem saturated_invariant {a b c x : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : a=b+c)
    (hx : domain a b c x) : termCut a b (ar a b c x) ↔ termCut a b x := by
  unfold domain at hx
  unfold termCut ar localSwap wrap
  omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem saturated_no {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) (ha : a=b+c) :
    ¬Heads ⟨a,b,c⟩ := by
  rintro ⟨⟨n,hn⟩,_⟩
  have start : domain a b c 0 := by unfold domain;omega
  have cl := fun z=>ar_range a b c z (by omega) (by omega) (by omega) (by omega)
  have avoid (j : ℕ) : ¬termCut a b ((ar a b c)^[j] 0) := by
    induction j with
    | zero => change ¬termCut a b 0;unfold termCut;omega
    | succ j ih =>
      rw [iterate_succ_apply']
      exact fun bad => ih ((saturated_invariant hb hc ha (iter_closed cl start j)).mp bad)
  have hn' : (ar a b c)^[n] 0=2*a := hn
  have B := avoid n
  rw [hn'] at B;unfold termCut at B;omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem tri_cycle {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ba : b ≤ a) (ca : c ≤ a) (ab : a < b+c) :
    ar a b c (2*a)=a-c ∧ ar a b c (a-c)=3*a+b ∧ ar a b c (3*a+b)=2*a := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold ar localSwap wrap <;> omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem triangle_equal {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ba : b ≤ a) (ca : c ≤ a) (ab : a < b+c) (h : Heads ⟨a,b,c⟩) : a=b ∧ b=c := by
  obtain ⟨p,q,r⟩ := tri_cycle ha hb hc ba ca ab
  let U (x : ℤ) := x=2*a ∨ x=a-c ∨ x=3*a+b
  have inv (x : ℤ) (hx : U x) : U (ar a b c x) := by
    rcases hx with e|e|e <;> subst x <;> simp [U,p,q,r]
  have back := symmetric ha hb hc (x:=0) (by unfold domain;omega) h.1
  obtain ⟨n,en⟩ := back
  have base : U 0 := en ▸ iter_closed inv (show U (2*a) from Or.inl rfl) n
  obtain ⟨m,em⟩ := h.2
  have stop : U (2*(a+b)) := em ▸ iter_closed inv base m
  unfold U at base stop;omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem heads_diag {g : ℤ} (hg : 0 < g) : Heads (diag g) := by
  obtain ⟨s0,s1,s2⟩ := tri_cycle hg hg hg (le_refl _) (le_refl _) (by omega)
  have z : g-g=0 := by omega
  have k : 3*g+g=2*(g+g) := by omega
  rw [z] at s0 s1;rw [k] at s1 s2
  exact ⟨⟨2,by change ar g g g (ar g g g 0)=2*g;rw [s1,s2]⟩,⟨1,s1⟩⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem triangles {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ra : a ≤ b+c) (rb : b ≤ a+c) (rc : c ≤ a+b) (h : Heads ⟨a,b,c⟩) : a=b ∧ b=c := by
  have first {i j k : ℤ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ji : j ≤ i) (ki : k ≤ i)
      (last : i ≤ j+k) (hh : Heads ⟨i,j,k⟩) : i=j ∧ j=k := by
    by_cases strict : i < j+k
    · exact triangle_equal hi hj hk ji ki strict hh
    · exact False.elim (saturated_no hj hk (by omega) hh)
  by_cases ba : b ≤ a
  · by_cases ca : c ≤ a
    · exact first ha hb hc ba ca ra h
    · have k := first hc ha hb (by omega) (by omega) rc ((heads_rotate hc ha hb).mpr h)
      omega
  · by_cases cb : c ≤ b
    · have k := first hb hc ha cb (by omega) (by omega) ((heads_rotate ha hb hc).mp h)
      omega
    · have k := first hc ha hb (by omega) (by omega) rc ((heads_rotate hc ha hb).mpr h)
      omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem positive_rot {v : Vec} (h : Pos v) : Pos (rot v) := ⟨h.2.2,h.1,h.2.1⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem positive_L0 {v : Vec} (h : Pos v) : Pos (L0 v) := by
  rcases v with ⟨a,b,c⟩;simp only [Pos,L0,size] at *;omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem positive_L1 {v : Vec} (h : Pos v) : Pos (L1 v) := by
  rcases v with ⟨a,b,c⟩;simp only [Pos,L1,size] at *;omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem positive_L2 {v : Vec} (h : Pos v) : Pos (L2 v) := by
  rcases v with ⟨a,b,c⟩;simp only [Pos,L2,size] at *;omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem cone_pos {v : Vec} (h : Cone v) : Pos v := by
  induction h with
  | base g hg => exact ⟨hg,hg,hg⟩
  | grow0 h ih => exact positive_L0 ih
  | grow1 h ih => exact positive_L1 ih
  | grow2 h ih => exact positive_L2 ih
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem heads_rot' {v : Vec} (hv : Pos v) : Heads (rot v) ↔ Heads v :=
  heads_rotate hv.2.2 hv.1 hv.2.1
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem heads_L0 {v : Vec} (hv : Pos v) : Heads (L0 v) ↔ Heads v := by
  obtain ⟨a,b,c⟩:=v
  obtain ⟨ha,hb,hc⟩:=hv
  dsimp only at ha hb hc
  have h:=heads_subtract (a:=a+b+c) hb hc (by omega)
  simpa [size,L0,show a+b+c-b-c=a by omega] using h
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem heads_L1 {v : Vec} (hv : Pos v) : Heads (L1 v) ↔ Heads v := by
  rcases v with ⟨a,b,c⟩
  rcases hv with ⟨ha,hb,hc⟩
  dsimp only at ha hb hc
  have h1 := heads_rotate ha (show 0 < a+b+c by omega) hc
  have h2 := heads_subtract (a:=a+b+c) hc ha (by omega)
  have h3 := heads_rotate ha hb hc
  change Heads ⟨a,a+b+c,c⟩ ↔ Heads ⟨a,b,c⟩
  rw [h1,h2,show a+b+c-c-a=b by omega]
  exact h3.symm
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem heads_L2 {v : Vec} (hv : Pos v) : Heads (L2 v) ↔ Heads v := by
  rcases v with ⟨a,b,c⟩
  rcases hv with ⟨ha,hb,hc⟩
  dsimp only at ha hb hc
  have h1 := heads_rotate (show 0 < a+b+c by omega) ha hb
  have h2 := heads_subtract (a:=a+b+c) ha hb (by omega)
  have h3 := heads_rotate hc ha hb
  change Heads ⟨a,b,a+b+c⟩ ↔ Heads ⟨a,b,c⟩
  rw [←h1,h2,show a+b+c-a-b=c by omega]
  exact h3
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem head_cone {v : Vec} (h : Cone v) : Heads v := by
  induction h with
  | base g hg => exact heads_diag hg
  | grow0 h ih => exact (heads_L0 (cone_pos h)).mpr ih
  | grow1 h ih => exact (heads_L1 (cone_pos h)).mpr ih
  | grow2 h ih => exact (heads_L2 (cone_pos h)).mpr ih
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem cone_of_head {v : Vec} (hv : Pos v) (h : Heads v) : Cone v := by
  have bound (n : ℕ) : ∀ w : Vec, size w ≤ (n:ℤ) → Pos w → Heads w → Cone w := by
    induction n with
    | zero =>
      rintro ⟨a,b,c⟩ hs hp _
      simp only [size,Pos] at hs hp;omega
    | succ n ih =>
      rintro ⟨a,b,c⟩ hs ⟨ha,hb,hc⟩ H
      dsimp only at ha hb hc
      change a+b+c ≤ (n+1:ℕ) at hs
      by_cases Wa : b+c < a
      · let u : Vec := ⟨a-b-c,b,c⟩
        have pu : Pos u := by simp only [u,Pos];omega
        have E : L0 u=⟨a,b,c⟩ := by simp [L0,size,u]; omega
        rw [←E] at H ⊢
        exact Cone.grow0 (ih u (by simp only [u,size];omega) pu ((heads_L0 pu).mp H))
      · by_cases Wb : a+c < b
        · let u : Vec := ⟨a,b-a-c,c⟩
          have pu : Pos u := by simp only [u,Pos];omega
          have E : L1 u=⟨a,b,c⟩ := by simp [L1,size,u]; omega
          rw [←E] at H ⊢
          exact Cone.grow1 (ih u (by simp only [u,size];omega) pu ((heads_L1 pu).mp H))
        · by_cases Wc : a+b < c
          · let u : Vec := ⟨a,b,c-a-b⟩
            have pu : Pos u := by simp only [u,Pos];omega
            have E : L2 u=⟨a,b,c⟩ := by simp [L2,size,u]
            rw [←E] at H ⊢
            exact Cone.grow2 (ih u (by simp only [u,size];omega) pu ((heads_L2 pu).mp H))
          · obtain ⟨e1,e2⟩:=triangles ha hb hc (by omega) (by omega) (by omega) H
            subst b;subst c;exact Cone.base a ha
  exact bound (size v).toNat v (by omega) hv h
end ArGeometry
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem heads_iff_cone (v : Vec) (hv : Pos v) : Heads v ↔ Cone v :=
  ⟨ArGeometry.cone_of_head hv,ArGeometry.head_cone⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem ar_periodic (v : Vec) (hv : Pos v) (x : ℤ) (hx : domain v.a v.b v.c x) :
    ∃ n : ℕ, 0 < n ∧ (ar v.a v.b v.c)^[n] x=x := by
  obtain ⟨ha,hb,hc⟩:=hv
  apply ArGeometry.period (by omega) (by omega) (by omega) (by omega) hx
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem first_head_L0 (v : Vec) (hv : Pos v) :
    Reach (ar (L0 v).a (L0 v).b (L0 v).c) 0 (2*(L0 v).a) ↔ Reach (ar v.a v.b v.c) 0 (2*v.a) := by
  obtain ⟨a,b,c⟩:=v;obtain ⟨ha,hb,hc⟩:=hv
  dsimp only at ha hb hc
  have H:=ArGeometry.subtract_first (a:=a+b+c) hb hc (by omega)
  simpa [L0,size,show a+b+c-b-c=a by omega] using H
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem right_rotation_first_head (v : Vec) (hv : Pos v) :
    Reach (ar v.c v.a v.b) 0 (2*v.c) ↔ Reach (ar v.a v.b v.c) 0 (2*(v.a+v.b)) := by
  obtain ⟨a,b,c⟩:=v;obtain ⟨ha,hb,hc⟩:=hv
  dsimp only at ha hb hc
  obtain ⟨h0,h1,h2⟩:=ArGeometry.shift_heads hc ha hb
  have E:=ArGeometry.cycle_equiv (x:=0) (y:=2*(a+b)) hc ha hb
    (by unfold domain; omega) (by unfold domain;omega)
  rw [h0,h2] at E
  change Reach (ar c a b) 0 (2*c) ↔ Reach (ar a b c) 0 (2*(a+b))
  constructor
  · intro h
    exact E.mp (ArGeometry.symmetric hc ha hb (x:=0) (by unfold domain;omega) h)
  · intro h
    exact ArGeometry.symmetric hc ha hb (x:=2*c) (by unfold domain;omega) (E.mpr h)
end LengthUD
end

-- LengthUD.WordHead
section
namespace LengthUD
theorem seven_fixed_iff_head (v : Vec) (hv : Pos v) :
    sevenFixed v ↔ Reach (ar v.a v.b v.c) 0 (2 * v.a) := by
  have ⟨ha,hb,hc⟩ := hv
  have posL : Pos (L0 v) := by simp only [Pos,L0,size]; omega
  have inside : domain (L0 v).a (L0 v).b (L0 v).c 0 := by
    simp only [domain,L0,size]; omega
  exact (seven_fixed_large v hv (ar_periodic (L0 v) posL 0 inside)).trans (first_head_L0 v hv)
theorem seven_dual_iff_heads (v : Vec) (hv : Pos v) :
    (sevenFixed v ∧ sevenFixed (rot v)) ↔ Heads v := by
  have ⟨ha,hb,hc⟩ := hv
  have hr : Pos (rot v) := ⟨hc,ha,hb⟩
  rw [seven_fixed_iff_head v hv, seven_fixed_iff_head (rot v) hr]
  exact and_congr_right fun _ => right_rotation_first_head v hv
theorem seven_dual_iff_cone (v : Vec) (hv : Pos v) :
    (sevenFixed v ∧ sevenFixed (rot v)) ↔ Cone v :=
  (seven_dual_iff_heads v hv).trans (heads_iff_cone v hv)
end LengthUD
end

-- LengthUD.Algebra
section
namespace LengthUD
def orbit : ℕ → ℤ → Vec
  | 0, g => ⟨g,g,g⟩
  | n+1, g => M (orbit n g)
def Good (x : Vec) : Prop := Cone x ∧ Cone (A x) ∧ Cone (B x)
private def kOne (x : Vec) : Vec :=
  ⟨6*x.a+2*x.b+x.c,4*x.a+5*x.b+8*x.c,9*x.a+3*x.b+7*x.c⟩
private def kTwo (x : Vec) : Vec :=
  ⟨4*x.a+x.c,8*x.a+7*x.b+2*x.c,5*x.a+7*x.b+3*x.c⟩
private def tri (x : Vec) : Prop :=
  x.a ≤ x.b+x.c ∧ x.b ≤ x.a+x.c ∧ x.c ≤ x.a+x.b
set_option maxHeartbeats 2400000 in
theorem algVecExt {x y : Vec} (ha : x.a=y.a) (hb : x.b=y.b) (hc : x.c=y.c) :
    x=y := by
  cases x; cases y; simp_all
set_option maxHeartbeats 2400000 in
private theorem positiveL0 {x : Vec} (h : Pos x) : Pos (L0 x) := by
  rcases h with ⟨ha,hb,hc⟩
  simp [Pos,L0,size]; omega
set_option maxHeartbeats 2400000 in
private theorem positiveL1 {x : Vec} (h : Pos x) : Pos (L1 x) := by
  rcases h with ⟨ha,hb,hc⟩
  simp [Pos,L1,size]; omega
set_option maxHeartbeats 2400000 in
private theorem positiveL2 {x : Vec} (h : Pos x) : Pos (L2 x) := by
  rcases h with ⟨ha,hb,hc⟩
  simp [Pos,L2,size]; omega
set_option maxHeartbeats 2400000 in
private theorem positiveRot {x : Vec} (h : Pos x) : Pos (rot x) := by
  exact ⟨h.2.2,h.1,h.2.1⟩
set_option maxHeartbeats 2400000 in
private theorem positiveA {x : Vec} (h : Pos x) : Pos (A x) := by
  rcases h with ⟨ha,hb,hc⟩
  simp [Pos,A]; omega
set_option maxHeartbeats 2400000 in
private theorem positiveB {x : Vec} (h : Pos x) : Pos (B x) := by
  rcases h with ⟨ha,hb,hc⟩
  simp [Pos,B]; omega
set_option maxHeartbeats 2400000 in
theorem algConePos {x : Vec} (h : Cone x) : Pos x := by
  induction h with
  | base g hg => exact ⟨hg,hg,hg⟩
  | grow0 _ ih => exact positiveL0 ih
  | grow1 _ ih => exact positiveL1 ih
  | grow2 _ ih => exact positiveL2 ih
set_option maxHeartbeats 2400000 in
private theorem branches {x : Vec} (h : Cone x) :
    (∃ g : ℤ, 0<g ∧ x=⟨g,g,g⟩) ∨
    (∃ y, Cone y ∧ x=L0 y) ∨
    (∃ y, Cone y ∧ x=L1 y) ∨
    (∃ y, Cone y ∧ x=L2 y) := by
  cases h with
  | base g hg => exact .inl ⟨g,hg,rfl⟩
  | grow0 h => exact .inr (.inl ⟨_,h,rfl⟩)
  | grow1 h => exact .inr (.inr (.inl ⟨_,h,rfl⟩))
  | grow2 h => exact .inr (.inr (.inr ⟨_,h,rfl⟩))
set_option maxHeartbeats 2400000 in
private theorem coneTriangle {x : Vec} (h : Cone x) (t : tri x) :
    x.a=x.b ∧ x.b=x.c := by
  rcases branches h with ⟨_,_,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
  · exact ⟨rfl,rfl⟩
  all_goals
    obtain ⟨ha,hb,hc⟩ := algConePos hv
    simp [tri,L0,L1,L2,size] at t
    omega
set_option maxHeartbeats 2400000 in
private theorem inverse0 {x : Vec} (p : Pos x) : Cone (L0 x) ↔ Cone x := by
  refine ⟨?_, fun h => Cone.grow0 h⟩
  intro h
  rcases p with ⟨xa,xb,xc⟩
  rcases branches h with ⟨g,_,e⟩ | ⟨y,hy,e⟩ | ⟨y,hy,e⟩ | ⟨y,hy,e⟩
  · have e0 := congrArg Vec.a e
    have e1 := congrArg Vec.b e
    simp [L0,size] at e0 e1
    omega
  · have e0 := congrArg Vec.a e
    have e1 := congrArg Vec.b e
    have e2 := congrArg Vec.c e
    simp [L0,size] at e0 e1 e2
    have eq : x=y := algVecExt (by omega) e1 e2
    exact eq.symm ▸ hy
  all_goals
    obtain ⟨ya,yb,yc⟩ := algConePos hy
    have e0 := congrArg Vec.a e
    have e1 := congrArg Vec.b e
    have e2 := congrArg Vec.c e
    simp [L0,L1,L2,size] at e0 e1 e2
    omega
set_option maxHeartbeats 2400000 in
private theorem rot3 (x : Vec) : rot (rot (rot x))=x := by cases x; rfl
set_option maxHeartbeats 2400000 in
private theorem rotL0 (x : Vec) : rot (L0 x)=L1 (rot x) := by (apply algVecExt <;> simp [L0,L1,rot,size]; ring)
set_option maxHeartbeats 2400000 in
private theorem rotL1 (x : Vec) : rot (L1 x)=L2 (rot x) := by (apply algVecExt <;> simp [L1,L2,rot,size]; ring)
set_option maxHeartbeats 2400000 in
private theorem rotL2 (x : Vec) : rot (L2 x)=L0 (rot x) := by (apply algVecExt <;> simp [L0,L2,rot,size]; ring)
set_option maxHeartbeats 2400000 in
private theorem coneRotForward {x : Vec} (h : Cone x) : Cone (rot x) := by
  induction h with
  | base g hg => exact Cone.base g hg
  | grow0 _ ih => rw [rotL0]; exact Cone.grow1 ih
  | grow1 _ ih => rw [rotL1]; exact Cone.grow2 ih
  | grow2 _ ih => rw [rotL2]; exact Cone.grow0 ih
set_option maxHeartbeats 2400000 in
private theorem coneRot {x : Vec} : Cone (rot x) ↔ Cone x := by
  refine ⟨fun h => ?_, coneRotForward⟩
  simpa only [rot3] using coneRotForward (coneRotForward h)
set_option maxHeartbeats 2400000 in
private theorem inverse1 {x : Vec} (p : Pos x) : Cone (L1 x) ↔ Cone x := by
  have e : L1 x=rot (L0 (rot (rot x))) := by rw [rotL0,rot3]
  rw [e,coneRot,inverse0 (positiveRot (positiveRot p)),coneRot,coneRot]
set_option maxHeartbeats 2400000 in
private theorem coneM {x : Vec} (p : Pos x) : Cone (M x) ↔ Cone x := by
  have e : M x=L0 (rot x) := by (apply algVecExt <;> simp [M,L0,rot,size]; ring)
  rw [e,inverse0 (positiveRot p),coneRot]
set_option maxHeartbeats 2400000 in
private theorem commA (x : Vec) : A (M x)=M (A x) := by (apply algVecExt <;> simp [A,M,size] <;> ring)
set_option maxHeartbeats 2400000 in
private theorem commB (x : Vec) : B (M x)=M (B x) := by (apply algVecExt <;> simp [B,M,size] <;> ring)
set_option maxHeartbeats 2400000 in
private theorem goodM {x : Vec} (p : Pos x) : Good (M x) ↔ Good x := by
  unfold Good
  rw [commA,commB,coneM p,coneM (positiveA p),coneM (positiveB p)]
set_option maxHeartbeats 2400000 in
private theorem certificate1 (x : Vec) : B (L1 x)=L0 (L1 (kOne x)) := by (apply algVecExt <;> simp [kOne,B,L0,L1,size] <;> ring)
set_option maxHeartbeats 2400000 in
private theorem certificate2 (x : Vec) : A (L2 x)=L0 (kTwo x) := by (apply algVecExt <;> simp [kTwo,A,L0,L2,size] <;> ring)
set_option maxHeartbeats 2400000 in
private theorem reject1 {x : Vec} (p : Pos x) : ¬ Cone (B (L1 x)) := by
  intro h
  rcases p with ⟨ha,hb,hc⟩
  have pk : Pos (kOne x) := by simp [Pos,kOne]; omega
  rw [certificate1,inverse0 (positiveL1 pk),inverse1 pk] at h
  have t : tri (kOne x) := by simp [tri,kOne]; omega
  obtain ⟨e1,e2⟩ := coneTriangle h t
  simp [kOne] at e1 e2
  omega
set_option maxHeartbeats 2400000 in
private theorem reject2 {x : Vec} (p : Pos x) : ¬ Cone (A (L2 x)) := by
  intro h
  rcases p with ⟨ha,hb,hc⟩
  have pk : Pos (kTwo x) := by simp [Pos,kTwo]; omega
  rw [certificate2,inverse0 pk] at h
  have t : tri (kTwo x) := by simp [tri,kTwo]; omega
  obtain ⟨e1,e2⟩ := coneTriangle h t
  simp [kTwo] at e1 e2
  omega
set_option maxHeartbeats 2400000 in
private theorem goodDiag (g : ℤ) (hg : 0<g) : Good ⟨g,g,g⟩ := by
  let e : Vec := ⟨g,g,g⟩
  have ce : Cone e := Cone.base g hg
  have hA : A e=L0 (L1 (L2 (L2 (L0 e)))) := by dsimp [e]; (apply algVecExt <;> simp [A,L0,L1,L2,size] <;> ring)
  have hB : B e=L0 (L1 (L2 (L1 (L0 (L0 e))))) := by dsimp [e]; (apply algVecExt <;> simp [B,L0,L1,L2,size] <;> ring)
  change Cone e ∧ Cone (A e) ∧ Cone (B e)
  rw [hA,hB]
  exact ⟨ce,Cone.grow0 (Cone.grow1 (Cone.grow2 (Cone.grow2 (Cone.grow0 ce)))),
    Cone.grow0 (Cone.grow1 (Cone.grow2 (Cone.grow1 (Cone.grow0 (Cone.grow0 ce)))))⟩
set_option maxHeartbeats 2400000 in
private theorem smallerStep {x : Vec} (h : Good x) :
    (∃g : ℤ, 0<g ∧ x=⟨g,g,g⟩) ∨
    ∃u : Vec, Good u ∧ x=M u ∧ size u<size x := by
  rcases h with ⟨hc,ha,hb⟩
  rcases branches hc with seed | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
  · exact Or.inl seed
  · obtain pv := algConePos hv
    have e : L0 v=M (rot (rot v)) := by (apply algVecExt <;> simp [M,L0,rot,size]; ring)
    have g : Good (L0 v) := ⟨Cone.grow0 hv,ha,hb⟩
    rw [e] at g
    refine Or.inr ⟨rot (rot v),(goodM (positiveRot (positiveRot pv))).mp g,e,?_⟩
    rcases pv with ⟨va,vb,vc⟩
    simp [size,rot,L0]; omega
  · exact (reject1 (algConePos hv) hb).elim
  · exact (reject2 (algConePos hv) ha).elim
set_option maxHeartbeats 2400000 in
theorem exactLock (x : Vec) : Good x ↔ ∃ (g : ℤ) (n : ℕ), 0<g ∧ x=orbit n g := by
  constructor
  · intro hx
    have small : ∀ (bound : ℕ) (v : Vec), size v ≤ (bound:ℤ) → Good v →
        ∃ (g : ℤ) (n : ℕ), 0<g ∧ v=orbit n g := by
      intro bound
      induction bound with
      | zero =>
        intro v hs hv
        obtain ⟨va,vb,vc⟩ := algConePos hv.1
        simp [size] at hs
        omega
      | succ bound ih =>
        intro v hs hv
        rcases smallerStep hv with ⟨g,hg,rfl⟩ | ⟨u,hu,e,lt⟩
        · exact ⟨g,0,hg,rfl⟩
        · obtain ⟨g,n,hg,h⟩ := ih u (by omega) hu
          exact ⟨g,n+1,hg,by simp only [orbit,e,h]⟩
    exact small (size x).toNat x (by omega) hx
  · rintro ⟨g,n,hg,rfl⟩
    induction n with
    | zero => exact goodDiag g hg
    | succ n ih =>
      exact (goodM (algConePos ih.1)).mpr ih
end LengthUD
end

-- LengthUD.ConeEncoding
section
namespace LengthUD
namespace Presburger
def all {P : Type} (ps : List (Presburger P)) : Presburger P :=
  ps.foldr .conj (.equal (.const 0) (.const 0))
@[simp] theorem holds_all {P : Type} (ps : List (Presburger P)) (eta : P → ℤ) :
    (all ps).Holds eta ↔ ∀ p ∈ ps, p.Holds eta := by
  induction ps <;> simp_all [all, Holds, Lin.eval]
end Presburger
namespace Assembly
open Model
def sevenWidthExpr {P : Type} (a b c : Lin P) : Fin 7 → Lin P :=
  ![.add (.add b c) (.const (-1)),a,.add (.add a b) c,
    .add b (.const (-1)),b,c,c]
theorem sevenWidthExpr_eval {P : Type} (a b c : Lin P) (eta : P → ℤ) (i : Fin 7) :
    (sevenWidthExpr a b c i).eval eta =
      SevenBand.width ⟨a.eval eta,b.eval eta,c.eval eta⟩ (SevenBand.fromVar i) := by
  fin_cases i <;> simp [sevenWidthExpr,Lin.eval,SevenBand.width,SevenBand.fromVar,size] <;> ring
def positiveGuard {P : Type} (a b c : Lin P) : Presburger P :=
  .conj (.le (.const 1) a) (.conj (.le (.const 1) b) (.le (.const 1) c))
theorem positiveGuard_iff {P : Type} (a b c : Lin P) (eta : P → ℤ) :
    (positiveGuard a b c).Holds eta ↔ Pos ⟨a.eval eta,b.eval eta,c.eval eta⟩ := by
  simp only [positiveGuard,Presburger.Holds,Lin.eval,Pos]
  omega
def sevenGuard {P : Type} (a b c : Lin P) : Presburger (P ⊕ Fin 7) :=
  .conj ((positiveGuard a b c).rename Sum.inl)
    (Presburger.all ((List.finRange 7).map fun i =>
      .equal (.var (.inr i)) ((sevenWidthExpr a b c i).rename Sum.inl)))
theorem sevenGuard_iff {P : Type} (a b c : Lin P) (eta : P → ℤ) (rho : Fin 7 → Word) :
    (sevenGuard a b c).Holds (Sum.elim eta (fun v => (rho v).length)) ↔
      let v : Vec := ⟨a.eval eta,b.eval eta,c.eval eta⟩
      Pos v ∧ ∀ i, (rho i).length = sevenLength v i := by
  simp only [sevenGuard,Presburger.Holds,Presburger.holds_rename,Presburger.holds_all,
    List.forall_mem_map,Lin.eval_rename,Lin.eval]
  change ((positiveGuard a b c).Holds eta ∧
    ∀ i ∈ List.finRange 7, ((rho i).length : ℤ)=(sevenWidthExpr a b c i).eval eta) ↔ _
  rw [positiveGuard_iff]
  simp only [List.mem_finRange,true_implies,sevenWidthExpr_eval]
  constructor
  · rintro ⟨hv,hl⟩
    refine ⟨hv,fun i => ?_⟩
    have := hl i
    unfold sevenLength
    omega
  · rintro ⟨hv,hl⟩
    refine ⟨hv,fun i => ?_⟩
    have hi := SevenBand.nonneg _ hv (SevenBand.fromVar i)
    rw [hl i]
    exact Int.toNat_of_nonneg hi
def sevenModel {P : Type} (a b c : Lin P) : Model P where
  V := Fin 7
  decEq := inferInstance
  lhs := sevenLeft
  rhs := sevenRight
  guard := sevenGuard a b c
  perm := by decide
  nodup := by decide
  covers := by intro i; fin_cases i <;> decide
theorem sevenModel_sat {P : Type} (a b c : Lin P) (eta : P → ℤ) :
    (sevenModel a b c).Sat eta ↔
      let v : Vec := ⟨a.eval eta,b.eval eta,c.eval eta⟩
      Pos v ∧ sevenFixed v := by
  change (∃ rho : Fin 7 → Word, evalWord rho sevenLeft = evalWord rho sevenRight ∧
      (sevenGuard a b c).Holds (Sum.elim eta (fun i => (rho i).length))) ↔ _
  simp only [sevenGuard_iff,sevenFixed,FixedSat]
  aesop
def coneModel {P : Type} (a b c : Lin P) : Model P :=
  (sevenModel a b c).join (sevenModel c a b)
theorem coneModel_sat {P : Type} (a b c : Lin P) (eta : P → ℤ) :
    (coneModel a b c).Sat eta ↔ Cone ⟨a.eval eta,b.eval eta,c.eval eta⟩ := by
  rw [coneModel,join_sat,sevenModel_sat,sevenModel_sat]
  let v : Vec := ⟨a.eval eta,b.eval eta,c.eval eta⟩
  change (Pos v ∧ sevenFixed v) ∧ (Pos (rot v) ∧ sevenFixed (rot v)) ↔ Cone v
  constructor
  · rintro ⟨⟨hv,h1⟩,⟨_,h2⟩⟩
    exact (seven_dual_iff_cone v hv).mp ⟨h1,h2⟩
  · intro h
    have hv := algConePos h
    have hs := (seven_dual_iff_cone v hv).mpr h
    exact ⟨⟨hv,hs.1⟩,⟨⟨hv.2.2,hv.1,hv.2.1⟩,hs.2⟩⟩
def compile {P : Type} : ConeFormula P → Model P
  | .equal a b => Model.atom (.equal a b)
  | .le a b => Model.atom (.le a b)
  | .cone a b c => coneModel a b c
  | .conj p q => (compile p).join (compile q)
  | .existsInt p => (compile p).bind
theorem compile_correct {P : Type} (p : ConeFormula P) (eta : P → ℤ) :
    (compile p).Sat eta ↔ p.Holds eta := by
  induction p with
  | equal a b => exact Model.atom_sat _ _
  | le a b => exact Model.atom_sat _ _
  | cone a b c => exact coneModel_sat _ _ _ _
  | conj p q hp hq => simp only [compile,join_sat,ConeFormula.Holds,hp,hq]
  | existsInt p hp => simp only [compile,bind_sat,ConeFormula.Holds,hp]
end Assembly
end LengthUD
end

-- LengthUD.RawTarget
section
namespace LengthUD
inductive RawPA where
  | equal : Lin ℕ → Lin ℕ → RawPA
  | le : Lin ℕ → Lin ℕ → RawPA
  | conj : RawPA → RawPA → RawPA
  | existsInt : RawPA → RawPA
namespace RawPA
def Holds (eta : ℕ → ℤ) : RawPA → Prop
  | .equal a b => a.eval eta = b.eval eta
  | .le a b => a.eval eta ≤ b.eval eta
  | .conj p q => Holds eta p ∧ Holds eta q
  | .existsInt p => ∃ k : ℤ, Holds (Nat.casesOn · k eta) p
def encode {X : Type} (names : X → ℕ) : Presburger X → RawPA
  | .equal a b => .equal (a.rename names) (b.rename names)
  | .le a b => .le (a.rename names) (b.rename names)
  | .conj p q => .conj (encode names p) (encode names q)
  | .existsInt p => .existsInt (encode (Option.elim · 0 (Nat.succ ∘ names)) p)
theorem encode_correct {X : Type} (names : X → ℕ) (p : Presburger X) (eta : ℕ → ℤ) :
    (encode names p).Holds eta ↔ p.Holds (eta ∘ names) := by
  induction p generalizing eta with
  | equal a b => simp [encode,Holds,Presburger.Holds]
  | le a b => simp [encode,Holds,Presburger.Holds]
  | conj p q hp hq => simp [encode,Holds,Presburger.Holds,hp,hq]
  | existsInt p hp =>
    simp only [encode,Holds,Presburger.Holds]
    apply exists_congr
    intro k
    rw [hp]
    have hh : (Nat.casesOn · k eta) ∘ (Option.elim · 0 (Nat.succ ∘ names)) =
        (Option.elim · k (eta ∘ names)) := by funext x; cases x <;> rfl
    rw [hh]
end RawPA
namespace Assembly
namespace Model
def relabel {P Q : Type} (f : P → Q) (m : Model P) : Model Q where
  V := m.V
  decEq := m.decEq
  lhs := m.lhs
  rhs := m.rhs
  guard := m.guard.rename (Sum.map f id)
  perm := m.perm
  nodup := m.nodup
  covers := m.covers
@[simp] theorem relabel_sat {P Q : Type} (f : P → Q) (m : Model P) (eta : Q → ℤ) :
    (m.relabel f).Sat eta ↔ m.Sat (eta ∘ f) := by
  simp only [Sat,Realizes,relabel,Presburger.holds_rename]
  apply exists_congr
  intro rho
  apply and_congr_right
  intro _
  change m.guard.Holds ((Sum.elim eta (fun v => ((rho v).length : ℤ))) ∘ Sum.map f id) ↔
    m.guard.Holds (Sum.elim (eta ∘ f) (fun v => ((rho v).length : ℤ)))
  have hh : (Sum.elim eta (fun v => ((rho v).length : ℤ))) ∘ Sum.map f id =
      Sum.elim (eta ∘ f) (fun v => ((rho v).length : ℤ)) := by
    funext z; cases z <;> rfl
  rw [hh]
def closeFin : (n : ℕ) → Model (Fin n) → Model Empty
  | 0, m => m.relabel Fin.elim0
  | n+1, m => closeFin n ((m.relabel (Fin.cases none some)).bind)
theorem closeFin_sat (n : ℕ) (m : Model (Fin n)) :
    (closeFin n m).Sat Empty.elim ↔ ∃ eta : Fin n → ℤ, m.Sat eta := by
  induction n with
  | zero =>
    simp only [closeFin,relabel_sat]
    constructor
    · intro h; exact ⟨_,h⟩
    · rintro ⟨eta,h⟩
      have he : eta = Empty.elim ∘ Fin.elim0 := by funext i; exact i.elim0
      simpa only [he] using h
  | succ n ih =>
    rw [closeFin,ih]
    simp only [bind_sat,relabel_sat]
    constructor
    · rintro ⟨eta,k,h⟩; exact ⟨_,h⟩
    · rintro ⟨eta,h⟩
      refine ⟨eta ∘ Fin.succ,eta 0,?_⟩
      have he : (Option.elim · (eta 0) (eta ∘ Fin.succ)) ∘ Fin.cases none some = eta := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      simpa only [he] using h
def name {P : Type} (m : Model P) (v : m.V) : ℕ :=
  let _ : DecidableEq m.V := m.decEq
  (wordVars m.lhs).idxOf v
theorem name_lt {P : Type} (m : Model P) (v : m.V) : m.name v < (wordVars m.lhs).length := by
  let _ : DecidableEq m.V := m.decEq
  exact List.idxOf_lt_length_iff.mpr (m.covers v)
theorem name_injective {P : Type} (m : Model P) : Function.Injective m.name := by
  let _ : DecidableEq m.V := m.decEq
  intro v w he
  have hv := List.getElem_idxOf (m.name_lt v)
  have hw := List.getElem_idxOf (m.name_lt w)
  dsimp [name] at he
  have hi : (⟨m.name v,m.name_lt v⟩ : Fin (wordVars m.lhs).length) =
      ⟨m.name w,m.name_lt w⟩ := Fin.ext he
  exact hv.symm.trans ((congrArg (fun i : Fin (wordVars m.lhs).length => (wordVars m.lhs)[i]) hi).trans hw)
def extend {P : Type} (m : Model P) (rho : m.V → Word) (i : ℕ) : Word :=
  if hi : i < (wordVars m.lhs).length then rho ((wordVars m.lhs)[i]) else []
theorem extend_name {P : Type} (m : Model P) (rho : m.V → Word) :
    m.extend rho ∘ m.name = rho := by
  let _ : DecidableEq m.V := m.decEq
  funext v
  dsimp only [Function.comp_def,extend]
  rw [dif_pos (m.name_lt v)]
  congr 1
  exact List.getElem_idxOf (m.name_lt v)
end Model
structure Target where
  lhs : List (Token ℕ)
  rhs : List (Token ℕ)
  guard : RawPA
namespace Target
def Sat (t : Target) : Prop :=
  ∃ rho : ℕ → Word, evalWord rho t.lhs = evalWord rho t.rhs ∧
    t.guard.Holds (fun i => (rho i).length)
def Strict (t : Target) : Prop :=
  (wordVars t.lhs).Nodup ∧ (wordVars t.rhs).Nodup ∧
    (wordVars t.lhs).Perm (wordVars t.rhs)
def encode (m : Model Empty) : Target where
  lhs := rename m.name m.lhs
  rhs := rename m.name m.rhs
  guard := RawPA.encode (Sum.elim Empty.elim m.name) m.guard
theorem encode_strict (m : Model Empty) : (encode m).Strict := by
  simp only [Strict,encode,wordVars_rename]
  exact ⟨m.nodup.map m.name_injective, m.rhs_nodup.map m.name_injective,
    (m.perm.filterMap _).map _⟩
theorem encode_sat (m : Model Empty) : (encode m).Sat ↔ m.Sat Empty.elim := by
  have hv (rho : ℕ → Word) :
      (fun i => ((rho i).length : ℤ)) ∘ Sum.elim Empty.elim m.name =
        m.valuation Empty.elim (rho ∘ m.name) := by
    funext z; cases z with
    | inl p => exact p.elim
    | inr v => rfl
  simp only [Sat,encode,eval_rename,RawPA.encode_correct]
  constructor
  · rintro ⟨rho,he,hg⟩
    refine ⟨rho ∘ m.name,he,?_⟩
    simpa only [hv] using hg
  · rintro ⟨rho,he,hg⟩
    refine ⟨m.extend rho,?_,?_⟩
    · simpa only [m.extend_name] using he
    · simpa only [hv,m.extend_name] using hg
def finiteAssignment (ws : List Word) (i : ℕ) : Word := (ws[i]?).getD []
theorem encoded_finite_witness (m : Model Empty) :
    (encode m).Sat ↔ ∃ ws : List Word,
      evalWord (finiteAssignment ws) (encode m).lhs = evalWord (finiteAssignment ws) (encode m).rhs ∧
      (encode m).guard.Holds (fun i => (finiteAssignment ws i).length) := by
  constructor
  · intro h
    obtain ⟨rho,he,hg⟩ := (encode_sat m).mp h
    have hh : finiteAssignment ((wordVars m.lhs).map rho) = m.extend rho := by
      funext i
      by_cases hi : i < (wordVars m.lhs).length
      · simp [finiteAssignment,Model.extend,hi]
      · simp [finiteAssignment,Model.extend,hi]
    refine ⟨(wordVars m.lhs).map rho,?_,?_⟩
    · simpa only [hh,encode,eval_rename,m.extend_name] using he
    · rw [hh]
      rw [encode,RawPA.encode_correct]
      have hv : (fun i => ((m.extend rho i).length : ℤ)) ∘ Sum.elim Empty.elim m.name =
          m.valuation Empty.elim rho := by
        funext z; cases z with
        | inl p => exact p.elim
        | inr v => exact congrArg (fun w : Word => (w.length : ℤ)) (congrFun (m.extend_name rho) v)
      simpa only [hv] using hg
  · rintro ⟨ws,h⟩; exact ⟨finiteAssignment ws,h⟩
end Target
end Assembly
end LengthUD
end

-- H10RawPorts
section
namespace LengthUD.H10Bridge
open Assembly
private def parameterPrefix (n : ℕ) : List (Token (Fin n)) := (List.finRange n).map Token.var
private theorem varsPrefix (n : ℕ) : wordVars (parameterPrefix n)=List.finRange n := by
  simp [parameterPrefix,wordVars,List.filterMap_map]
def materialize {n : ℕ} (m : Model (Fin n)) : Model Empty where
  V := Fin n ⊕ m.V
  decEq := by letI := m.decEq; infer_instance
  lhs := rename Sum.inl (parameterPrefix n) ++ rename Sum.inr m.lhs
  rhs := rename Sum.inl (parameterPrefix n) ++ rename Sum.inr m.rhs
  guard := m.guard.rename Sum.inr
  perm := (List.Perm.refl _).append (m.perm.map _)
  nodup := by
    simp only [wordVars_append,wordVars_rename,varsPrefix]
    apply sum_nodup
    · exact List.nodup_finRange n
    · exact m.nodup
  covers := by
    intro v
    simp only [wordVars_append,wordVars_rename,varsPrefix,List.mem_append]
    cases v with
    | inl i => exact Or.inl (List.mem_map.mpr ⟨i,by simp,rfl⟩)
    | inr i => exact Or.inr (List.mem_map.mpr ⟨i,m.covers i,rfl⟩)
private theorem materialized_realizes {n : ℕ} (m : Model (Fin n))
    (rho : Fin n ⊕ m.V → Word) :
    (materialize m).Realizes Empty.elim rho ↔
      m.Realizes (fun i => (rho (.inl i)).length) (rho ∘ Sum.inr) := by
  have he : (materialize m).valuation Empty.elim rho ∘ Sum.inr =
      m.valuation (fun i => (rho (.inl i)).length) (rho ∘ Sum.inr) := by
    funext z
    cases z <;> rfl
  simp only [Model.Realizes,materialize,eval_append,eval_rename,Presburger.holds_rename]
  change (_ ++ _ = _ ++ _ ∧ m.guard.Holds ((materialize m).valuation Empty.elim rho ∘ Sum.inr)) ↔ _
  rw [he,List.append_cancel_left_eq]
  exact Iff.rfl
def markedSolvable (t : Target) (j k : ℕ) : Prop :=
  ∃ rho : ℕ → Word, (rho j).length=k ∧ evalWord rho t.lhs=evalWord rho t.rhs ∧
    t.guard.Holds (fun i => (rho i).length)
private theorem encodedPoint (m : Model Empty) (rho : ℕ → Word) :
    (evalWord rho (Target.encode m).lhs=evalWord rho (Target.encode m).rhs ∧
       (Target.encode m).guard.Holds (fun i => (rho i).length)) ↔
      m.Realizes Empty.elim (rho ∘ m.name) := by
  have he : (fun i => ((rho i).length : ℤ)) ∘ Sum.elim Empty.elim m.name =
      m.valuation Empty.elim (rho ∘ m.name) := by
    funext z
    cases z with
    | inl e => exact e.elim
    | inr _ => rfl
  simp only [Model.Realizes,Target.encode,eval_rename,RawPA.encode_correct,he]
private theorem encodedMarked (m : Model Empty) (v : m.V) (k : ℕ) :
    markedSolvable (Target.encode m) (m.name v) k ↔
      ∃ rho : m.V → Word, (rho v).length=k ∧ m.Realizes Empty.elim rho := by
  constructor
  · rintro ⟨rho,hl,hw⟩
    exact ⟨rho ∘ m.name,hl,(encodedPoint m _).mp hw⟩
  · rintro ⟨rho,hl,hw⟩
    have point := congrFun (m.extend_name rho) v
    refine ⟨m.extend rho,?_,(encodedPoint m _).mpr ?_⟩
    · exact (congrArg List.length point).trans hl
    · simpa only [m.extend_name] using hw
theorem materializedMarked {n : ℕ} (m : Model (Fin n)) (i : Fin n) (k : ℕ) :
    markedSolvable (Target.encode (materialize m)) ((materialize m).name (.inl i)) k ↔
      ∃ eta : Fin n → ℤ, eta i=(k:ℤ) ∧ (∀ j,0 ≤ eta j) ∧ m.Sat eta := by
  apply (encodedMarked (materialize m) (Sum.inl i) k).trans
  constructor
  · rintro ⟨rho,hl,hw⟩
    refine ⟨fun j => (rho (.inl j)).length,by change ((rho (.inl i)).length:ℤ)=(k:ℤ); exact_mod_cast hl,
      fun _ => Int.natCast_nonneg _,rho ∘ Sum.inr,(materialized_realizes _ _).mp hw⟩
  · rintro ⟨eta,hi,nn,rho,hw⟩
    let sigma : Fin n ⊕ m.V → Word := Sum.elim (fun j => List.replicate (eta j).toNat false) rho
    have hl (j : Fin n) : ((sigma (.inl j)).length:ℤ)=eta j := by
      simp [sigma,Int.toNat_of_nonneg (nn j)]
    have env : (fun j => ((sigma (.inl j)).length:ℤ))=eta := funext hl
    refine ⟨sigma,by have hh := (hl i).trans hi; exact_mod_cast hh,
      (materialized_realizes _ _).mpr ?_⟩
    have agreement : sigma ∘ Sum.inr=rho := funext (fun _ => rfl)
    rw [env,agreement]
    exact hw
theorem materializedPortOccurs {n : ℕ} (m : Model (Fin n)) (i : Fin n) :
    let visible := materialize m
    let j := visible.name (Sum.inl i)
    j ∈ wordVars (Target.encode visible).lhs ∧ j ∈ wordVars (Target.encode visible).rhs := by
  dsimp only
  simp only [Target.encode,wordVars_rename]
  exact ⟨List.mem_map.mpr ⟨_,(materialize m).covers (.inl i),rfl⟩,
    List.mem_map.mpr ⟨_,(materialize m).rhs_covers (.inl i),rfl⟩⟩
end LengthUD.H10Bridge
end

-- LengthUD.ConeArithmetic
section
namespace LengthUD
def S (n : ℕ) : ℤ := size (orbit n 1)
def InRank (s : ℤ) : Prop := ∃ n : ℕ, s = S n
set_option maxHeartbeats 2400000 in
private theorem ordered (n : ℕ) :
    0 < (orbit n 1).c ∧ (orbit n 1).c ≤ (orbit n 1).b ∧
    (orbit n 1).b ≤ (orbit n 1).a := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [orbit,M,size]
    omega
set_option maxHeartbeats 2400000 in
theorem Spos (n : ℕ) : 0 < S n := by
  obtain ⟨hc,hb,ha⟩ := ordered n
  unfold S size
  omega
set_option maxHeartbeats 2400000 in
theorem Sgap (n : ℕ) : 5 * S n ≤ 3 * S (n+1) := by
  obtain ⟨hc,hb,ha⟩ := ordered n
  simp [S,orbit,M,size]
  omega
set_option maxHeartbeats 2400000 in
private theorem Sstep (n : ℕ) : S n < S (n+1) := by
  have := Sgap n
  have := Spos n
  omega
set_option maxHeartbeats 2400000 in
private theorem Smono : Monotone S :=
  monotone_nat_of_le_succ fun n => (Sstep n).le
set_option maxHeartbeats 2400000 in
private theorem distinctGap {s t : ℤ} (hs : InRank s) (ht : InRank t) (lt : s < t) :
    5*s ≤ 3*t := by
  obtain ⟨i,rfl⟩ := hs
  obtain ⟨j,rfl⟩ := ht
  have hi : i+1 ≤ j := by
    by_contra! h
    have := Smono (show j ≤ i by omega)
    omega
  have := Smono hi
  have := Sgap i
  omega
set_option maxHeartbeats 2400000 in
private theorem ranksUnbounded (b : ℤ) : ∃ n : ℕ, b < S n := by
  have h : ∀ k : ℕ, (k:ℤ)+3 ≤ S k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        have := Sstep k
        omega
  exact ⟨b.toNat,by have := h b.toNat; omega⟩
def ConeDiv (t n : ℤ) : Prop := Cone ⟨2*n+t,t,t⟩
set_option maxHeartbeats 2400000 in
private theorem equalTail {v : Vec} (h : Cone v) :
    v.b=v.c → ∃ k : ℕ, v.a=(2*(k:ℤ)+1)*v.b := by
  induction h with
  | base g hg =>
    intro _
    exact ⟨0,by simp [diag]⟩
  | @grow0 x hx ih =>
    intro eq
    change x.b=x.c at eq
    obtain ⟨k,hk⟩ := ih eq
    refine ⟨k+1,?_⟩
    change x.a+x.b+x.c=(2*((k+1:ℕ):ℤ)+1)*x.b
    rw [hk,←eq]
    push_cast
    ring
  | @grow1 x hx ih =>
    intro eq
    obtain ⟨ha,hb,hc⟩ := algConePos hx
    change x.a+x.b+x.c=x.c at eq
    omega
  | @grow2 x hx ih =>
    intro eq
    obtain ⟨ha,hb,hc⟩ := algConePos hx
    change x.b=x.a+x.b+x.c at eq
    omega
set_option maxHeartbeats 2400000 in
private theorem makeEqualTail (t : ℤ) (ht : 0 < t) (k : ℕ) :
    Cone ⟨(2*(k:ℤ)+1)*t,t,t⟩ := by
  induction k with
  | zero => simpa [diag] using Cone.base t ht
  | succ k ih =>
    have h := Cone.grow0 ih
    convert h using 1
    apply algVecExt
    · simp [L0,size]; ring
    · rfl
    · rfl
set_option maxHeartbeats 2400000 in
theorem coneDiv_iff (t n : ℤ) :
    ConeDiv t n ↔ 0 < t ∧ 0 ≤ n ∧ t ∣ n := by
  constructor
  · intro h
    obtain ⟨_,ht,_⟩ := algConePos h
    obtain ⟨k,hk⟩ := equalTail h rfl
    change 0 < t at ht
    change 2*n+t=(2*(k:ℤ)+1)*t at hk
    have e : n=t*(k:ℤ) := by nlinarith only [hk]
    exact ⟨ht,by rw [e]; positivity,⟨(k:ℤ),e⟩⟩
  · rintro ⟨ht,hn,q,hq⟩
    have hq' : 0 ≤ q := by
      by_contra! neg
      have := mul_neg_of_pos_of_neg ht neg
      omega
    have h := makeEqualTail t ht q.toNat
    rw [Int.toNat_of_nonneg hq'] at h
    have e : 2*n+t=(2*q+1)*t := by rw [hq]; ring
    unfold ConeDiv
    rw [e]
    exact h
def Content (t : ℤ) (v : Vec) : Prop :=
  ConeDiv t v.a ∧ ConeDiv t v.b ∧ ConeDiv t v.c ∧
  ∃ u v' w : ℤ, ConeDiv v.a u ∧ ConeDiv v.b v' ∧ ConeDiv v.c w ∧ u+v'=t+w
private def DivAll (t : ℤ) (v : Vec) : Prop := t ∣ v.a ∧ t ∣ v.b ∧ t ∣ v.c
set_option maxHeartbeats 2400000 in
private theorem divAllM (t : ℤ) (v : Vec) : DivAll t (M v) ↔ DivAll t v := by
  change (t ∣ v.a+v.b+v.c ∧ t ∣ v.a ∧ t ∣ v.b) ↔ (t ∣ v.a ∧ t ∣ v.b ∧ t ∣ v.c)
  constructor
  · rintro ⟨hs,ha,hb⟩
    exact ⟨ha,hb,by simpa using dvd_sub hs (dvd_add ha hb)⟩
  · rintro ⟨ha,hb,hc⟩
    exact ⟨dvd_add (dvd_add ha hb) hc,ha,hb⟩
set_option maxHeartbeats 2400000 in
private theorem divAllOrbit (n : ℕ) (g t : ℤ) :
    DivAll t (orbit n g) ↔ t ∣ g := by
  induction n with
  | zero => simp [DivAll,orbit]
  | succ n ih => exact (divAllM _ _).trans ih
set_option maxHeartbeats 2400000 in
private theorem orbitCombination (n : ℕ) (g : ℤ) :
    ∃ i j k : ℤ, i*(orbit n g).a+j*(orbit n g).b+k*(orbit n g).c=g := by
  induction n with
  | zero => exact ⟨1,0,0,by simp [orbit]⟩
  | succ n ih =>
    obtain ⟨i,j,k,h⟩ := ih
    refine ⟨k,i-k,j-k,?_⟩
    simp only [orbit,M,size]
    linear_combination h
set_option maxHeartbeats 2400000 in
private theorem dvdBound {d n : ℤ} (hd : 0 < d) (hn : 0 < n) (h : d ∣ n) : d ≤ n := by
  obtain ⟨k,hk⟩ := h
  have hkpos : 0 < k := by
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos hd.le bad
    omega
  have := mul_nonneg hd.le (show 0 ≤ k-1 by omega)
  nlinarith only [this,hk]
set_option maxHeartbeats 2400000 in
private theorem comboWitness {v : Vec} {g : ℤ} (hv : Pos v)
    (h : ∃ i j k : ℤ,i*v.a+j*v.b+k*v.c=g) :
    ∃ u v' w : ℤ, ConeDiv v.a u ∧ ConeDiv v.b v' ∧ ConeDiv v.c w ∧ u+v'=g+w := by
  obtain ⟨ha,hb,hc⟩ := hv
  obtain ⟨i,j,k,H⟩ := h
  let m : ℤ := |i|+|j|+|k|+1
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have mci : 0 ≤ i+m*v.c := by
    have hmc := mul_nonneg hm (show 0 ≤ v.c-1 by omega)
    have hm' : -i ≤ m := by
      dsimp [m]
      have := neg_abs_le i
      have := abs_nonneg j
      have := abs_nonneg k
      omega
    nlinarith only [hmc,hm']
  have mcj : 0 ≤ j+m*v.c := by
    have hmc := mul_nonneg hm (show 0 ≤ v.c-1 by omega)
    have hm' : -j ≤ m := by
      dsimp [m]
      have := neg_abs_le j
      have := abs_nonneg i
      have := abs_nonneg k
      omega
    nlinarith only [hmc,hm']
  have mabk : 0 ≤ m*(v.a+v.b)-k := by
    have hab := mul_nonneg hm (show 0 ≤ v.a+v.b-1 by omega)
    have hm' : k ≤ m := by
      dsimp [m]
      have := le_abs_self k
      have := abs_nonneg i
      have := abs_nonneg j
      omega
    nlinarith only [hab,hm']
  refine ⟨v.a*(i+m*v.c),v.b*(j+m*v.c),v.c*(m*(v.a+v.b)-k),
    (coneDiv_iff _ _).mpr ⟨ha,mul_nonneg ha.le mci,⟨_,rfl⟩⟩,
    (coneDiv_iff _ _).mpr ⟨hb,mul_nonneg hb.le mcj,⟨_,rfl⟩⟩,
    (coneDiv_iff _ _).mpr ⟨hc,mul_nonneg hc.le mabk,⟨_,rfl⟩⟩,?_⟩
  linear_combination H
set_option maxHeartbeats 2400000 in
private theorem contentOrbit (n : ℕ) (g t : ℤ) (hg : 0 < g) :
    Content t (orbit n g) ↔ t=g := by
  have good := (exactLock (orbit n g)).mpr ⟨g,n,hg,rfl⟩
  have hv := algConePos good.1
  obtain ⟨ha,hb,hc⟩ := hv
  have hgall := (divAllOrbit n g g).mpr (dvd_refl g)
  obtain ⟨ga,gb,gc⟩ := hgall
  constructor
  · rintro ⟨ca,cb,cc,u,v,w,cu,cv,cw,e⟩
    obtain ⟨ht,_,ta⟩ := (coneDiv_iff _ _).mp ca
    have tb := ((coneDiv_iff _ _).mp cb).2.2
    have tc := ((coneDiv_iff _ _).mp cc).2.2
    have gu := dvd_trans ga ((coneDiv_iff _ _).mp cu).2.2
    have gv := dvd_trans gb ((coneDiv_iff _ _).mp cv).2.2
    have gw := dvd_trans gc ((coneDiv_iff _ _).mp cw).2.2
    have ez : t=u+v-w := by omega
    have gt : g ∣ t := by rw [ez]; exact dvd_sub (dvd_add gu gv) gw
    have tg := (divAllOrbit n g t).mp ⟨ta,tb,tc⟩
    exact le_antisymm (dvdBound ht hg tg) (dvdBound hg ht gt)
  · intro eq
    subst t
    exact ⟨(coneDiv_iff _ _).mpr ⟨hg,ha.le,ga⟩,
      (coneDiv_iff _ _).mpr ⟨hg,hb.le,gb⟩,
      (coneDiv_iff _ _).mpr ⟨hg,hc.le,gc⟩,
      comboWitness ⟨ha,hb,hc⟩ (orbitCombination n g)⟩
set_option maxHeartbeats 2400000 in
private theorem orbitScale (n : ℕ) (g : ℤ) :
    (orbit n g).a=g*(orbit n 1).a ∧ (orbit n g).b=g*(orbit n 1).b ∧
    (orbit n g).c=g*(orbit n 1).c := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    obtain ⟨ha,hb,hc⟩ := ih
    simp only [orbit,M,size]
    exact ⟨by rw [ha,hb,hc]; ring,ha,hb⟩
set_option maxHeartbeats 2400000 in
private theorem sizeScale (n : ℕ) (g : ℤ) : size (orbit n g)=g*S n := by
  obtain ⟨ha,hb,hc⟩ := orbitScale n g
  simp only [size,S]
  rw [ha,hb,hc]
  ring
def ConeMultiplier (t z : ℤ) : Prop :=
  ∃ v : Vec, Good v ∧ Content t v ∧ z=size v
set_option maxHeartbeats 2400000 in
theorem coneMultiplier_iff (t z : ℤ) :
    ConeMultiplier t z ↔ 0 < t ∧ ∃ s : ℤ, InRank s ∧ z=t*s := by
  constructor
  · rintro ⟨v,hgood,hcontent,rfl⟩
    obtain ⟨g,n,hg,rfl⟩ := (exactLock v).mp hgood
    have eq := (contentOrbit n g t hg).mp hcontent
    subst t
    exact ⟨hg,S n,⟨n,rfl⟩,sizeScale n g⟩
  · rintro ⟨ht,s,⟨n,rfl⟩,rfl⟩
    exact ⟨orbit n t,(exactLock _).mpr ⟨t,n,ht,rfl⟩,
      (contentOrbit n t t ht).mpr rfl,(sizeScale n t).symm⟩
def ConeMul (x y z : ℤ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ c p : ℤ, x+y+z < c ∧ 2*c ≤ p ∧
  ConeMultiplier (y+2) p ∧ ConeMultiplier (y+3) (p+c) ∧
  (0 < p+z+2*x ∧ ConeDiv (c+x) (p+z+2*x)) ∧
  (0 < p+z+2*x+y+2 ∧ ConeDiv (c+x+1) (p+z+2*x+y+2))
set_option maxHeartbeats 2400000 in
private theorem lockRank {b c p s t : ℤ} (hb : 2 ≤ b) (hc : 0 < c) (hp : 2*c ≤ p)
    (hs : InRank s) (ht : InRank t) (e0 : p=b*s) (e1 : p+c=(b+1)*t) : s=t := by
  have ps : 0 < s := by obtain ⟨i,rfl⟩ := hs; exact Spos i
  rcases lt_trichotomy s t with h | e | h
  · have gap := distinctGap hs ht h
    have h0 := mul_nonneg (show 0 ≤ b+1 by omega) (show 0 ≤ 3*t-5*s by omega)
    have h1 := mul_pos (show 0 < b+10 by omega) ps
    nlinarith only [h0,h1,hp,e0,e1]
  · exact e
  · have gap := distinctGap ht hs h
    have h0 := mul_nonneg (show 0 ≤ b+1 by omega) (show 0 ≤ 3*s-5*t by omega)
    have h1 := mul_pos (show 0 < 2*b-3 by omega) ps
    nlinarith only [h0,h1,hc,e0,e1]
set_option maxHeartbeats 2400000 in
private theorem smallMultiple {z w q t : ℤ} (hz : 0 ≤ z ∧ z < q) (hw : 0 ≤ w ∧ w < q)
    (e : z-w=t*q) : z=w := by
  rcases lt_trichotomy t 0 with neg | zero | pos
  · have h := mul_nonpos_of_nonpos_of_nonneg (show t+1 ≤ 0 by omega) (show 0 ≤ q by omega)
    nlinarith only [h,hz.1,hw.2,e]
  · rw [zero,zero_mul] at e; omega
  · have h := mul_nonneg (show 0 ≤ t-1 by omega) (show 0 ≤ q by omega)
    nlinarith only [h,hw.1,hz.2,e]
set_option maxHeartbeats 2400000 in
theorem coneMul_iff (x y z : ℤ) : ConeMul x y z ↔ 0 ≤ x ∧ 0 ≤ y ∧ z=x*y := by
  constructor
  · rintro ⟨hx,hy,hz,c,p,hc,hp,F0,F1,⟨_,D0⟩,⟨_,D1⟩⟩
    obtain ⟨_,s,hs,e0⟩ := (coneMultiplier_iff _ _).mp F0
    obtain ⟨_,t,ht,e1⟩ := (coneMultiplier_iff _ _).mp F1
    have he : s=t := lockRank (b:=y+2) (by omega) (by omega) hp hs ht e0 (by convert e1 using 1; ring)
    subst t
    have cs : c=s := by nlinarith only [e0,e1]
    subst s
    obtain ⟨_,_,k,hk⟩ := (coneDiv_iff _ _).mp D0
    obtain ⟨_,_,l,hl⟩ := (coneDiv_iff _ _).mp D1
    let m := c+x
    have ev : l-(y+2)=(k-l)*m := by dsimp [m]; nlinarith only [hk,hl]
    have delta : z-x*y=(l-(y+2))*(m+1) := by dsimp [m]; nlinarith only [hl,e0]
    rw [ev] at delta
    have hm : 0 < m := by dsimp [m]; omega
    have hzm : z < m := by dsimp [m]; omega
    have hmx : 0 < m-x := by dsimp [m]; omega
    have hmy : 0 ≤ m+1-y := by dsimp [m]; omega
    have kpos : 0 < (m-x)*(m+1) := mul_pos hmx (by omega)
    have kneg := mul_nonneg hx hmy
    have hxy := mul_nonneg hx hy
    have hsq := sq_nonneg m
    refine ⟨hx,hy,smallMultiple (q:=m*(m+1)) (t:=k-l) ⟨hz,?_⟩ ⟨hxy,?_⟩ ?_⟩
    · nlinarith only [hzm,hsq]
    · nlinarith only [kpos,kneg]
    · calc z-x*y = (k-l)*m*(m+1) := delta
           _ = (k-l)*(m*(m+1)) := by ring
  · rintro ⟨hx,hy,rfl⟩
    obtain ⟨n,hn⟩ := ranksUnbounded (x+y+x*y)
    let c := S n
    have hc : 0 < c := Spos n
    have hxy := mul_nonneg hx hy
    have hcy := mul_nonneg hc.le hy
    refine ⟨hx,hy,hxy,c,c*(y+2),hn,?_,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · nlinarith only [hcy]
    · exact (coneMultiplier_iff _ _).mpr ⟨by omega,c,⟨n,rfl⟩,by ring⟩
    · exact (coneMultiplier_iff _ _).mpr ⟨by omega,c,⟨n,rfl⟩,by ring⟩
    · nlinarith only [hc,hcy,hxy,hx]
    · exact (coneDiv_iff _ _).mpr ⟨by omega,by nlinarith only [hc,hcy,hxy,hx],⟨y+2,by ring⟩⟩
    · nlinarith only [hc,hcy,hxy,hx,hy]
    · exact (coneDiv_iff _ _).mpr ⟨by omega,by nlinarith only [hc,hcy,hxy,hx,hy],⟨y+2,by ring⟩⟩
end LengthUD
end

-- LengthUD.ArithmeticFormula
section
namespace LengthUD
private abbrev O2 (X : Type) := Option (Option X)
private abbrev O3 (X : Type) := Option (O2 X)
private def old2 {X : Type} (a : Lin X) : Lin (O2 X) :=
  a.rename (fun i => some (some i))
private def old3 {X : Type} (a : Lin X) : Lin (O3 X) :=
  a.rename (fun i => some (some (some i)))
private def env1 {X : Type} (eta : X → ℤ) (v : ℤ) : Option X → ℤ :=
  (Option.elim · v eta)
private def ex2 {X : Type} (body : Lin (O2 X) → Lin (O2 X) → ConeFormula (O2 X)) :
    ConeFormula X :=
  .existsInt (.existsInt (body (.var (some none)) (.var none)))
private def ex3 {X : Type} (body : Lin (O3 X) → Lin (O3 X) → Lin (O3 X) →
    ConeFormula (O3 X)) : ConeFormula X :=
  .existsInt (.existsInt (.existsInt (body (.var (some (some none))) (.var (some none))
    (.var none))))
@[simp] private theorem ex2sem {X : Type} (eta : X → ℤ)
    (f : Lin (O2 X) → Lin (O2 X) → ConeFormula (O2 X)) :
    ConeFormula.Holds eta (ex2 f) ↔ ∃ x y : ℤ, ConeFormula.Holds (env1 (env1 eta x) y)
      (f (.var (some none)) (.var none)) := Iff.rfl
@[simp] private theorem ex3sem {X : Type} (eta : X → ℤ)
    (f : Lin (O3 X) → Lin (O3 X) → Lin (O3 X) → ConeFormula (O3 X)) :
    ConeFormula.Holds eta (ex3 f) ↔ ∃ x y z : ℤ, ConeFormula.Holds
      (env1 (env1 (env1 eta x) y) z) (f (.var (some (some none))) (.var (some none))
      (.var none)) := Iff.rfl
@[simp] private theorem old2sem {X : Type} (eta : X → ℤ) (x y : ℤ) (t : Lin X) :
    (old2 t).eval (env1 (env1 eta x) y)=t.eval eta := by
  rw [old2,Lin.eval_rename]
  rfl
@[simp] private theorem old3sem {X : Type} (eta : X → ℤ) (x y z : ℤ) (t : Lin X) :
    (old3 t).eval (env1 (env1 (env1 eta x) y) z)=t.eval eta := by
  rw [old3,Lin.eval_rename]
  rfl
@[simp] private theorem env1some {X : Type} (eta : X → ℤ) (k : ℤ) (x : X) :
    env1 eta k (some x)=eta x := rfl
@[simp] private theorem env1none {X : Type} (eta : X → ℤ) (k : ℤ) :
    env1 eta k none=k := rfl
private def lc {X : Type} (i j k : ℤ) (a b c : Lin X) : Lin X :=
  .add (.add (.scale i a) (.scale j b)) (.scale k c)
private def goodFormula {X : Type} (a b c : Lin X) : ConeFormula X :=
  .conj (.cone a b c) (.conj
    (.cone (lc 11 8 6 a b c) (lc 6 5 2 a b c) (lc 2 4 3 a b c))
    (.cone (lc 19 15 9 a b c) (lc 9 10 6 a b c) (lc 6 3 4 a b c)))
set_option maxHeartbeats 2400000 in
private theorem holdsGoodFormula {X : Type} (eta : X → ℤ) (a b c : Lin X) :
    ConeFormula.Holds eta (goodFormula a b c) ↔ Good ⟨a.eval eta,b.eval eta,c.eval eta⟩ :=
  Iff.rfl
private def divFormula {X : Type} (t n : Lin X) : ConeFormula X :=
  .cone (.add (.scale 2 n) t) t t
set_option maxHeartbeats 2400000 in
private theorem holdsDivFormula {X : Type} (eta : X → ℤ) (t n : Lin X) :
    ConeFormula.Holds eta (divFormula t n) ↔ ConeDiv (t.eval eta) (n.eval eta) :=
  Iff.rfl
private def contentFormula {X : Type} (t a b c : Lin X) : ConeFormula X :=
  .conj (divFormula t a) (.conj (divFormula t b) (.conj (divFormula t c)
    (ex3 fun u v w => .conj (divFormula (old3 a) u) (.conj (divFormula (old3 b) v)
      (.conj (divFormula (old3 c) w) (.equal (.add u v) (.add (old3 t) w)))))))
set_option maxHeartbeats 2400000 in
private theorem holdsContentFormula {X : Type} (eta : X → ℤ) (t a b c : Lin X) :
    ConeFormula.Holds eta (contentFormula t a b c) ↔
      Content (t.eval eta) ⟨a.eval eta,b.eval eta,c.eval eta⟩ := by
  simp only [contentFormula,ConeFormula.Holds,holdsDivFormula,ex3sem,
    old3sem,Lin.eval,env1some,env1none,Content]
def multiplierFormula {X : Type} (t z : Lin X) : ConeFormula X :=
  ex3 fun a b c => .conj (goodFormula a b c) (.conj
    (contentFormula (old3 t) a b c) (.equal (old3 z) (.add (.add a b) c)))
set_option maxHeartbeats 2400000 in
theorem holds_multiplierFormula {X : Type} (eta : X → ℤ) (t z : Lin X) :
    ConeFormula.Holds eta (multiplierFormula t z) ↔ ConeMultiplier (t.eval eta) (z.eval eta) := by
  simp only [multiplierFormula,ex3sem,ConeFormula.Holds,holdsGoodFormula,
    holdsContentFormula,Lin.eval,old3sem,env1some,env1none,ConeMultiplier]
  constructor
  · rintro ⟨a,b,c,hg,hc,he⟩
    exact ⟨⟨a,b,c⟩,hg,hc,he⟩
  · rintro ⟨⟨a,b,c⟩,hg,hc,he⟩
    exact ⟨a,b,c,hg,hc,he⟩
private def posFormula {X : Type} (t : Lin X) : ConeFormula X := .le (.const 1) t
def mulFormula {X : Type} (x y z : Lin X) : ConeFormula X :=
  .conj (.le (.const 0) x) (.conj (.le (.const 0) y) (.conj (.le (.const 0) z)
    (ex2 fun c p =>
      let x' := old2 x
      let y' := old2 y
      let z' := old2 z
      let m := c.add x'
      let u := (p.add z').add (.scale 2 x')
      let v := (u.add y').add (.const 2)
      .conj (.le (((x'.add y').add z').add (.const 1)) c)
        (.conj (.le (.scale 2 c) p) (.conj (multiplierFormula (y'.add (.const 2)) p)
          (.conj (multiplierFormula (y'.add (.const 3)) (p.add c))
            (.conj (.conj (posFormula u) (divFormula m u))
              (.conj (posFormula v) (divFormula (m.add (.const 1)) v)))))))))
set_option maxHeartbeats 2400000 in
private theorem plusOneLe (a b : ℤ) : a+1 ≤ b ↔ a < b := by omega
set_option maxHeartbeats 2400000 in
theorem holds_mulFormula_ConeMul {X : Type} (eta : X → ℤ) (x y z : Lin X) :
    ConeFormula.Holds eta (mulFormula x y z) ↔ ConeMul (x.eval eta) (y.eval eta) (z.eval eta) := by
  simp only [mulFormula,posFormula,ex2sem,ConeFormula.Holds,Lin.eval,old2sem,
    env1some,env1none,holds_multiplierFormula,holdsDivFormula,ConeMul,plusOneLe]
  simp only [Int.lt_iff_add_one_le,zero_add]
set_option maxHeartbeats 2400000 in
theorem holds_mulFormula {X : Type} (eta : X → ℤ) (x y z : Lin X) :
    ConeFormula.Holds eta (mulFormula x y z) ↔
      0 ≤ x.eval eta ∧ 0 ≤ y.eval eta ∧ z.eval eta=x.eval eta*y.eval eta :=
  (holds_mulFormula_ConeMul eta x y z).trans (coneMul_iff _ _ _)
def coneCount {X : Type} : ConeFormula X → ℕ
  | .equal _ _ | .le _ _ => 0
  | .cone _ _ _ => 1
  | .conj p q => coneCount p+coneCount q
  | .existsInt p => coneCount p
set_option maxHeartbeats 2400000 in
theorem mulFormula_coneCount {X : Type} (x y z : Lin X) : coneCount (mulFormula x y z)=20 := rfl
inductive NatPoly (X : Type) where
  | const (n : ℕ)
  | var (i : X)
  | add (p q : NatPoly X)
  | mul (p q : NatPoly X)
namespace NatPoly
def eval {X : Type} (f : X → ℕ) : NatPoly X → ℕ
  | .const n => n
  | .var i => f i
  | .add p q => p.eval f+q.eval f
  | .mul p q => p.eval f*q.eval f
def graph {X Y : Type} (p : NatPoly X) (ins : X → Lin Y) (out : Lin Y) : ConeFormula Y :=
  match p with
  | .const n => .equal out (.const (n:ℤ))
  | .var i => .equal out (ins i)
  | .add u v => ex2 fun a b =>
      .conj (u.graph (fun i => old2 (ins i)) a)
        (.conj (v.graph (fun i => old2 (ins i)) b) (.equal (old2 out) (a.add b)))
  | .mul u v => ex2 fun a b =>
      .conj (u.graph (fun i => old2 (ins i)) a)
        (.conj (v.graph (fun i => old2 (ins i)) b) (mulFormula a b (old2 out)))
set_option maxHeartbeats 2400000 in
theorem graph_iff {X : Type} (p : NatPoly X) (f : X → ℕ) :
    ∀ {Y : Type} (eta : Y → ℤ) (ins : X → Lin Y) (out : Lin Y),
      (∀ i, (ins i).eval eta=(f i:ℤ)) →
      (ConeFormula.Holds eta (p.graph ins out) ↔ out.eval eta=(p.eval f:ℤ)) := by
  induction p with
  | const n =>
    intro Y eta ins out hf
    rfl
  | var i =>
    intro Y eta ins out hf
    change (out.eval eta=(ins i).eval eta) ↔ out.eval eta=(f i:ℤ)
    rw [hf]
  | add u v iu iv =>
    intro Y eta ins out hf
    have hu (a b : ℤ) := iu (env1 (env1 eta a) b)
      (fun i => old2 (ins i)) (.var (some none)) (fun i => (old2sem eta a b _).trans (hf i))
    have hv (a b : ℤ) := iv (env1 (env1 eta a) b)
      (fun i => old2 (ins i)) (.var none) (fun i => (old2sem eta a b _).trans (hf i))
    simp only [graph,ex2sem,ConeFormula.Holds,hu,hv,Lin.eval,env1some,env1none,
      old2sem,eval,Nat.cast_add]
    constructor
    · rintro ⟨a,b,rfl,rfl,he⟩
      exact he
    · intro he
      exact ⟨_,_,rfl,rfl,he⟩
  | mul u v iu iv =>
    intro Y eta ins out hf
    have hu (a b : ℤ) := iu (env1 (env1 eta a) b)
      (fun i => old2 (ins i)) (.var (some none)) (fun i => (old2sem eta a b _).trans (hf i))
    have hv (a b : ℤ) := iv (env1 (env1 eta a) b)
      (fun i => old2 (ins i)) (.var none) (fun i => (old2sem eta a b _).trans (hf i))
    simp only [graph,ex2sem,ConeFormula.Holds,hu,hv,holds_mulFormula,Lin.eval,env1some,env1none,
      old2sem,eval,Nat.cast_mul]
    constructor
    · rintro ⟨a,b,rfl,rfl,_,_,he⟩
      exact he
    · intro he
      exact ⟨_,_,rfl,rfl,by positivity,by positivity,he⟩
end NatPoly
private def nonnegativeOn {X : Type} : List X → ConeFormula X
  | [] => .equal (.const 0) (.const 0)
  | i::is => .conj (.le (.const 0) (.var i)) (nonnegativeOn is)
set_option maxHeartbeats 2400000 in
private theorem holds_nonnegativeOn {X : Type} (eta : X → ℤ) (is : List X) :
    ConeFormula.Holds eta (nonnegativeOn is) ↔ ∀ i∈is, 0 ≤ eta i := by
  induction is with
  | nil => simp [nonnegativeOn,ConeFormula.Holds,Lin.eval]
  | cons j js ih => simp [nonnegativeOn,ConeFormula.Holds,Lin.eval,ih]
def compileNatEquation {n : ℕ} (p q : NatPoly (Fin n)) : ConeFormula (Fin n) :=
  .conj (nonnegativeOn (List.finRange n)) (.existsInt
    (.conj (p.graph (fun i => .var (some i)) (.var none))
      (q.graph (fun i => .var (some i)) (.var none))))
set_option maxHeartbeats 2400000 in
theorem compileNatEquation_iff {n : ℕ} (p q : NatPoly (Fin n)) :
    (∃ eta : Fin n → ℤ, ConeFormula.Holds eta (compileNatEquation p q)) ↔
      ∃ f : Fin n → ℕ, p.eval f=q.eval f := by
  constructor
  · rintro ⟨eta,h⟩
    change ConeFormula.Holds eta (nonnegativeOn (List.finRange n)) ∧ _ at h
    obtain ⟨hg,v,hp,hq⟩ := h
    have nn (i : Fin n) : 0 ≤ eta i :=
      ((holds_nonnegativeOn _ _).mp hg) i (by simp)
    let f := fun i : Fin n => (eta i).toNat
    have env (i : Fin n) : (Lin.var (some i)).eval (env1 eta v)=(f i:ℤ) := by
      change eta i=↑(eta i).toNat
      exact (Int.toNat_of_nonneg (nn i)).symm
    have ep := (p.graph_iff f (env1 eta v) _ (.var none) env).mp hp
    have eq := (q.graph_iff f (env1 eta v) _ (.var none) env).mp hq
    change v=(p.eval f:ℤ) at ep
    change v=(q.eval f:ℤ) at eq
    exact ⟨f,by omega⟩
  · rintro ⟨f,h⟩
    let eta := fun i : Fin n => (f i:ℤ)
    let v : ℤ := (p.eval f:ℤ)
    refine ⟨eta,(holds_nonnegativeOn _ _).mpr (fun _ _ => by dsimp [eta]; positivity),v,?_,?_⟩
    · exact (p.graph_iff f (env1 eta v) _ (.var none) (fun _ => rfl)).mpr rfl
    · apply (q.graph_iff f (env1 eta v) _ (.var none) (fun _ => rfl)).mpr
      change (p.eval f:ℤ)=(q.eval f:ℤ)
      rw [h]
set_option maxHeartbeats 2400000 in
theorem holds_compileNatEquation {n : ℕ} (p q : NatPoly (Fin n)) (eta : Fin n → ℤ) :
    ConeFormula.Holds eta (compileNatEquation p q) ↔
      (∀ i, 0 ≤ eta i) ∧ p.eval (fun i => (eta i).toNat)=q.eval (fun i => (eta i).toNat) := by
  let f := fun i : Fin n => (eta i).toNat
  have reads (v : ℤ) (nn : ∀ i, 0 ≤ eta i) (i : Fin n) :
      (Lin.var (some i)).eval (env1 eta v)=(f i:ℤ) := (Int.toNat_of_nonneg (nn i)).symm
  constructor
  · rintro ⟨hg,v,hp,hq⟩
    have nn (i : Fin n) : 0 ≤ eta i := ((holds_nonnegativeOn _ _).mp hg) i (by simp)
    have a := (p.graph_iff f (env1 eta v) _ (.var none) (reads v nn)).mp hp
    have b := (q.graph_iff f (env1 eta v) _ (.var none) (reads v nn)).mp hq
    change v=(p.eval f:ℤ) at a
    change v=(q.eval f:ℤ) at b
    exact ⟨nn,by change p.eval f=q.eval f; omega⟩
  · rintro ⟨nn,h⟩
    let v : ℤ := (p.eval f:ℤ)
    refine ⟨(holds_nonnegativeOn _ _).mpr (fun i _ => nn i),v,?_,?_⟩
    · exact (p.graph_iff f (env1 eta v) _ (.var none) (reads v nn)).mpr rfl
    · apply (q.graph_iff f (env1 eta v) _ (.var none) (reads v nn)).mpr
      change (p.eval f:ℤ)=(q.eval f:ℤ)
      exact_mod_cast h
end LengthUD
end

-- LengthUD.EqualityOnly
section
namespace LengthUD
namespace EqualityOnly
def RowsHold {X : Type} (rs : List (Lin X)) (eta : X → ℤ) : Prop :=
  ∀ e ∈ rs, e.eval eta = 0
@[simp] theorem rows_append {X : Type} (a b : List (Lin X)) (eta : X → ℤ) :
    RowsHold (a++b) eta ↔ RowsHold a eta ∧ RowsHold b eta := by
  simp only [RowsHold,List.mem_append];aesop
@[simp] theorem rows_rename {X Y : Type} (rs : List (Lin X)) (f : X → Y) (eta : Y → ℤ) :
    RowsHold (rs.map (Lin.rename f)) eta ↔ RowsHold rs (eta ∘ f) := by
  simp [RowsHold]
@[simp] theorem rows_subst {X Y : Type} (rs : List (Lin X)) (f : X → Lin Y) (eta : Y → ℤ) :
    RowsHold (rs.map (Lin.subst f)) eta ↔ RowsHold rs (fun i => (f i).eval eta) := by
  simp [RowsHold]
structure Pack (X : Type) where
  A : Type
  deq : DecidableEq A
  names : List A
  nodup : names.Nodup
  covers : ∀ a : A, a ∈ names
  rows : List (Lin (X ⊕ A))
namespace Pack
def env {X A : Type} (eta : X → ℤ) (u : A → ℕ) := Sum.elim eta (fun i => (u i : ℤ))
def Sat {X : Type} (p : Pack X) (eta : X → ℤ) := ∃ u : p.A → ℕ, RowsHold p.rows (env eta u)
def sub {X : Type} (a b : Lin X) := a.add (.scale (-1) b)
def equal {X : Type} (a b : Lin X) : Pack X where
  A := Empty
  deq := inferInstance
  names := []
  nodup := .nil
  covers := by intro v;exact v.elim
  rows := [(sub a b).rename Sum.inl]
def le {X : Type} (a b : Lin X) : Pack X where
  A := Unit
  deq := inferInstance
  names := [()]
  nodup := by simp
  covers := by intro i;cases i;simp
  rows := [((sub a b).rename Sum.inl).add (.var (.inr ()))]
@[simp] theorem equal_sat {X : Type} (a b : Lin X) (eta : X → ℤ) :
    (equal a b).Sat eta ↔ a.eval eta=b.eval eta := by
  change (∃ u : Empty → ℕ, RowsHold _ (env eta u)) ↔ _
  have eval_u (u : Empty → ℕ) : (env eta u) ∘ Sum.inl=eta := rfl
  simp only [equal,RowsHold,List.forall_mem_singleton,Lin.eval_rename,eval_u,sub,Lin.eval]
  constructor
  · rintro ⟨_,h⟩;omega
  · intro h;exact ⟨Empty.elim,by omega⟩
@[simp] theorem le_sat {X : Type} (a b : Lin X) (eta : X → ℤ) :
    (le a b).Sat eta ↔ a.eval eta ≤ b.eval eta := by
  change (∃ u : Unit → ℕ, RowsHold _ (env eta u)) ↔ _
  have eval_u (u : Unit → ℕ) : (env eta u) ∘ Sum.inl=eta := rfl
  simp only [le,RowsHold,List.forall_mem_singleton,Lin.eval,Lin.eval_rename,eval_u,sub]
  constructor
  · rintro ⟨u,h⟩; change a.eval eta + -1*b.eval eta + (u () : ℤ)=0 at h;omega
  · intro h
    refine ⟨fun _ => (b.eval eta-a.eval eta).toNat,?_⟩
    change a.eval eta + -1*b.eval eta + ((b.eval eta-a.eval eta).toNat : ℤ)=0
    omega
def combine {X : Type} (p q : Pack X) : Pack X where
  A := p.A ⊕ q.A
  deq := by letI := p.deq; letI := q.deq;infer_instance
  names := p.names.map Sum.inl ++ q.names.map Sum.inr
  nodup := Assembly.sum_nodup _ _ p.nodup q.nodup
  covers := by
    intro a; cases a with
    | inl i => exact List.mem_append_left _ (List.mem_map_of_mem (p.covers i))
    | inr i => exact List.mem_append_right _ (List.mem_map_of_mem (q.covers i))
  rows := p.rows.map (Lin.rename (Sum.map id Sum.inl)) ++ q.rows.map (Lin.rename (Sum.map id Sum.inr))
theorem combine_ok {X : Type} (p q : Pack X) (eta : X → ℤ) :
    (combine p q).Sat eta ↔ p.Sat eta ∧ q.Sat eta := by
  have l (u : p.A ⊕ q.A → ℕ) : env eta u ∘ Sum.map id Sum.inl = env eta (u ∘ Sum.inl) := by
    funext v;cases v <;> rfl
  have r (u : p.A ⊕ q.A → ℕ) : env eta u ∘ Sum.map id Sum.inr = env eta (u ∘ Sum.inr) := by
    funext v;cases v <;> rfl
  simp only [Sat,combine,rows_append,rows_rename,l,r]
  constructor
  · rintro ⟨u,h,k⟩;exact ⟨⟨_,h⟩,⟨_,k⟩⟩
  · rintro ⟨⟨u,h⟩,⟨w,k⟩⟩;exact ⟨Sum.elim u w,h,k⟩
def signedSub {X A : Type} : Option X ⊕ A → Lin (X ⊕ (A ⊕ Bool))
  | .inl none => sub (.var (.inr (.inr false))) (.var (.inr (.inr true)))
  | .inl (some i) => .var (.inl i)
  | .inr a => .var (.inr (.inl a))
def bind {X : Type} (p : Pack (Option X)) : Pack X where
  A := p.A ⊕ Bool
  deq := by letI := p.deq;infer_instance
  names := p.names.map Sum.inl ++ [false,true].map Sum.inr
  nodup := Assembly.sum_nodup _ _ p.nodup (by decide)
  covers := by
    intro a;cases a with
    | inl i => exact List.mem_append_left _ (List.mem_map_of_mem (p.covers i))
    | inr b => cases b <;> simp
  rows := p.rows.map (Lin.subst signedSub)
theorem bind_ok {X : Type} (p : Pack (Option X)) (eta : X → ℤ) :
    (bind p).Sat eta ↔ ∃ k : ℤ, p.Sat (Option.elim · k eta) := by
  have collapse (w : p.A ⊕ Bool → ℕ) :
      (fun i => (signedSub i).eval (env eta w)) =
       env (Option.elim · ((w (.inr false):ℤ)-w (.inr true)) eta) (w ∘ Sum.inl) := by
    funext i
    cases i with
    | inr a => rfl
    | inl x =>
      cases x with
      | some i => rfl
      | none => simp [signedSub,sub,Lin.eval,env,sub_eq_add_neg]
  simp only [Sat,bind,rows_subst,collapse]
  constructor
  · rintro ⟨w,h⟩;exact ⟨_,_,h⟩
  · rintro ⟨k,u,h⟩
    let w : p.A ⊕ Bool → ℕ := Sum.elim u (fun b => if b then (-k).toNat else k.toNat)
    have value : (w (.inr false):ℤ)-w (.inr true)=k := by dsimp [w];omega
    exact ⟨w,by rw [value];exact h⟩
def lower {X : Type} : Presburger X → Pack X
  | .equal a b => equal a b
  | .le a b => le a b
  | .conj p q => combine (lower p) (lower q)
  | .existsInt p => bind (lower p)
theorem lower_correct {X : Type} (p : Presburger X) (eta : X → ℤ) :
    (lower p).Sat eta ↔ p.Holds eta := by
  induction p with
  | equal a b => exact equal_sat _ _ _
  | le a b => exact le_sat _ _ _
  | conj p q hp hq => simp only [lower,combine_ok,Presburger.Holds,hp,hq]
  | existsInt p hp => simp only [lower,bind_ok,Presburger.Holds,hp]
end Pack
end EqualityOnly
end LengthUD
namespace LengthUD.EqualityOnly
open LengthUD.Assembly
def guardRows {V : Type} : List (Lin V) → Presburger V
  | [] => .equal (.const 0) (.const 0)
  | e::es => .conj (.equal e (.const 0)) (guardRows es)
@[simp] theorem guardRows_iff {V : Type} (rs : List (Lin V)) (eta : V → ℤ) :
    (guardRows rs).Holds eta ↔ RowsHold rs eta := by
  induction rs with
  | nil => simp [guardRows,RowsHold,Presburger.Holds,Lin.eval]
  | cons e es ih => simp [guardRows,RowsHold,Presburger.Holds,Lin.eval,ih]
def readouts {V A : Type} (names : List A) : List (Token (V ⊕ A)) :=
  names.map (fun i => .var (.inr i))
@[simp] theorem vars_readouts {V A : Type} (names : List A) :
    wordVars (readouts (V:=V) names)=names.map Sum.inr := by
  induction names with
  | nil => rfl
  | cons h t ih => simp_all [readouts,wordVars]
abbrev withReadouts (m : Model Empty) (p : Pack m.V) : Model Empty where
  V := m.V ⊕ p.A
  decEq := by letI := m.decEq;letI := p.deq;infer_instance
  lhs := rename Sum.inl m.lhs ++ readouts p.names
  rhs := rename Sum.inl m.rhs ++ readouts p.names
  guard := (guardRows p.rows).rename Sum.inr
  perm := (m.perm.map _).append (List.Perm.refl _)
  nodup := by rw [wordVars_append,wordVars_rename,vars_readouts]; exact sum_nodup _ _ m.nodup p.nodup
  covers := by
    intro x;rw [wordVars_append,wordVars_rename,vars_readouts]
    cases x with
    | inl i => exact List.mem_append_left _ (List.mem_map_of_mem (m.covers i))
    | inr i => exact List.mem_append_right _ (List.mem_map_of_mem (p.covers i))
theorem word_readouts_sat (m : Model Empty) (p : Pack m.V) :
    (withReadouts m p).Sat Empty.elim ↔
    ∃ rho : m.V → Word, evalWord rho m.lhs=evalWord rho m.rhs ∧
      p.Sat (fun i => (rho i).length) := by
  have val (s : m.V ⊕ p.A → Word) :
      (withReadouts m p).valuation Empty.elim s ∘ Sum.inr =
      Pack.env (fun i => (s (.inl i)).length) (fun i => (s (.inr i)).length) := by
    funext z;cases z <;> rfl
  constructor
  · rintro ⟨s,he,hg⟩
    refine ⟨s ∘ Sum.inl,?_,fun i => (s (.inr i)).length,?_⟩
    · change evalWord s (rename Sum.inl m.lhs ++ readouts p.names) =
          evalWord s (rename Sum.inl m.rhs ++ readouts p.names) at he
      simp only [eval_append,eval_rename,List.append_cancel_right_eq] at he
      exact he
    · change ((guardRows p.rows).rename Sum.inr).Holds _ at hg
      exact (guardRows_iff _ _).mp (val s ▸ (Presburger.holds_rename _ _ _).mp hg)
  · rintro ⟨rho,he,u,hu⟩
    let s : m.V ⊕ p.A → Word := Sum.elim rho (fun a => List.replicate (u a) false)
    refine ⟨s,?_,?_⟩
    · simpa [withReadouts,eval_append,eval_rename,s,Function.comp_def] using he
    · change ((guardRows p.rows).rename Sum.inr).Holds _
      rw [Presburger.holds_rename,val,guardRows_iff]
      simpa [s] using hu
def stripPorts (m : Model Empty) : Presburger m.V := m.guard.rename (Sum.elim Empty.elim id)
theorem stripPorts_iff (m : Model Empty) (rho : m.V → Word) :
    (stripPorts m).Holds (fun i => (rho i).length) ↔ m.guard.Holds (m.valuation Empty.elim rho) := by
  rw [stripPorts,Presburger.holds_rename]
  have e : (fun i => ((rho i).length:ℤ)) ∘ Sum.elim Empty.elim id=m.valuation Empty.elim rho := by
    funext v;cases v with
    | inl x => exact x.elim
    | inr i => rfl
  rw [e]
def normalize (m : Model Empty) := withReadouts m (Pack.lower (stripPorts m))
theorem normalize_sat (m : Model Empty) : (normalize m).Sat Empty.elim ↔ m.Sat Empty.elim := by
  rw [normalize,word_readouts_sat]
  simp only [Pack.lower_correct,stripPorts_iff,Model.Sat,Model.Realizes]
structure Row where
  terms : List (ℤ × ℕ)
  rhs : ℤ
  deriving Repr
def dot (eta : ℕ → ℤ) : List (ℤ × ℕ) → ℤ
  | [] => 0
  | (k,i)::ts => k*eta i + dot eta ts
theorem dot_append (eta : ℕ → ℤ) (as bs : List (ℤ × ℕ)) :
    dot eta (as++bs)=dot eta as+dot eta bs := by
  induction as with
  | nil => simp [dot]
  | cons a t ih => cases a; simp only [List.cons_append,dot,ih];ring
def flatten {X : Type} (name : X → ℕ) (k : ℤ) : Lin X → Row
  | .const z => ⟨[], -(k*z)⟩
  | .var x => ⟨[(k,name x)],0⟩
  | .add a b =>
    let l:=flatten name k a
    let r:=flatten name k b
    ⟨l.terms++r.terms,l.rhs+r.rhs⟩
  | .scale h a => flatten name (k*h) a
theorem flatten_eval {X : Type} (name : X → ℕ) (e : Lin X) (eta : ℕ → ℤ) (k : ℤ) :
    dot eta (flatten name k e).terms-(flatten name k e).rhs = k*e.eval (eta ∘ name) := by
  induction e generalizing k with
  | const z => simp [flatten,dot,Lin.eval]
  | var x => simp [flatten,dot,Lin.eval]
  | add a b ha hb =>
    simp only [flatten,Lin.eval,dot_append]
    have h := ha k; have j := hb k
    linarith only [h,j]
  | scale h a ih => simp only [flatten,Lin.eval,ih];ring
theorem flatten_names {X : Type} (name : X → ℕ) (e : Lin X) (k : ℤ) (t : ℤ × ℕ)
    (h : t ∈ (flatten name k e).terms) : ∃ x, t.2=name x := by
  induction e generalizing k with
  | const z => simp [flatten] at h
  | var x => simp only [flatten,List.mem_singleton] at h;exact ⟨x,by subst t;rfl⟩
  | add a b ha hb =>
    change t ∈ (flatten name k a).terms++(flatten name k b).terms at h
    rcases List.mem_append.mp h with h|h
    · exact ha k h
    · exact hb k h
  | scale c a ih => exact ih (k*c) h
structure Equation where
  lhs : List (Token ℕ)
  rhs : List (Token ℕ)
  rows : List Row
namespace Equation
def Holds (t : Equation) (rho : ℕ → Word) : Prop :=
  evalWord rho t.lhs=evalWord rho t.rhs ∧ ∀ r∈t.rows, dot (fun i => (rho i).length) r.terms=r.rhs
def Sat (t : Equation) : Prop := ∃ ws : List Word, t.Holds (Target.finiteAssignment ws)
def Strict (t : Equation) : Prop :=
  (wordVars t.lhs).Nodup ∧ (wordVars t.rhs).Nodup ∧ (wordVars t.lhs).Perm (wordVars t.rhs) ∧
  ∀ r∈t.rows, ∀ u∈r.terms, u.2 ∈ wordVars t.lhs
def encode (m : Model Empty) : Equation :=
  let p:=Pack.lower (stripPorts m)
  let n:=withReadouts m p
  ⟨rename n.name n.lhs, rename n.name n.rhs, p.rows.map (flatten n.name 1)⟩
theorem encode_strict (m : Model Empty) : (encode m).Strict := by
  let p:=Pack.lower (stripPorts m)
  let n:=withReadouts m p
  obtain ⟨hl,hr,hperm⟩ := Target.encode_strict n
  refine ⟨hl,hr,hperm,?_⟩
  change ∀ r∈p.rows.map (flatten n.name 1), ∀ u∈r.terms, u.2 ∈ wordVars (rename n.name n.lhs)
  intro r h u hu
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨x,hx⟩ := flatten_names _ _ _ _ hu
  rw [wordVars_rename,hx];exact List.mem_map_of_mem (n.covers x)
theorem holds_rows (m : Model Empty) (rho : ℕ → Word) :
    (encode m).Holds rho ↔
    evalWord rho (Target.encode (normalize m)).lhs=evalWord rho (Target.encode (normalize m)).rhs ∧
    (Target.encode (normalize m)).guard.Holds (fun i => (rho i).length) := by
  let p:=Pack.lower (stripPorts m)
  let n:=withReadouts m p
  apply and_congr_right
  intro _
  change (∀ r∈p.rows.map (flatten n.name 1), dot (fun i => (rho i).length) r.terms=r.rhs) ↔
    (RawPA.encode (Sum.elim Empty.elim n.name) ((guardRows p.rows).rename Sum.inr)).Holds _
  rw [RawPA.encode_correct,Presburger.holds_rename,guardRows_iff]
  simp only [List.forall_mem_map,RowsHold]
  apply forall_congr';intro e
  apply forall_congr';intro _
  have h := flatten_eval n.name e (fun i => (rho i).length) 1
  change _ ↔ e.eval ((fun i => ((rho i).length:ℤ)) ∘ n.name)=0
  omega
theorem encode_exact (m : Model Empty) : (encode m).Sat ↔ m.Sat Empty.elim := by
  rw [← normalize_sat m, ← Target.encode_sat, Target.encoded_finite_witness]
  unfold Sat
  apply exists_congr; intro ws
  exact holds_rows m _
end Equation
def polynomialEquation {n : ℕ} (p q : NatPoly (Fin n)) : Equation :=
  Equation.encode (Model.closeFin n (compile (compileNatEquation p q)))
theorem polynomialEquation_strict {n : ℕ} (p q : NatPoly (Fin n)) :
    (polynomialEquation p q).Strict := Equation.encode_strict _
theorem polynomialEquation_exact {n : ℕ} (p q : NatPoly (Fin n)) :
    (polynomialEquation p q).Sat ↔ ∃ f : Fin n → ℕ, p.eval f=q.eval f := by
  rw [polynomialEquation,Equation.encode_exact,Model.closeFin_sat]
  simp only [compile_correct]
  exact compileNatEquation_iff p q
end LengthUD.EqualityOnly
end

-- H10Rows
section
namespace LengthUD.H10Bridge.Rows
open Assembly EqualityOnly
def marked (t : Equation) (j k : ℕ) : Prop :=
  ∃ ws : List Word, (Target.finiteAssignment ws j).length=k ∧ t.Holds (Target.finiteAssignment ws)
private theorem normMarked (m : Model Empty) (i : m.V) (k : ℕ) :
    (∃ s : (normalize m).V → Word, (s (Sum.inl i)).length=k ∧ (normalize m).Realizes Empty.elim s) ↔
    ∃ rho : m.V → Word, (rho i).length=k ∧ m.Realizes Empty.elim rho := by
  let p := Pack.lower (stripPorts m)
  change (∃s : m.V ⊕ p.A → Word, (s (Sum.inl i)).length=k ∧
    (withReadouts m p).Realizes Empty.elim s) ↔ _
  have val (s : m.V ⊕ p.A → Word) :
      (withReadouts m p).valuation Empty.elim s ∘ Sum.inr =
      Pack.env (fun i => (s (.inl i)).length) (fun i => (s (.inr i)).length) := by
    funext z
    cases z <;> rfl
  constructor
  · rintro ⟨s,hl,he,hg⟩
    refine ⟨s ∘ Sum.inl,hl,?_,?_⟩
    · change evalWord s (rename Sum.inl m.lhs ++ readouts p.names) =
          evalWord s (rename Sum.inl m.rhs ++ readouts p.names) at he
      simpa only [eval_append,eval_rename,List.append_cancel_right_eq] using he
    · change ((guardRows p.rows).rename Sum.inr).Holds _ at hg
      have hr := (guardRows_iff _ _).mp (val s ▸ (Presburger.holds_rename _ _ _).mp hg)
      have hs : p.Sat (fun j => (s (.inl j)).length) := ⟨fun j => (s (.inr j)).length,hr⟩
      apply (stripPorts_iff _ _).mp
      exact (Pack.lower_correct _ _).mp hs
  · rintro ⟨rho,hl,he,hg⟩
    have hh := (stripPorts_iff _ _).mpr hg
    obtain ⟨u,hu⟩ := (Pack.lower_correct _ _).mpr hh
    let s : m.V ⊕ p.A → Word := Sum.elim rho (fun a => List.replicate (u a) false)
    refine ⟨s,hl,?_,?_⟩
    · simpa [withReadouts,eval_append,eval_rename,s,Function.comp_def] using he
    · change ((guardRows p.rows).rename Sum.inr).Holds ((withReadouts m p).valuation Empty.elim s)
      rw [Presburger.holds_rename,val,guardRows_iff]
      simpa [s] using hu
private theorem sourcePoint (n : Model Empty) (rho : ℕ → Word) :
    (evalWord rho (Target.encode n).lhs=evalWord rho (Target.encode n).rhs ∧
     (Target.encode n).guard.Holds (fun j => (rho j).length)) ↔
      n.Realizes Empty.elim (rho ∘ n.name) := by
  have he : (fun j => ((rho j).length:ℤ)) ∘ Sum.elim Empty.elim n.name=
      n.valuation Empty.elim (rho ∘ n.name) := by
    funext z
    cases z with
    | inl p => exact p.elim
    | inr _ => rfl
  simp only [Target.encode,Model.Realizes,eval_rename,RawPA.encode_correct,he]
private theorem rawMarked (n : Model Empty) (v : n.V) (k : ℕ) :
    markedSolvable (Target.encode n) (n.name v) k ↔
      ∃ rho : n.V → Word, (rho v).length=k ∧ n.Realizes Empty.elim rho := by
  constructor
  · rintro ⟨rho,hl,hm⟩
    exact ⟨rho ∘ n.name,hl,(sourcePoint n _).mp hm⟩
  · rintro ⟨rho,hl,hm⟩
    refine ⟨n.extend rho,?_,(sourcePoint n _).mpr ?_⟩
    · exact (congrArg List.length (congrFun (n.extend_name rho) v)).trans hl
    · simpa only [n.extend_name] using hm
end LengthUD.H10Bridge.Rows
end

namespace LengthUD.H10Bridge.Rows

open Assembly EqualityOnly

/-- Keep a finite support and split a signed polynomial into a difference
of natural polynomials, for any indexing of that support. -/
private theorem splitPoly {α : Type} {p : (α → ℕ) → ℤ} (hp : IsPoly p) :
    ∃ S : Finset α, ∀ (n : ℕ) (c : α → Fin n), ∃ a b : NatPoly (Fin n),
      ∀ (f : α → ℕ) (g : Fin n → ℕ), (∀ i ∈ S, f i = g (c i)) →
      p f = (a.eval g : ℤ) - b.eval g := by
  classical
  induction hp with
  | proj i =>
    refine ⟨{i}, fun n c => ⟨.var (c i), .const 0, ?_⟩⟩
    intro f g h
    simp [NatPoly.eval, h i (by simp)]
  | const z =>
    refine ⟨∅, fun n c => ⟨.const z.toNat, .const (-z).toNat, ?_⟩⟩
    intro f g _
    simp only [NatPoly.eval]
    omega
  | sub _ _ ih ik =>
    obtain ⟨S, hs⟩ := ih
    obtain ⟨T, ht⟩ := ik
    refine ⟨S ∪ T, fun n c => ?_⟩
    obtain ⟨a,b,h⟩ := hs n c
    obtain ⟨d,e,k⟩ := ht n c
    refine ⟨.add a e, .add b d, fun f g u => ?_⟩
    dsimp only
    rw [h f g (fun i hi => u i (Finset.mem_union_left _ hi)),
      k f g (fun i hi => u i (Finset.mem_union_right _ hi))]
    simp only [NatPoly.eval, Nat.cast_add]
    ring
  | mul _ _ ih ik =>
    obtain ⟨S, hs⟩ := ih
    obtain ⟨T, ht⟩ := ik
    refine ⟨S ∪ T, fun n c => ?_⟩
    obtain ⟨a,b,h⟩ := hs n c
    obtain ⟨d,e,k⟩ := ht n c
    refine ⟨.add (.mul a d) (.mul b e), .add (.mul a e) (.mul b d), fun f g u => ?_⟩
    dsimp only
    rw [h f g (fun i hi => u i (Finset.mem_union_left _ hi)),
      k f g (fun i hi => u i (Finset.mem_union_right _ hi))]
    simp only [NatPoly.eval, Nat.cast_add, Nat.cast_mul]
    ring

theorem finiteEquation {R : ℕ → Prop} (hd : Dioph {v : Fin 1 → ℕ | R (v 0)}) :
    ∃ (n : ℕ) (i : Fin n) (a b : NatPoly (Fin n)),
      ∀ e, R e ↔ ∃ g : Fin n → ℕ, g i = e ∧ a.eval g = b.eval g := by
  classical
  obtain ⟨β,p,hp⟩ := hd
  obtain ⟨S,hS⟩ := splitPoly p.isPoly
  let j : Fin 1 ⊕ β := .inl 0
  let T := insert j S
  let d := Fintype.equivFin ↥T
  let c := fun x => if hx : x ∈ T then d ⟨x,hx⟩ else d ⟨j,Finset.mem_insert_self ..⟩
  obtain ⟨a,b,h⟩ := hS _ c
  refine ⟨_, c j, a, b, fun e => ?_⟩
  have he : R e ↔ ∃ t, p (Sum.elim (fun _ => e) t) = 0 := hp (fun _ => e)
  rw [he]
  constructor
  · rintro ⟨t,ht⟩
    let f := Sum.elim (fun _ : Fin 1 => e) t
    let g := fun i => f (d.symm i).val
    have agree (x) (hx : x ∈ T) : f x = g (c x) := by simp [g,c,hx]
    refine ⟨g,(agree j (Finset.mem_insert_self ..)).symm,?_⟩
    have hfg := h f g (fun i hi => agree i (Finset.mem_insert_of_mem hi))
    change p f = 0 at ht
    rw [hfg] at ht
    omega
  · rintro ⟨g,hg,hab⟩
    let t := fun x => g (c (.inr x))
    refine ⟨t,?_⟩
    have agree (x) (_ : x ∈ S) : Sum.elim (fun _ => e) t x = g (c x) := by
      cases x with
      | inl i => have hi : i = 0 := Subsingleton.elim _ _; subst i; exact hg.symm
      | inr => rfl
    rw [h _ g agree, hab, sub_self]

def sectionAt (q : Equation) (j e : ℕ) :=
  ∃ rho : ℕ → Word, (rho j).length = e ∧ q.Holds rho

private theorem encodeSection (m : Model Empty) (v : m.V) (e : ℕ) :
    sectionAt (Equation.encode m) ((normalize m).name (.inl v)) e ↔
      markedSolvable (Target.encode m) (m.name v) e := by
  rw [rawMarked, ← normMarked]
  apply Iff.trans _ (rawMarked (normalize m) (.inl v) e)
  unfold sectionAt markedSolvable
  exact exists_congr fun rho => and_congr_right fun _ => Equation.holds_rows m rho

theorem realizeSection {R : ℕ → Prop} (hd : Dioph {v : Fin 1 → ℕ | R (v 0)}) :
    ∃ (q : Equation) (j : ℕ), q.Strict ∧ ∀ e, R e ↔ sectionAt q j e := by
  obtain ⟨n,i,a,b,hab⟩ := finiteEquation hd
  let F := compileNatEquation a b
  let m := compile F
  let t := materialize m
  let v : t.V := .inl i
  refine ⟨Equation.encode t,(normalize t).name (.inl v), Equation.encode_strict t, fun e => ?_⟩
  rw [hab e, encodeSection]
  apply Iff.trans _ (materializedMarked m i e).symm
  constructor
  · rintro ⟨g,he,h⟩
    let eta := fun x => (g x : ℤ)
    have nn : ∀ x, 0 ≤ eta x := fun _ => Int.natCast_nonneg _
    refine ⟨eta,congrArg Nat.cast he,nn,(compile_correct F eta).mpr ?_⟩
    exact (holds_compileNatEquation _ _ _).mpr ⟨nn, by simpa [eta] using h⟩
  · rintro ⟨eta,he,_,hs⟩
    have h := (holds_compileNatEquation a b eta).mp ((compile_correct F eta).mp hs)
    exact ⟨fun x => (eta x).toNat,by simp [he], h.2⟩

end LengthUD.H10Bridge.Rows

namespace LengthUD.BinaryRows

open OMA.S_quadratic_word_equation_length_equalities_decidable
open Assembly EqualityOnly H10Bridge.Rows

abbrev Sym := Bool ⊕ ℕ
abbrev W := List Sym
abbrev Edges := List (ℕ × ℕ)
abbrev Input := W × W × Edges
abbrev Env := ℕ → Word

def Respects (s : Env) (es : Edges) :=
  ∀ e ∈ es, (s e.1).length = (s e.2).length

@[simp] theorem respects_append (s : Env) (es fs : Edges) :
    Respects s (es ++ fs) ↔ Respects s es ∧ Respects s fs := by
  unfold Respects
  exact List.forall_mem_append

@[simp] theorem eval_cat (s : Env) (u v : W) :
    subst s (u ++ v) = subst s u ++ subst s v := by simp [subst]

def sep {α : Type} (a b : α) (u v : List α) :=
  (u ++ a :: v) ++ (u ++ b :: v)

private theorem markers (u v : Word) (x y : Word)
    (h : u ++ false :: x = v ++ false :: y)
    (k : u ++ true :: x = v ++ true :: y) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp_all
    | cons b v =>
      obtain ⟨rfl,h'⟩ := List.cons.inj h
      exact congrArg (List.cons a) (ih v h' (List.cons.inj k).2)

private theorem separate (u v w z x y : Word)
    (hu : u.length = z.length) (hv : v.length = w.length)
    (he : sep false true u v ++ x = sep false true w z ++ y) :
    u.length = v.length ∧ x = y := by
  obtain ⟨h,h'⟩ := List.append_inj he (by simp [sep]; omega)
  obtain ⟨h0,h1⟩ := List.append_inj h (by simp; omega)
  rw [markers u w v z h0 h1]
  exact ⟨hv.symm,h'⟩

def test (u v w : W) : W := sep (.inl false) (.inl true) u v ++ w

theorem eval_test (s : Env) (u v l : W) :
    subst s (test u v l) =
      sep false true (subst s u) (subst s v) ++ subst s l := by
  simp [test,sep,subst]

@[local simp] private theorem beqLetter (a : Bool) (x : ℕ) :
    ((Sum.inl a : Sym) == Sum.inr x) = false := by rfl

@[local simp] private theorem beqVariable (a b : ℕ) :
    ((Sum.inr a : Sym) == Sum.inr b) = (a == b) := by
  rfl

def occ (x : ℕ) (w : W) := w.count (.inr x)

@[simp] theorem occ_cat (x : ℕ) (u v : W) :
    occ x (u ++ v) = occ x u + occ x v := by simp [occ]

private theorem occ_test (x : ℕ) (u v l : W) :
    occ x (test u v l) = 2 * (occ x u + occ x v) + occ x l := by
  simp [occ,test,sep,List.count_cons]
  omega

def zeros (k : ℕ) : W := List.replicate k (.inl false)

@[simp] theorem occ_zeros (x k : ℕ) : occ x (zeros k) = 0 := by
  induction k with
  | zero => rfl
  | succ k h => simpa [zeros,List.replicate_succ,occ,List.count_cons] using h

@[simp] theorem eval_zeros (s : Env) (k : ℕ) :
    subst s (zeros k) = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k h => simpa [zeros,List.replicate_succ,subst] using h

/-- Column zero contains the original variables. Each other column
is used once, for a copy that is constrained only in length. -/
def core (s : Env) : Env := fun x => s (Nat.pair 0 x)

def fill (rho : Env) : Env := fun x =>
  if x.unpair.1 = 0 then rho x.unpair.2 else List.replicate (rho x.unpair.2).length false

@[simp] theorem core_fill (rho : Env) : core (fill rho) = rho := by
  funext x
  simp [core,fill]

@[simp] theorem fill_copy (rho : Env) (i x : ℕ) :
    fill rho (Nat.pair (i+1) x) = List.replicate (rho x).length false := by simp [fill]

def original : List (Token ℕ) → W
  | [] => []
  | .letter b :: t => .inl b :: original t
  | .var x :: t => .inr (Nat.pair 0 x) :: original t

@[simp] theorem eval_orig (s : Env) (t : List (Token ℕ)) :
    subst s (original t) = evalWord (core s) t := by
  induction t with
  | nil => rfl
  | cons a t h => cases a <;> simp_all [original,subst,evalWord,core]

private theorem occ_orig (i x : ℕ) (t : List (Token ℕ)) :
    occ (Nat.pair i x) (original t) = if i = 0 then (wordVars t).count x else 0 := by
  induction t with
  | nil => simp [original,occ,wordVars]
  | cons a t h =>
    by_cases hi : i = 0
    · subst i
      cases a <;> simp_all [original,occ,wordVars,List.count_cons,beq_iff_eq,Nat.pair_eq_pair]
    · have h0 := Ne.symm hi
      cases a <;> simp_all [original,occ,List.count_cons,beq_iff_eq,Nat.pair_eq_pair]

/-- A string of fresh copies starting at column i+1. -/
def copies : ℕ → List ℕ → W
  | _, [] => []
  | i, x::xs => .inr (Nat.pair (i+1) x) :: copies (i+1) xs

def ties : ℕ → List ℕ → Edges
  | _, [] => []
  | i, x::xs => (Nat.pair (i+1) x,Nat.pair 0 x) :: ties (i+1) xs

def mass (rho : Env) (xs : List ℕ) := (xs.map fun x => (rho x).length).sum

@[simp] theorem mass_cons (rho : Env) (x : ℕ) (xs : List ℕ) :
    mass rho (x::xs) = (rho x).length + mass rho xs := by simp [mass]

private theorem copies_le (k x i : ℕ) (xs : List ℕ) :
    occ (Nat.pair k x) (copies i xs) ≤ if i < k ∧ k ≤ i + xs.length then 1 else 0 := by
  induction xs generalizing i with
  | nil => simp [copies,occ]
  | cons y ys ih =>
    have h := ih (i+1)
    unfold occ at *
    rw [copies,List.count_cons,List.length_cons]
    simp only [beqVariable,beq_iff_eq,Nat.pair_eq_pair]
    split_ifs at h ⊢ <;> omega

private theorem copies_len (s : Env) (i : ℕ) (xs : List ℕ)
    (h : Respects s (ties i xs)) :
    (subst s (copies i xs)).length = mass (core s) xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have he : (s (Nat.pair (i+1) x)).length = (core s x).length :=
      h _ (List.mem_cons_self ..)
    have ht : Respects s (ties (i+1) xs) := fun e m => h e (List.mem_cons_of_mem _ m)
    rw [mass_cons, ← ih _ ht, ← he]
    simp [copies,subst]

private theorem ties_ok (rho : Env) (i : ℕ) (xs : List ℕ) : Respects (fill rho) (ties i xs) := by
  induction xs generalizing i with
  | nil => simp [ties,Respects]
  | cons x xs ih =>
    rw [ties]
    intro e h
    rcases List.mem_cons.mp h with rfl | h
    · simp [fill]
    · exact ih _ e h

private theorem copies_value (rho : Env) (i : ℕ) (xs : List ℕ) :
    subst (fill rho) (copies i xs) = List.replicate (mass rho xs) false := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [mass_cons,List.replicate_add,← ih (i+1)]
    simp [copies,subst]

def Matches (s : Env) (p : Input) : Prop :=
  subst s p.1 = subst s p.2.1 ∧ Respects s p.2.2

def Safe (i : ℕ) (p : Input) : Prop :=
  ∀ k x, let n := occ (Nat.pair k x) (p.1 ++ p.2.1)
         n ≤ 2 ∧ (0 < k → k ≤ i → n = 0)

/-- Use two disjoint batches of copies, so even two delimiter tests
use each variable just twice. The two readings have equal total length. -/
def attach (i : ℕ) (xs ys : List ℕ) (a b : ℕ) (p : Input) : Input :=
  let j := i + xs.length
  let k := j + ys.length
  let l := k + ys.length
  (test (zeros a ++ copies i xs) (zeros b ++ copies j ys) p.1,
   test (zeros b ++ copies k ys) (zeros a ++ copies l xs) p.2.1,
   ties i xs ++ ties j ys ++ ties k ys ++ ties l xs ++ p.2.2)

def nextCol (i : ℕ) (xs ys : List ℕ) :=
  i + xs.length + ys.length + ys.length + xs.length

theorem safe_attach (i : ℕ) (xs ys : List ℕ) (a b : ℕ) (p : Input)
    (h : Safe (nextCol i xs ys) p) : Safe i (attach i xs ys a b p) := by
  intro k x
  have ht := h k x
  have h1 := copies_le k x i xs
  have h2 := copies_le k x (i + xs.length) ys
  have h3 := copies_le k x (i + xs.length + ys.length) ys
  have h4 := copies_le k x (i + xs.length + ys.length + ys.length) xs
  simp only [attach,nextCol,occ_cat,occ_test,occ_zeros,zero_add] at ht ⊢
  by_cases hk : 0 < k ∧ k ≤ i + xs.length + ys.length + ys.length + xs.length
  · have := ht.2 hk.1 hk.2
    split_ifs at h1 h2 h3 h4 <;> omega
  · split_ifs at h1 h2 h3 h4 <;> omega

private theorem size_copy (s : Env) (i : ℕ) (xs : List ℕ) (a : ℕ)
    (h : Respects s (ties i xs)) :
    (subst s (zeros a ++ copies i xs)).length = a + mass (core s) xs := by
  rw [eval_cat,eval_zeros,List.length_append,List.length_replicate,copies_len _ _ _ h]

theorem read_attach (s : Env) (i : ℕ) (xs ys : List ℕ) (a b : ℕ) (p : Input)
    (h : Matches s (attach i xs ys a b p)) :
    a + mass (core s) xs = b + mass (core s) ys ∧ Matches s p := by
  simp only [Matches,attach,eval_test,respects_append] at h
  obtain ⟨he,⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,ht⟩ := h
  have f1 := size_copy s _ _ a h1
  have f2 := size_copy s _ _ b h2
  have f3 := size_copy s _ _ b h3
  have f4 := size_copy s _ _ a h4
  obtain ⟨eq,tailEq⟩ := separate _ _ _ _ _ _ (f1.trans f4.symm) (f2.trans f3.symm) he
  exact ⟨f1.symm.trans (eq.trans f2),tailEq,ht⟩

theorem make_attach (rho : Env) (i : ℕ) (xs ys : List ℕ) (a b : ℕ) (p : Input)
    (he : a + mass rho xs = b + mass rho ys) (ht : Matches (fill rho) p) :
    Matches (fill rho) (attach i xs ys a b p) := by
  simp only [Matches,attach,eval_test,respects_append,eval_cat,eval_zeros,copies_value,
    ← List.replicate_add,he,ht.1,ht.2,ties_ok,and_self]


def expandTerms (n : ℤ → ℕ) : List (ℤ × ℕ) → List ℕ
  | [] => []
  | (k,x)::ts => List.replicate (n k) x ++ expandTerms n ts

private theorem mass_repl (rho : Env) (n x : ℕ) :
    mass rho (List.replicate n x) = n * (rho x).length := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [List.replicate_succ,mass_cons,ih,Nat.succ_mul,add_comm]

private theorem mass_join (rho : Env) (xs ys : List ℕ) :
    mass rho (xs ++ ys) = mass rho xs + mass rho ys := by simp [mass]

def posRefs := expandTerms Int.toNat
def negRefs := expandTerms (fun k => (-k).toNat)

private theorem mass_dot (rho : Env) (ts : List (ℤ × ℕ)) :
    (mass rho (posRefs ts) : ℤ) - mass rho (negRefs ts) =
      dot (fun i => (rho i).length) ts := by
  unfold posRefs negRefs
  induction ts with
  | nil => simp [expandTerms,dot,mass]
  | cons t ts ih =>
    obtain ⟨k,x⟩ := t
    simp only [expandTerms,mass_join,mass_repl,dot,Nat.cast_add,Nat.cast_mul]
    have he : (k.toNat : ℤ) - (-k).toNat = k := by omega
    linear_combination ih + ((rho x).length : ℤ) * he

def GoodRow (rho : Env) (r : Row) :=
  dot (fun i => (rho i).length) r.terms = r.rhs

private theorem row_iff (rho : Env) (r : Row) :
    (-r.rhs).toNat + mass rho (posRefs r.terms) =
      r.rhs.toNat + mass rho (negRefs r.terms) ↔ GoodRow rho r := by
  unfold GoodRow
  rw [← mass_dot]
  omega

def packRows (q : Equation) : ℕ → List Row → Input
  | _, [] => (original q.lhs, original q.rhs, [])
  | i, r::rs =>
    let xs := posRefs r.terms
    let ys := negRefs r.terms
    attach i xs ys (-r.rhs).toNat r.rhs.toNat (packRows q (nextCol i xs ys) rs)

theorem safe_rows (q : Equation) (hq : q.Strict) (i : ℕ) (rs : List Row) :
    Safe i (packRows q i rs) := by
  induction rs generalizing i with
  | nil =>
    intro k x
    have hl := List.nodup_iff_count_le_one.mp hq.1 x
    have hr := List.nodup_iff_count_le_one.mp hq.2.1 x
    simp only [packRows,occ_cat,occ_orig]
    split <;> omega
  | cons r rs ih =>
    rw [packRows]
    exact safe_attach _ _ _ _ _ _ (ih _)

theorem read_rows (s : Env) (q : Equation) (i : ℕ) (rs : List Row)
    (h : Matches s (packRows q i rs)) :
    evalWord (core s) q.lhs = evalWord (core s) q.rhs ∧ ∀ r ∈ rs, GoodRow (core s) r := by
  induction rs generalizing i with
  | nil =>
    simpa [Matches,packRows,Respects] using h
  | cons r rs ih =>
    rw [packRows] at h
    obtain ⟨hr,ht⟩ := read_attach _ _ _ _ _ _ _ h
    obtain ⟨he,hs⟩ := ih _ ht
    exact ⟨he,List.forall_mem_cons.mpr ⟨(row_iff _ r).mp hr, hs⟩⟩

theorem make_rows (rho : Env) (q : Equation) (i : ℕ) (rs : List Row)
    (he : evalWord rho q.lhs = evalWord rho q.rhs)
    (hs : ∀ r ∈ rs, GoodRow rho r) : Matches (fill rho) (packRows q i rs) := by
  induction rs generalizing i with
  | nil => simp [Matches,packRows,Respects,he]
  | cons r rs ih =>
    obtain ⟨hr,ht⟩ := List.forall_mem_cons.mp hs
    rw [packRows]
    exact make_attach _ _ _ _ _ _ _ ((row_iff _ _).mpr hr) (ih _ ht)

/-- Only two literal runs of each side depend on the numerical input. -/
def family (q : Equation) (j e : ℕ) : Input :=
  attach 0 [j] [] 0 e (packRows q 2 q.rows)

theorem exact_family (q : Equation) (hq : q.Strict) (j e : ℕ) :
    sectionAt q j e ↔ Solvable (family q j e) := by
  constructor
  · rintro ⟨rho,hlen,he,hr⟩
    have h : Safe 0 (family q j e) :=
      safe_attach 0 [j] [] 0 e _ (safe_rows q hq 2 q.rows)
    refine ⟨?_, fill rho, ?_⟩
    · intro x
      have hx := (h x.unpair.1 x.unpair.2).1
      rw [Nat.pair_unpair] at hx
      exact hx
    · exact make_attach rho 0 [j] [] 0 e _ (by simp [mass,hlen]) (make_rows rho q 2 q.rows he hr)
  · rintro ⟨_,s,hs⟩
    have hm : Matches s (family q j e) := hs
    unfold family at hm
    obtain ⟨hl,ht⟩ := read_attach _ _ _ _ _ _ _ hm
    exact ⟨core s,by simpa [mass] using hl,read_rows s q 2 q.rows ht⟩

private theorem prim_zeros : Primrec zeros := by
  have hz : Primrec (Nat.rec (motive := fun _ => W) [] (fun _ l => Sum.inl false :: l)) :=
    Primrec.nat_rec₁ [] (Primrec.list_cons.comp (Primrec.const _) Primrec.snd).to₂
  apply hz.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [zeros,List.replicate_succ] at ih ⊢; exact ih

private theorem prim_test {u v : ℕ → W} (h : Primrec u) (k : Primrec v) (w : W) :
    Primrec (fun n => test (u n) (v n) w) := by
  unfold test sep
  repeat' first | exact h | exact k | exact Primrec.const _ |
    apply Primrec.list_append.comp | apply Primrec.list_cons.comp

theorem prim_family (q : Equation) (j : ℕ) : Primrec (family q j) := by
  change Primrec (fun e => attach 0 [j] [] 0 e (packRows q 2 q.rows))
  unfold attach
  dsimp only
  apply Primrec.pair
  · exact prim_test (Primrec.const _) (Primrec.list_append.comp prim_zeros (Primrec.const _)) _
  · exact (prim_test (Primrec.list_append.comp prim_zeros (Primrec.const _))
      (Primrec.const _) _).pair (Primrec.const _)

end LengthUD.BinaryRows

open LengthUD.H10Bridge.Rows LengthUD.BinaryRows

theorem OMA.disproof : ¬ (type_of% @OMA.S_quadratic_word_equation_length_equalities_decidable.main) := by
  intro dec
  let R := fun e : ℕ => ((Denumerable.ofNat Nat.Partrec.Code e).eval 0).Dom
  have hr : REPred R :=
    Partrec.comp (ComputablePred.halting_problem_re 0) (Primrec.ofNat Nat.Partrec.Code).to_comp
  obtain ⟨q,j,hq,h⟩ := realizeSection (Hilbert10.REPred.dioph_nat hr)
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_of_manyOneReducible _ dec
  refine ⟨_, ((prim_family q j).comp Primrec.encode).to_comp, fun c => ?_⟩
  have hc := (h (Encodable.encode c)).trans (exact_family q hq j _)
  unfold R at hc
  rw [Denumerable.ofNat_encode] at hc
  exact hc

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to the Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by the Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding any notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   Copyright 2026 Cameron Freer

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
