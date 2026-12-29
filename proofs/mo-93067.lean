import OMAStatements.S_mo_93067

open ZFSet OMA.S_mo_93067

namespace MO93067Disproof

universe u

private theorem trans_univ :
    ∀ x ∈ (Set.univ : Set ZFSet.{u}), ∀ y ∈ x, y ∈ (Set.univ : Set ZFSet.{u}) :=
  fun _ _ _ _ => trivial

/-! ## Section 1: First-order formula combinators, renaming, and Delta_0 absoluteness -/

namespace FmOps

def top : Fm := .eq 0 0
def bot : Fm := .neg top
def or (p q : Fm) : Fm := .neg (.and (.neg p) (.neg q))
def imp (p q : Fm) : Fm := .neg (.and p (.neg q))
def iff (p q : Fm) : Fm := .and (imp p q) (imp q p)
def ex (p : Fm) : Fm := .neg (.all (.neg p))

/-- Bounded universal quantifier: `∀ z ∈ v x, p` where `z` is var 0 and old vars shift by +1. -/
def ball (x : ℕ) (p : Fm) : Fm := .all (imp (.mem 0 (x + 1)) p)

/-- Bounded existential quantifier: `∃ z ∈ v x, p` where `z` is var 0 and old vars shift by +1. -/
def bex (x : ℕ) (p : Fm) : Fm := ex (.and (.mem 0 (x + 1)) p)

def liftRen (σ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => σ n + 1

def rename (σ : ℕ → ℕ) : Fm → Fm
  | .mem i j => .mem (σ i) (σ j)
  | .eq i j => .eq (σ i) (σ j)
  | .neg p => .neg (rename σ p)
  | .and p q => .and (rename σ p) (rename σ q)
  | .all p => .all (rename (liftRen σ) p)

def shift (d : ℕ) : Fm → Fm := rename (· + d)

def inst1 (a : ℕ) (p : Fm) : Fm := rename (fun _ => a) p

def inst2 (a b : ℕ) (p : Fm) : Fm :=
  rename (fun k => match k with | 0 => a | _ => b) p

def inst3 (a b c : ℕ) (p : Fm) : Fm :=
  rename (fun k => match k with | 0 => a | 1 => b | _ => c) p

def inst4 (a b c d : ℕ) (p : Fm) : Fm :=
  rename (fun k => match k with | 0 => a | 1 => b | 2 => c | _ => d) p

def inst5 (a b c d e : ℕ) (p : Fm) : Fm :=
  rename (fun k => match k with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e) p

def maxVar : Fm → ℕ
  | .mem i j => max i j + 1
  | .eq i j => max i j + 1
  | .neg p => maxVar p
  | .and p q => max (maxVar p) (maxVar q)
  | .all p => maxVar p - 1

@[simp] theorem sat_top (M : Set ZFSet.{u}) (v : ℕ → ZFSet.{u}) :
    Sat M top v ↔ True := by simp [top, Sat]

@[simp] theorem sat_bot (M : Set ZFSet.{u}) (v : ℕ → ZFSet.{u}) :
    Sat M bot v ↔ False := by simp [bot, Sat]

@[simp] theorem sat_or (M : Set ZFSet.{u}) (p q : Fm) (v : ℕ → ZFSet.{u}) :
    Sat M (or p q) v ↔ Sat M p v ∨ Sat M q v := by
  simp [or, Sat]; tauto

@[simp] theorem sat_imp (M : Set ZFSet.{u}) (p q : Fm) (v : ℕ → ZFSet.{u}) :
    Sat M (imp p q) v ↔ (Sat M p v → Sat M q v) := by
  simp [imp, Sat]

@[simp] theorem sat_iff (M : Set ZFSet.{u}) (p q : Fm) (v : ℕ → ZFSet.{u}) :
    Sat M (iff p q) v ↔ (Sat M p v ↔ Sat M q v) := by
  simp [iff, Sat]; tauto

@[simp] theorem sat_ex (M : Set ZFSet.{u}) (p : Fm) (v : ℕ → ZFSet.{u}) :
    Sat M (ex p) v ↔ ∃ x ∈ M, Sat M p (cons x v) := by
  simp [ex, Sat]

theorem sat_ball {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
    {x : ℕ} {p : Fm} {v : ℕ → ZFSet.{u}} (hvx : v x ∈ M) :
    Sat M (ball x p) v ↔ ∀ z ∈ v x, Sat M p (cons z v) := by
  simp only [ball, Sat, sat_imp, cons]
  exact ⟨fun h z hz => h z (hT _ hvx _ hz) hz, fun h z _ hz => h z hz⟩

theorem sat_bex {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
    {x : ℕ} {p : Fm} {v : ℕ → ZFSet.{u}} (hvx : v x ∈ M) :
    Sat M (bex x p) v ↔ ∃ z ∈ v x, Sat M p (cons z v) := by
  simp only [bex, sat_ex, Sat, cons]
  exact ⟨fun ⟨z, _, hz, hp⟩ => ⟨z, hz, hp⟩, fun ⟨z, hz, hp⟩ => ⟨z, hT _ hvx _ hz, hz, hp⟩⟩

theorem sat_rename (M : Set ZFSet.{u}) (p : Fm) (σ : ℕ → ℕ) (v : ℕ → ZFSet.{u}) :
    Sat M (rename σ p) v ↔ Sat M p (v ∘ σ) := by
  induction p generalizing σ v with
  | mem i j => rfl
  | eq i j => rfl
  | neg p ih => simp only [rename, Sat, ih]
  | and p q ihp ihq => simp only [rename, Sat, ihp, ihq]
  | all p ih =>
    simp only [rename, Sat]
    constructor <;> intro h x hx
    · have h1 := (ih (liftRen σ) (cons x v)).mp (h x hx)
      have heq : cons x v ∘ liftRen σ = cons x (v ∘ σ) := by
        funext n; cases n <;> rfl
      rwa [heq] at h1
    · have h1 := h x hx
      have heq : cons x v ∘ liftRen σ = cons x (v ∘ σ) := by
        funext n; cases n <;> rfl
      rw [← heq] at h1
      exact (ih (liftRen σ) (cons x v)).mpr h1

theorem sat_congr_lt (M : Set ZFSet.{u}) (p : Fm) {v w : ℕ → ZFSet.{u}}
    (h : ∀ i < maxVar p, v i = w i) : Sat M p v ↔ Sat M p w := by
  induction p generalizing v w with
  | mem i j =>
    simp only [Sat]
    rw [h i (by simp [maxVar]), h j (by simp [maxVar])]
  | eq i j =>
    simp only [Sat]
    rw [h i (by simp [maxVar]), h j (by simp [maxVar])]
  | neg p ih => simp only [Sat, ih h]
  | and p q ihp ihq =>
    simp only [Sat]
    have hp : ∀ i < maxVar p, v i = w i := fun i hi =>
      h i (lt_of_lt_of_le hi (le_max_left _ _))
    have hq : ∀ i < maxVar q, v i = w i := fun i hi =>
      h i (lt_of_lt_of_le hi (le_max_right _ _))
    rw [ihp hp, ihq hq]
  | all p ih =>
    simp only [Sat]
    constructor <;> intro H x hx
    · refine (ih (v := cons x v) (w := cons x w) ?_).mp (H x hx)
      intro i hi
      cases i with
      | zero => rfl
      | succ k => exact h k (by simp only [maxVar]; omega)
    · refine (ih (v := cons x v) (w := cons x w) ?_).mpr (H x hx)
      intro i hi
      cases i with
      | zero => rfl
      | succ k => exact h k (by simp only [maxVar]; omega)

/-! ### Reusable Delta_0 set-theoretic formulas -/

/-- `v 0 ⊆ v 1` -/
def fmSubset : Fm := ball 0 (.mem 0 2)

/-- `v 0 = ∅` -/
def fmIsEmpty : Fm := ball 0 bot

/-- `v 0 = {v 1, v 2}` -/
def fmIsPair : Fm :=
  .and (.mem 1 0) (.and (.mem 2 0) (ball 0 (or (.eq 0 2) (.eq 0 3))))

/-- `v 0 = {v 1}` -/
def fmIsSingleton : Fm := inst3 0 1 1 fmIsPair

/-- `v 0 = pair (v 1) (v 2)` i.e. `{{v 1}, {v 1, v 2}}` -/
def fmIsOPair : Fm :=
  bex 0 (bex 1
    (.and (inst3 2 1 0 fmIsPair)
      (.and (inst2 1 3 fmIsSingleton)
        (inst3 0 3 4 fmIsPair))))

/-- `v 0 = v 1 ∪ v 2` -/
def fmIsUnion2 : Fm :=
  .and (ball 0 (or (.mem 0 2) (.mem 0 3)))
    (.and (ball 1 (.mem 0 1)) (ball 2 (.mem 0 1)))

/-- `v 0 = ⋃₀ (v 1)` -/
def fmIsSUnion : Fm :=
  .and (ball 0 (bex 2 (.mem 1 0)))
    (ball 1 (ball 0 (.mem 0 2)))

/-- `v 0 = insert (v 1) (v 1)` (ordinal successor) -/
def fmIsSucc : Fm :=
  .and (.mem 1 0)
    (.and (ball 1 (.mem 0 1))
      (ball 0 (or (.eq 0 2) (.mem 0 2))))

/-- `(v 0).IsTransitive` -/
def fmIsTrans : Fm := ball 0 (ball 0 (.mem 0 2))

/-- `(v 0).IsOrdinal` -/
def fmIsOrd : Fm := .and fmIsTrans (ball 0 (inst1 0 fmIsTrans))

/-- `v 0 = Ordinal.omega0.toZFSet` -/
def fmIsOmega : Fm :=
  .and fmIsOrd
    (.and (bex 0 (inst1 0 fmIsEmpty))
      (.and (ball 0 (bex 1 (inst2 0 1 fmIsSucc)))
        (ball 0 (or (inst1 0 fmIsEmpty) (bex 1 (inst2 1 0 fmIsSucc))))))

/-- `pair (v 1) (v 2) ∈ v 0` -/
def fmApp : Fm := bex 0 (inst3 0 2 3 fmIsOPair)

/-- `v 0 = prod (v 1) (v 2)` -/
def fmIsProd : Fm :=
  .and (ball 0 (bex 2 (bex 4 (inst3 2 1 0 fmIsOPair))))
    (ball 1 (ball 3 (inst3 2 1 0 fmApp)))

/-- `v 0` is a function with domain `v 1` (arbitrary range) -/
def fmIsFuncOn : Fm :=
  .and (ball 0 (bex 2 (bex 1 (bex 0 (inst3 3 2 0 fmIsOPair)))))
    (ball 1
      (.and (bex 1 (bex 0 (bex 0 (inst3 2 3 0 fmIsOPair))))
        (ball 1 (ball 2
          (ball 1 (ball 0
            (ball 2 (ball 0
              (imp (.and (inst3 5 6 2 fmIsOPair) (inst3 4 6 0 fmIsOPair))
                (.eq 2 0))))))))))

/-- `ZFSet.IsFunc (v 1) (v 2) (v 0)` -/
def fmIsFunc : Fm :=
  .and (ball 0 (bex 2 (bex 4 (inst3 2 1 0 fmIsOPair))))
    (ball 1
      (.and (bex 3 (inst3 2 1 0 fmApp))
        (ball 3 (ball 4
          (imp (.and (inst3 3 2 1 fmApp) (inst3 3 2 0 fmApp)) (.eq 1 0))))))

/-- `ZFSet.IsFunc (v 1) (v 2) (v 0)` and injective -/
def fmIsInjFunc : Fm :=
  .and fmIsFunc
    (ball 1 (ball 2 (ball 4
      (imp (.and (inst3 3 2 0 fmApp) (inst3 3 1 0 fmApp)) (.eq 2 1)))))

/-- In `M`, `v 0` is the relative powerset of `v 1`: `∀ z ∈ M, z ∈ v 0 ↔ z ⊆ v 1` -/
def fmIsPowerset : Fm :=
  .all (iff (.mem 0 1) (inst2 0 2 fmSubset))

/-! ### Absoluteness theorems for Delta_0 formulas on any transitive class `M` -/

section Abs

variable {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)

include hT

theorem sat_fmSubset {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) :
    Sat M fmSubset v ↔ v 0 ⊆ v 1 := by
  simp only [fmSubset, sat_ball hT h0, Sat, cons, ZFSet.subset_def]

theorem sat_fmIsEmpty {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) :
    Sat M fmIsEmpty v ↔ v 0 = ∅ := by
  simp only [fmIsEmpty, sat_ball hT h0, sat_bot, ZFSet.ext_iff, ZFSet.notMem_empty, iff_false]

theorem sat_fmIsPair {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) :
    Sat M fmIsPair v ↔ v 0 = ({v 1, v 2} : ZFSet.{u}) := by
  simp only [fmIsPair, Sat, sat_ball hT h0, sat_or, cons]
  constructor
  · rintro ⟨h1, h2, hall⟩
    ext z
    rw [ZFSet.mem_pair]
    exact ⟨hall z, fun hz => hz.elim (fun e => e ▸ h1) (fun e => e ▸ h2)⟩
  · intro h
    rw [h]
    exact ⟨by simp, by simp, fun z hz => by simpa using hz⟩

theorem sat_fmIsSingleton {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) :
    Sat M fmIsSingleton v ↔ v 0 = ({v 1} : ZFSet.{u}) := by
  rw [fmIsSingleton, inst3, sat_rename, sat_fmIsPair hT (by simpa [Function.comp] using h0)]
  simp [Function.comp, ZFSet.pair_eq_singleton]

theorem sat_fmIsOPair {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) :
    Sat M fmIsOPair v ↔ v 0 = ZFSet.pair (v 1) (v 2) := by
  rw [fmIsOPair, sat_bex hT h0]
  constructor
  · rintro ⟨u, hu, h1⟩
    rw [sat_bex hT (by simpa [cons] using h0)] at h1
    rcases h1 with ⟨w, hw, h2⟩
    have huM : u ∈ M := hT _ h0 _ hu
    have hwM : w ∈ M := hT _ h0 _ hw
    simp only [Sat, inst3, inst2, sat_rename] at h2
    rcases h2 with ⟨hp, hs, hw2⟩
    rw [sat_fmIsPair hT (by simpa [Function.comp, cons] using h0)] at hp
    rw [sat_fmIsSingleton hT (by simpa [Function.comp, cons] using huM)] at hs
    rw [sat_fmIsPair hT (by simpa [Function.comp, cons] using hwM)] at hw2
    simp only [Function.comp, cons] at hp hs hw2
    rw [hp, hs, hw2, ZFSet.pair]
  · intro heq
    have hu : ({v 1} : ZFSet.{u}) ∈ v 0 := by rw [heq, ZFSet.pair]; simp
    have hw : ({v 1, v 2} : ZFSet.{u}) ∈ v 0 := by rw [heq, ZFSet.pair]; simp
    refine ⟨{v 1}, hu, ?_⟩
    rw [sat_bex hT (by simpa [cons] using h0)]
    refine ⟨{v 1, v 2}, hw, ?_⟩
    have huM : ({v 1} : ZFSet.{u}) ∈ M := hT _ h0 _ hu
    have hwM : ({v 1, v 2} : ZFSet.{u}) ∈ M := hT _ h0 _ hw
    simp only [Sat, inst3, inst2, sat_rename]
    refine ⟨?_, ?_, ?_⟩
    · rw [sat_fmIsPair hT (by simpa [Function.comp, cons] using h0)]
      simpa [Function.comp, cons, ZFSet.pair] using heq
    · rw [sat_fmIsSingleton hT (by simpa [Function.comp, cons] using huM)]
      simp [Function.comp, cons]
    · rw [sat_fmIsPair hT (by simpa [Function.comp, cons] using hwM)]
      simp [Function.comp, cons]

theorem sat_fmIsUnion2 {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) (h1 : v 1 ∈ M) (h2 : v 2 ∈ M) :
    Sat M fmIsUnion2 v ↔ v 0 = v 1 ∪ v 2 := by
  simp only [fmIsUnion2, Sat, sat_ball hT h0, sat_ball hT h1, sat_ball hT h2, sat_or, cons]
  constructor
  · rintro ⟨ha, hb, hc⟩
    ext z
    rw [ZFSet.mem_union]
    exact ⟨ha z, fun h => h.elim (hb z) (hc z)⟩
  · intro h
    rw [h]
    exact ⟨fun z hz => by simpa using hz, fun z hz => by simp [hz], fun z hz => by simp [hz]⟩

theorem sat_fmIsSUnion {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) (h1 : v 1 ∈ M) :
    Sat M fmIsSUnion v ↔ v 0 = ⋃₀ (v 1) := by
  simp only [fmIsSUnion, Sat]
  rw [sat_ball hT h0, sat_ball hT h1]
  constructor
  · rintro ⟨ha, hb⟩
    ext z
    rw [ZFSet.mem_sUnion]
    constructor
    · intro hz
      have h := ha z hz
      rw [sat_bex hT (by simpa [cons] using h1)] at h
      simpa [Sat, cons] using h
    · rintro ⟨y, hy, hzy⟩
      have h := hb y hy
      rw [sat_ball hT (by simpa [cons] using hT _ h1 _ hy)] at h
      simpa [Sat, cons] using h z hzy
  · intro heq
    constructor
    · intro z hz
      rw [sat_bex hT (by simpa [cons] using h1)]
      rw [heq, ZFSet.mem_sUnion] at hz
      simpa [Sat, cons] using hz
    · intro y hy
      rw [sat_ball hT (by simpa [cons] using hT _ h1 _ hy)]
      intro z hzy
      simp only [Sat, cons]
      rw [heq, ZFSet.mem_sUnion]
      exact ⟨y, hy, hzy⟩

theorem sat_fmIsSucc {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) (h1 : v 1 ∈ M) :
    Sat M fmIsSucc v ↔ v 0 = insert (v 1) (v 1) := by
  simp only [fmIsSucc, Sat, sat_ball hT h0, sat_ball hT h1, sat_or, cons]
  constructor
  · rintro ⟨ha, hb, hc⟩
    ext z
    rw [ZFSet.mem_insert_iff]
    exact ⟨hc z, fun h => h.elim (fun e => e ▸ ha) (hb z)⟩
  · intro h
    rw [h]
    exact ⟨by simp, fun z hz => by simp [hz], fun z hz => by simpa using hz⟩

theorem sat_fmIsTrans {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) :
    Sat M fmIsTrans v ↔ (v 0).IsTransitive := by
  rw [fmIsTrans, sat_ball hT h0, ZFSet.isTransitive_iff_mem_trans]
  constructor
  · intro h x y hxy hy0
    have hy := h y hy0
    rw [sat_ball hT (by simpa [cons] using hT _ h0 _ hy0)] at hy
    exact hy x hxy
  · intro h y hy0
    rw [sat_ball hT (by simpa [cons] using hT _ h0 _ hy0)]
    intro x hxy
    exact h hxy hy0

theorem sat_fmIsOrd {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) :
    Sat M fmIsOrd v ↔ (v 0).IsOrdinal := by
  rw [fmIsOrd, Sat, sat_fmIsTrans hT h0, sat_ball hT h0, ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  refine and_congr_right fun _ => forall₂_congr fun y hy => ?_
  rw [inst1, sat_rename, sat_fmIsTrans hT (by simpa [Function.comp, cons] using hT _ h0 _ hy)]
  rfl

theorem sat_fmIsOmega {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) :
    Sat M fmIsOmega v ↔ v 0 = Ordinal.omega0.toZFSet := by
  have hmem : ∀ w ∈ v 0, w ∈ M := fun w hw => hT _ h0 _ hw
  simp only [fmIsOmega, Sat, sat_fmIsOrd hT h0]
  rw [sat_bex hT h0, sat_ball hT h0, sat_ball hT h0]
  have h1 : (∃ z ∈ v 0, Sat M (inst1 0 fmIsEmpty) (cons z v)) ↔ ∅ ∈ v 0 := by
    constructor
    · rintro ⟨z, hz, he⟩
      rw [inst1, sat_rename, sat_fmIsEmpty hT (by simpa [Function.comp, cons] using hmem z hz)] at he
      simpa [Function.comp, cons] using he ▸ hz
    · intro he
      refine ⟨∅, he, ?_⟩
      rw [inst1, sat_rename, sat_fmIsEmpty hT (by simpa [Function.comp, cons] using hmem ∅ he)]
      rfl
  have h2 : (∀ z ∈ v 0, Sat M (bex 1 (inst2 0 1 fmIsSucc)) (cons z v)) ↔
      ∀ z ∈ v 0, insert z z ∈ v 0 := by
    refine forall₂_congr fun z hz => ?_
    rw [sat_bex hT (by simpa [cons] using h0)]
    constructor
    · rintro ⟨w, hw, hs⟩
      rw [inst2, sat_rename,
        sat_fmIsSucc hT (by simpa [Function.comp, cons] using hmem w hw)
          (by simpa [Function.comp, cons] using hmem z hz)] at hs
      simpa [Function.comp, cons] using hs ▸ hw
    · intro hins
      refine ⟨insert z z, hins, ?_⟩
      rw [inst2, sat_rename,
        sat_fmIsSucc hT (by simpa [Function.comp, cons] using hmem _ hins)
          (by simpa [Function.comp, cons] using hmem z hz)]
      rfl
  have h3 : (∀ z ∈ v 0, Sat M (or (inst1 0 fmIsEmpty) (bex 1 (inst2 1 0 fmIsSucc))) (cons z v)) ↔
      ∀ z ∈ v 0, z = ∅ ∨ ∃ y ∈ v 0, z = insert y y := by
    refine forall₂_congr fun z hz => ?_
    rw [sat_or, inst1, sat_rename,
      sat_fmIsEmpty hT (by simpa [Function.comp, cons] using hmem z hz),
      sat_bex hT (by simpa [cons] using h0)]
    refine or_congr Iff.rfl (exists_congr fun y => and_congr_right fun hy => ?_)
    rw [inst2, sat_rename,
      sat_fmIsSucc hT (by simpa [Function.comp, cons] using hmem z hz)
        (by simpa [Function.comp, cons] using hmem y hy)]
    rfl
  rw [h1, h2, h3]
  constructor
  · rintro ⟨hord, h0m, hsucc, hcases⟩
    have hnat : ∀ n : ℕ, ((n : Ordinal.{u}).toZFSet) ∈ v 0 := by
      intro n
      induction n with
      | zero => simpa [Ordinal.toZFSet_zero] using h0m
      | succ k ih =>
        have hstep := hsucc _ ih
        simpa [Nat.cast_succ, Ordinal.toZFSet_add_one] using hstep
    have hle : Ordinal.omega0 ≤ (v 0).rank := by
      rw [Ordinal.omega0_le]
      intro n
      have hn : ((n : Ordinal.{u}).toZFSet) ∈ (v 0).rank.toZFSet := by
        rw [hord.toZFSet_rank_eq]; exact hnat n
      exact le_of_lt (Ordinal.toZFSet_mem_toZFSet_iff.mp hn)
    by_cases hlt : Ordinal.omega0 < (v 0).rank
    · exfalso
      have hom : Ordinal.omega0.toZFSet ∈ v 0 := by
        rw [← hord.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      rcases hcases _ hom with hem | ⟨y, hy, heq⟩
      · have : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet := by
          rw [← Ordinal.toZFSet_zero]
          exact Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
        rw [hem] at this; exact ZFSet.notMem_empty _ this
      · have hyord : y.IsOrdinal := hord.mem hy
        have hrank : Ordinal.omega0 = y.rank + 1 := by
          have h2 : Ordinal.omega0.toZFSet = (y.rank + 1).toZFSet := by
            rw [Ordinal.toZFSet_add_one, hyord.toZFSet_rank_eq]; exact heq
          exact Ordinal.toZFSet_injective h2
        have hlim := Ordinal.isSuccLimit_omega0
        have : y.rank < Ordinal.omega0 := by rw [hrank]; exact Order.lt_succ y.rank
        have := hlim.succ_lt this
        rw [Order.succ_eq_add_one, ← hrank] at this
        exact lt_irrefl _ this
    · have heq : (v 0).rank = Ordinal.omega0 := le_antisymm (le_of_not_gt hlt) hle
      rw [← hord.toZFSet_rank_eq, heq]
  · intro heq
    rw [heq]
    refine ⟨ZFSet.isOrdinal_toZFSet _, ?_, ?_, ?_⟩
    · rw [← Ordinal.toZFSet_zero]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      rw [← Ordinal.toZFSet_add_one]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.isSuccLimit_omega0.succ_lt ha)
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
      cases n with
      | zero => exact Or.inl (by simp [Ordinal.toZFSet_zero])
      | succ k =>
        right
        refine ⟨(k : Ordinal.{u}).toZFSet,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 k), ?_⟩
        simp [Nat.cast_succ, Ordinal.toZFSet_add_one]

theorem sat_fmApp {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) :
    Sat M fmApp v ↔ ZFSet.pair (v 1) (v 2) ∈ v 0 := by
  rw [fmApp, sat_bex hT h0]
  constructor
  · rintro ⟨p, hp, h⟩
    rw [inst3, sat_rename, sat_fmIsOPair hT (by simpa [Function.comp, cons] using hT _ h0 _ hp)] at h
    simp only [Function.comp, cons] at h
    exact h ▸ hp
  · intro h
    refine ⟨ZFSet.pair (v 1) (v 2), h, ?_⟩
    rw [inst3, sat_rename, sat_fmIsOPair hT (by simpa [Function.comp, cons] using hT _ h0 _ h)]
    rfl

theorem sat_fmIsProd {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) (h1 : v 1 ∈ M) (h2 : v 2 ∈ M) :
    Sat M fmIsProd v ↔ v 0 = ZFSet.prod (v 1) (v 2) := by
  simp only [fmIsProd, Sat]
  rw [sat_ball hT h0, sat_ball hT h1]
  constructor
  · rintro ⟨ha, hb⟩
    ext p
    rw [ZFSet.mem_prod]
    constructor
    · intro hp
      have h := ha p hp
      rw [sat_bex hT (by simpa [cons] using h1)] at h
      rcases h with ⟨a, ha1, h⟩
      rw [sat_bex hT (by simpa [cons] using h2)] at h
      rcases h with ⟨b, hb2, h⟩
      rw [inst3, sat_rename, sat_fmIsOPair hT (by simpa [Function.comp, cons] using hT _ h0 _ hp)] at h
      exact ⟨a, ha1, b, hb2, h⟩
    · rintro ⟨a, ha1, b, hb2, rfl⟩
      have h := hb a ha1
      rw [sat_ball hT (by simpa [cons] using h2)] at h
      have h' := h b hb2
      rw [inst3, sat_rename, sat_fmApp hT (by simpa [Function.comp, cons] using h0)] at h'
      exact h'
  · intro heq
    constructor
    · intro p hp
      have hpM := hT _ h0 _ hp
      rw [heq, ZFSet.mem_prod] at hp
      rcases hp with ⟨a, ha1, b, hb2, rfl⟩
      rw [sat_bex hT (by simpa [cons] using h1)]
      refine ⟨a, ha1, ?_⟩
      rw [sat_bex hT (by simpa [cons] using h2)]
      refine ⟨b, hb2, ?_⟩
      rw [inst3, sat_rename, sat_fmIsOPair hT (by simpa [Function.comp, cons] using hpM)]
      rfl
    · intro a ha1
      rw [sat_ball hT (by simpa [cons] using h2)]
      intro b hb2
      rw [inst3, sat_rename, sat_fmApp hT (by simpa [Function.comp, cons] using h0)]
      simp only [Function.comp, cons]
      rw [heq]
      exact ZFSet.pair_mem_prod.mpr ⟨ha1, hb2⟩

theorem sat_fmIsFunc {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) (h1 : v 1 ∈ M) (h2 : v 2 ∈ M) :
    Sat M fmIsFunc v ↔ ZFSet.IsFunc (v 1) (v 2) (v 0) := by
  simp only [fmIsFunc, Sat, ZFSet.IsFunc, ZFSet.subset_def, ZFSet.mem_prod]
  rw [sat_ball hT h0, sat_ball hT h1]
  constructor
  · rintro ⟨hsub, htot⟩
    refine ⟨fun p hp => ?_, fun a ha => ?_⟩
    · have h := hsub p hp
      rw [sat_bex hT (by simpa [cons] using h1)] at h
      rcases h with ⟨a, ha1, h⟩
      rw [sat_bex hT (by simpa [cons] using h2)] at h
      rcases h with ⟨b, hb2, h⟩
      rw [inst3, sat_rename, sat_fmIsOPair hT (by simpa [Function.comp, cons] using hT _ h0 _ hp)] at h
      exact ⟨a, ha1, b, hb2, h⟩
    · have h := htot a ha
      simp only [Sat] at h
      rcases h with ⟨hex, huniq⟩
      rw [sat_bex hT (by simpa [cons] using h2)] at hex
      rcases hex with ⟨b, hb2, hba⟩
      rw [inst3, sat_rename, sat_fmApp hT (by simpa [Function.comp, cons] using h0)] at hba
      refine ⟨b, hba, fun b' hb' => ?_⟩
      have hb'2 : b' ∈ v 2 := by
        have h := hsub _ hb'
        rw [sat_bex hT (by simpa [cons] using h1)] at h
        rcases h with ⟨a', _, h⟩
        rw [sat_bex hT (by simpa [cons] using h2)] at h
        rcases h with ⟨b'', hb'', he⟩
        rw [inst3, sat_rename, sat_fmIsOPair hT (by simpa [Function.comp, cons] using hT _ h0 _ hb')] at he
        simp only [Function.comp, cons] at he
        exact (ZFSet.pair_inj.mp he).2 ▸ hb''
      rw [sat_ball hT (by simpa [cons] using h2)] at huniq
      have hu1 := huniq b hb2
      rw [sat_ball hT (by simpa [cons] using h2)] at hu1
      have hu2 := hu1 b' hb'2
      simp only [sat_imp, Sat, inst3, sat_rename] at hu2
      rw [sat_fmApp hT (by simpa [Function.comp, cons] using h0),
        sat_fmApp hT (by simpa [Function.comp, cons] using h0)] at hu2
      exact (hu2 ⟨hba, hb'⟩).symm
  · rintro ⟨hsub, htot⟩
    refine ⟨fun p hp => ?_, fun a ha => ?_⟩
    · have hpM := hT _ h0 _ hp
      rcases hsub hp with ⟨a, ha1, b, hb2, rfl⟩
      rw [sat_bex hT (by simpa [cons] using h1)]
      refine ⟨a, ha1, ?_⟩
      rw [sat_bex hT (by simpa [cons] using h2)]
      refine ⟨b, hb2, ?_⟩
      rw [inst3, sat_rename, sat_fmIsOPair hT (by simpa [Function.comp, cons] using hpM)]
      rfl
    · simp only [Sat]
      rcases htot a ha with ⟨b, hba, huniq⟩
      have hb2 : b ∈ v 2 := by
        rcases hsub hba with ⟨a', _, b', hb', he⟩
        exact (ZFSet.pair_inj.mp he).2 ▸ hb'
      constructor
      · rw [sat_bex hT (by simpa [cons] using h2)]
        refine ⟨b, hb2, ?_⟩
        rw [inst3, sat_rename, sat_fmApp hT (by simpa [Function.comp, cons] using h0)]
        exact hba
      · rw [sat_ball hT (by simpa [cons] using h2)]
        intro b1 hb1
        rw [sat_ball hT (by simpa [cons] using h2)]
        intro b2 hb2'
        simp only [sat_imp, Sat, inst3, sat_rename]
        rw [sat_fmApp hT (by simpa [Function.comp, cons] using h0),
          sat_fmApp hT (by simpa [Function.comp, cons] using h0)]
        rintro ⟨h1a, h2a⟩
        exact (huniq b1 h1a).trans (huniq b2 h2a).symm

theorem sat_fmIsInjFunc {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) (h1 : v 1 ∈ M) (h2 : v 2 ∈ M) :
    Sat M fmIsInjFunc v ↔
      ZFSet.IsFunc (v 1) (v 2) (v 0) ∧
        ∀ a1 ∈ v 1, ∀ a2 ∈ v 1, ∀ b ∈ v 2,
          ZFSet.pair a1 b ∈ v 0 → ZFSet.pair a2 b ∈ v 0 → a1 = a2 := by
  simp only [fmIsInjFunc, Sat, sat_fmIsFunc hT h0 h1 h2]
  refine and_congr_right fun _ => ?_
  rw [sat_ball hT h1]
  refine forall₂_congr fun a1 ha1 => ?_
  rw [sat_ball hT (by simpa [cons] using h1)]
  refine forall₂_congr fun a2 ha2 => ?_
  rw [sat_ball hT (by simpa [cons] using h2)]
  refine forall₂_congr fun b hb => ?_
  simp only [sat_imp, Sat, inst3, sat_rename]
  rw [sat_fmApp hT (by simpa [Function.comp, cons] using h0),
    sat_fmApp hT (by simpa [Function.comp, cons] using h0)]
  simp [Function.comp, cons]

theorem sat_fmIsPowerset {v : ℕ → ZFSet.{u}} :
    Sat M fmIsPowerset v ↔ ∀ z ∈ M, z ∈ v 0 ↔ z ⊆ v 1 := by
  simp only [fmIsPowerset, Sat, sat_iff]
  refine forall₂_congr fun z hz => ?_
  rw [inst2, sat_rename, sat_fmSubset hT (by simpa [Function.comp, cons] using hz)]
  simp [Function.comp, cons]

/-- `IsFuncOn d f` means `f` is a function with domain `d` (arbitrary codomain). -/
def IsFuncOn (d f : ZFSet.{u}) : Prop :=
  (∀ p ∈ f, ∃ a ∈ d, ∃ b, p = ZFSet.pair a b) ∧
    (∀ a ∈ d, ∃! b, ZFSet.pair a b ∈ f)

theorem sat_fmIsFuncOn {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) (h1 : v 1 ∈ M) :
    Sat M fmIsFuncOn v ↔ IsFuncOn (v 1) (v 0) := by
  have hmem_pair_snd : ∀ a b : ZFSet.{u}, ∃ w ∈ ZFSet.pair a b, b ∈ w := fun a b =>
    ⟨{a, b}, by simp [ZFSet.pair], by simp⟩
  simp only [fmIsFuncOn, Sat, IsFuncOn]
  rw [sat_ball hT h0, sat_ball hT h1]
  refine and_congr ?_ ?_
  · refine forall₂_congr fun p hp => ?_
    have hpM : p ∈ M := hT _ h0 _ hp
    rw [sat_bex hT (by simpa [cons] using h1)]
    refine exists_congr fun a => and_congr_right fun ha => ?_
    rw [sat_bex hT (by simpa [cons] using hpM)]
    constructor
    · rintro ⟨w, hw, h⟩
      rw [sat_bex hT (by simpa [cons] using hT _ hpM _ hw)] at h
      rcases h with ⟨b, _, hb⟩
      rw [inst3, sat_rename, sat_fmIsOPair hT (by simpa [Function.comp, cons] using hpM)] at hb
      exact ⟨b, hb⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨w, hw, hbw⟩ := hmem_pair_snd a b
      refine ⟨w, hw, ?_⟩
      rw [sat_bex hT (by simpa [cons] using hT _ hpM _ hw)]
      refine ⟨b, hbw, ?_⟩
      rw [inst3, sat_rename, sat_fmIsOPair hT (by simpa [Function.comp, cons] using hpM)]
      rfl
  · refine forall₂_congr fun a ha => ?_
    simp only [Sat]
    have h_ex : Sat M (bex 1 (bex 0 (bex 0 (inst3 2 3 0 fmIsOPair)))) (cons a v) ↔
        ∃ b, ZFSet.pair a b ∈ v 0 := by
      rw [sat_bex hT (by simpa [cons] using h0)]
      constructor
      · rintro ⟨p, hp, h⟩
        have hpM := hT _ h0 _ hp
        rw [sat_bex hT (by simpa [cons] using hpM)] at h
        rcases h with ⟨w, hw, h⟩
        rw [sat_bex hT (by simpa [cons] using hT _ hpM _ hw)] at h
        rcases h with ⟨b, _, hb⟩
        rw [inst3, sat_rename, sat_fmIsOPair hT (by simpa [Function.comp, cons] using hpM)] at hb
        simp only [Function.comp, cons] at hb
        exact ⟨b, hb ▸ hp⟩
      · rintro ⟨b, hab⟩
        have hpM := hT _ h0 _ hab
        obtain ⟨w, hw, hbw⟩ := hmem_pair_snd a b
        refine ⟨ZFSet.pair a b, hab, ?_⟩
        rw [sat_bex hT (by simpa [cons] using hpM)]
        refine ⟨w, hw, ?_⟩
        rw [sat_bex hT (by simpa [cons] using hT _ hpM _ hw)]
        refine ⟨b, hbw, ?_⟩
        rw [inst3, sat_rename, sat_fmIsOPair hT (by simpa [Function.comp, cons] using hpM)]
        rfl
    have h_uq : Sat M
        (ball 1 (ball 2 (ball 1 (ball 0 (ball 2 (ball 0
          (imp (.and (inst3 5 6 2 fmIsOPair) (inst3 4 6 0 fmIsOPair)) (.eq 2 0))))))))
        (cons a v) ↔
        ∀ b1 b2, ZFSet.pair a b1 ∈ v 0 → ZFSet.pair a b2 ∈ v 0 → b1 = b2 := by
      rw [sat_ball hT (by simpa [cons] using h0)]
      constructor
      · intro h b1 b2 h1m h2m
        have hp1M := hT _ h0 _ h1m
        have hp2M := hT _ h0 _ h2m
        obtain ⟨w1, hw1, hb1w⟩ := hmem_pair_snd a b1
        obtain ⟨w2, hw2, hb2w⟩ := hmem_pair_snd a b2
        have s1 := h _ h1m
        rw [sat_ball hT (by simpa [cons] using h0)] at s1
        have s2 := s1 _ h2m
        rw [sat_ball hT (by simpa [cons] using hp1M)] at s2
        have s3 := s2 w1 hw1
        rw [sat_ball hT (by simpa [cons] using hT _ hp1M _ hw1)] at s3
        have s4 := s3 b1 hb1w
        rw [sat_ball hT (by simpa [cons] using hp2M)] at s4
        have s5 := s4 w2 hw2
        rw [sat_ball hT (by simpa [cons] using hT _ hp2M _ hw2)] at s5
        have s6 := s5 b2 hb2w
        simp only [sat_imp, Sat, inst3, sat_rename] at s6
        rw [sat_fmIsOPair hT (by simpa [Function.comp, cons] using hp1M),
          sat_fmIsOPair hT (by simpa [Function.comp, cons] using hp2M)] at s6
        exact s6 ⟨rfl, rfl⟩
      · intro h p1 hp1
        have hp1M := hT _ h0 _ hp1
        rw [sat_ball hT (by simpa [cons] using h0)]
        intro p2 hp2
        have hp2M := hT _ h0 _ hp2
        rw [sat_ball hT (by simpa [cons] using hp1M)]
        intro w1 hw1
        rw [sat_ball hT (by simpa [cons] using hT _ hp1M _ hw1)]
        intro b1 hb1
        rw [sat_ball hT (by simpa [cons] using hp2M)]
        intro w2 hw2
        rw [sat_ball hT (by simpa [cons] using hT _ hp2M _ hw2)]
        intro b2 hb2
        simp only [sat_imp, Sat, inst3, sat_rename]
        rw [sat_fmIsOPair hT (by simpa [Function.comp, cons] using hp1M),
          sat_fmIsOPair hT (by simpa [Function.comp, cons] using hp2M)]
        rintro ⟨e1, e2⟩
        simp only [Function.comp, cons] at e1 e2
        exact h b1 b2 (e1 ▸ hp1) (e2 ▸ hp2)
    rw [h_ex, h_uq]
    exact ⟨fun ⟨⟨b, hb⟩, hu⟩ => ⟨b, hb, fun b' hb' => hu b' b hb' hb⟩,
      fun ⟨b, hb, hu⟩ => ⟨⟨b, hb⟩, fun b1 b2 h1 h2 => (hu b1 h1).trans (hu b2 h2).symm⟩⟩

end Abs

end FmOps

/-! ## Section 2: Set.univ models ZFC, Downward Lowenheim-Skolem, Mostowski Collapse -/

theorem isTransModelZFC_univ : IsTransModelZFC (Set.univ : Set ZFSet.{u}) where
  trans := fun _ _ _ _ => trivial
  pairing := fun _ _ _ _ => trivial
  union := fun _ _ => trivial
  power := fun x _ => ⟨x.powerset, trivial, fun y => by simp [ZFSet.mem_powerset]⟩
  infinity := trivial
  separation := fun p v _ a _ =>
    ⟨a.sep (fun y => Sat Set.univ p (cons y v)), trivial, fun y => by simp [ZFSet.mem_sep]⟩
  replacement := fun p v _ a _ huniq => by
    let f : {x : ZFSet.{u} // x ∈ a} → ZFSet.{u} := fun x =>
      Classical.choose (huniq x.1 x.2)
    refine ⟨ZFSet.range f, trivial, fun y => ?_⟩
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨trivial, x, hx, (Classical.choose_spec (huniq x hx)).1.2⟩
    · rintro ⟨_, x, hx, hsat⟩
      refine ⟨⟨x, hx⟩, ?_⟩
      exact ((Classical.choose_spec (huniq x hx)).2 y ⟨trivial, hsat⟩).symm
  choice := fun a _ hne hdisj => by
    let f : {x : ZFSet.{u} // x ∈ a} → ZFSet.{u} := fun x =>
      Classical.choose (hne x.1 x.2)
    refine ⟨ZFSet.range f, trivial, fun x hx => ?_⟩
    refine ⟨f ⟨x, hx⟩, ⟨Classical.choose_spec (hne x hx), ZFSet.mem_range_self (⟨x, hx⟩ : {x : ZFSet.{u} // x ∈ a})⟩, ?_⟩
    rintro z ⟨hzx, hzc⟩
    obtain ⟨⟨y, hy⟩, rfl⟩ := ZFSet.mem_range.mp hzc
    have hzy : f ⟨y, hy⟩ ∈ y := Classical.choose_spec (hne y hy)
    have hxy : x = y := hdisj x hx y hy _ hzx hzy
    subst hxy
    rfl

/-! ### Countability of `Fm` and Downward Lowenheim-Skolem -/

private def encodeFm : Fm → ℕ
  | .mem i j => 5 * Nat.pair i j
  | .eq i j => 5 * Nat.pair i j + 1
  | .neg p => 5 * encodeFm p + 2
  | .and p q => 5 * Nat.pair (encodeFm p) (encodeFm q) + 3
  | .all p => 5 * encodeFm p + 4

private theorem encodeFm_injective : Function.Injective encodeFm := by
  intro p q h
  induction p generalizing q with
  | mem i j =>
    cases q with
    | mem i' j' =>
      simp only [encodeFm] at h
      have hp : Nat.pair i j = Nat.pair i' j' := by omega
      have := congrArg Nat.unpair hp
      simp only [Nat.unpair_pair, Prod.mk.injEq] at this
      rw [this.1, this.2]
    | _ => simp only [encodeFm] at h; omega
  | eq i j =>
    cases q with
    | eq i' j' =>
      simp only [encodeFm] at h
      have hp : Nat.pair i j = Nat.pair i' j' := by omega
      have := congrArg Nat.unpair hp
      simp only [Nat.unpair_pair, Prod.mk.injEq] at this
      rw [this.1, this.2]
    | _ => simp only [encodeFm] at h; omega
  | neg p ih =>
    cases q with
    | neg p' =>
      simp only [encodeFm] at h
      exact congrArg Fm.neg (ih (by omega))
    | _ => simp only [encodeFm] at h; omega
  | and p1 p2 ih1 ih2 =>
    cases q with
    | and q1 q2 =>
      simp only [encodeFm] at h
      have hp : Nat.pair (encodeFm p1) (encodeFm p2) = Nat.pair (encodeFm q1) (encodeFm q2) := by omega
      have := congrArg Nat.unpair hp
      simp only [Nat.unpair_pair, Prod.mk.injEq] at this
      rw [ih1 this.1, ih2 this.2]
    | _ => simp only [encodeFm] at h; omega
  | all p ih =>
    cases q with
    | all p' =>
      simp only [encodeFm] at h
      exact congrArg Fm.all (ih (by omega))
    | _ => simp only [encodeFm] at h; omega

instance : Countable Fm := Function.Injective.countable encodeFm_injective

private def padFin (k : ℕ) (f : Fin k → ZFSet.{u}) (n : ℕ) : ZFSet.{u} :=
  if h : n < k then f ⟨n, h⟩ else ∅

open Classical in
private noncomputable def skolemWitness (p : Fm) (f : Fin (FmOps.maxVar p - 1) → ZFSet.{u}) :
    ZFSet.{u} :=
  if h : ∃ x : ZFSet.{u}, ¬ Sat Set.univ p (cons x (padFin _ f)) then
    Classical.choose h
  else
    ∅

private noncomputable def skolemStep (T : Set ZFSet.{u}) : Set ZFSet.{u} :=
  T ∪ Set.range fun q : Σ p : Fm, (Fin (FmOps.maxVar p - 1) → T) =>
    skolemWitness q.1 (fun i => (q.2 i).1)

private theorem countable_skolemStep {T : Set ZFSet.{u}} (hT : T.Countable) :
    (skolemStep T).Countable := by
  have : Countable T := hT.to_subtype
  exact hT.union (Set.countable_range _)

private noncomputable def skolemChain (S : Set ZFSet.{u}) : ℕ → Set ZFSet.{u}
  | 0 => S ∪ {∅}
  | n + 1 => skolemStep (skolemChain S n)

private theorem skolemChain_mono (S : Set ZFSet.{u}) {m n : ℕ} (h : m ≤ n) :
    skolemChain S m ⊆ skolemChain S n := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans Set.subset_union_left

open Classical in
theorem exists_countable_elem_submodel (S : Set ZFSet.{u}) (hS : S.Countable) :
    ∃ E : Set ZFSet.{u}, S ⊆ E ∧ E.Countable ∧
      ∀ (p : Fm) (v : ℕ → ZFSet.{u}), (∀ n, v n ∈ E) →
        (Sat E p v ↔ Sat Set.univ p v) := by
  let E : Set ZFSet.{u} := ⋃ n, skolemChain S n
  have hchain_count : ∀ n, (skolemChain S n).Countable := by
    intro n
    induction n with
    | zero => exact hS.union (Set.countable_singleton ∅)
    | succ k ih => exact countable_skolemStep ih
  refine ⟨E, Set.subset_union_left.trans (Set.subset_iUnion (skolemChain S) 0),
    Set.countable_iUnion hchain_count, ?_⟩
  intro p
  induction p with
  | mem i j => intro v _; rfl
  | eq i j => intro v _; rfl
  | neg p ih => intro v hv; simp only [Sat, ih v hv]
  | and p q ihp ihq => intro v hv; simp only [Sat, ihp v hv, ihq v hv]
  | all p ih =>
    intro v hv
    simp only [Sat]
    constructor
    · intro h x _
      by_contra hnx
      let k := FmOps.maxVar p - 1
      have hfin : ∀ i : Fin k, ∃ n, v i.1 ∈ skolemChain S n := fun i =>
        Set.mem_iUnion.mp (hv i.1)
      let N : ℕ := (Finset.univ : Finset (Fin k)).sup (fun i => Classical.choose (hfin i))
      have hvN : ∀ i : Fin k, v i.1 ∈ skolemChain S N := fun i =>
        skolemChain_mono S (Finset.le_sup (f := fun i => Classical.choose (hfin i)) (Finset.mem_univ i))
          (Classical.choose_spec (hfin i))
      let fT : Fin k → skolemChain S N := fun i => ⟨v i.1, hvN i⟩
      have hex : ∃ y : ZFSet.{u}, ¬ Sat Set.univ p (cons y (padFin k (fun i => (fT i).1))) := by
        refine ⟨x, fun hs => hnx ?_⟩
        refine (FmOps.sat_congr_lt Set.univ p ?_).mp hs
        intro j hj
        cases j with
        | zero => rfl
        | succ m =>
          have hm : m < k := by omega
          simp [cons, padFin, hm, fT]
      let w := skolemWitness p (fun i => (fT i).1)
      have hwE : w ∈ E := by
        refine Set.mem_iUnion.mpr ⟨N + 1, Or.inr ⟨⟨p, fT⟩, rfl⟩⟩
      have hnw : ¬ Sat Set.univ p (cons w (padFin k (fun i => (fT i).1))) := by
        dsimp only [w, skolemWitness]
        rw [dif_pos hex]
        exact Classical.choose_spec hex
      have hsat : Sat Set.univ p (cons w v) :=
        (ih (cons w v) (fun n => by cases n <;> simp [cons, hwE, hv])).mp (h w hwE)
      apply hnw
      refine (FmOps.sat_congr_lt Set.univ p ?_).mp hsat
      intro j hj
      cases j with
      | zero => rfl
      | succ m =>
        have hm : m < k := by omega
        simp [cons, padFin, hm, fT]
    · intro h x hx
      exact (ih (cons x v) (fun n => by cases n <;> simp [cons, hx, hv])).mpr (h x trivial)

/-! ### Mostowski Collapse of a Countable Elementary Submodel -/

structure ElemTransModel where
  E : Set ZFSet.{u}
  M : Set ZFSet.{u}
  E_countable : E.Countable
  M_countable : M.Countable
  elem : ∀ (p : Fm) (v : ℕ → ZFSet.{u}), (∀ n, v n ∈ E) → (Sat E p v ↔ Sat Set.univ p v)
  pi : E ≃ M
  pi_mem : ∀ x y : E, (pi x).1 ∈ (pi y).1 ↔ x.1 ∈ y.1
  zfc : IsTransModelZFC M

theorem ElemTransModel.sat_iff (em : ElemTransModel.{u}) (p : Fm) (v : ℕ → em.E) :
    Sat em.M p (fun n => (em.pi (v n)).1) ↔ Sat Set.univ p (fun n => (v n).1) := by
  rw [← em.elem p (fun n => (v n).1) (fun n => (v n).2)]
  induction p generalizing v with
  | mem i j => exact em.pi_mem (v i) (v j)
  | eq i j =>
    simp only [Sat]
    exact ⟨fun h => congrArg Subtype.val (em.pi.injective (Subtype.ext h)),
      fun h => congrArg (fun z => (em.pi z).1) (Subtype.ext h)⟩
  | neg p ih => simp only [Sat, ih v]
  | and p q ihp ihq => simp only [Sat, ihp v, ihq v]
  | all p ih =>
    simp only [Sat]
    constructor
    · intro h x hx
      have := h (em.pi ⟨x, hx⟩).1 (em.pi ⟨x, hx⟩).2
      have h1 := (ih (fun n => match n with | 0 => ⟨x, hx⟩ | k + 1 => v k)).mp
      have heq1 : (fun n => (em.pi (match n with | 0 => ⟨x, hx⟩ | k + 1 => v k)).1) =
          cons (em.pi ⟨x, hx⟩).1 (fun n => (em.pi (v n)).1) := by
        funext n; cases n <;> rfl
      have heq2 : (fun n => (match n with | 0 => (⟨x, hx⟩ : em.E) | k + 1 => v k).1) =
          cons x (fun n => (v n).1) := by
        funext n; cases n <;> rfl
      rw [heq1] at h1; rw [heq2] at h1
      exact h1 this
    · intro h y hy
      obtain ⟨x, hx⟩ := em.pi.surjective ⟨y, hy⟩
      have h1 := (ih (fun n => match n with | 0 => x | k + 1 => v k)).mpr
      have heq1 : (fun n => (em.pi (match n with | 0 => x | k + 1 => v k)).1) =
          cons y (fun n => (em.pi (v n)).1) := by
        funext n; cases n with
        | zero => exact congrArg Subtype.val hx
        | succ k => rfl
      have heq2 : (fun n => (match n with | 0 => x | k + 1 => v k).1) =
          cons x.1 (fun n => (v n).1) := by
        funext n; cases n <;> rfl
      rw [heq1] at h1; rw [heq2] at h1
      exact h1 (h x.1 x.2)

theorem ElemTransModel.sat_closed (em : ElemTransModel.{u}) {p : Fm}
    (hp : FmOps.maxVar p = 0) (v w : ℕ → ZFSet.{u}) :
    Sat em.M p v ↔ Sat Set.univ p w := by
  have hne : em.E.Nonempty := by
    obtain ⟨x, _⟩ := em.pi.surjective ⟨Ordinal.omega0.toZFSet, em.zfc.infinity⟩
    exact ⟨x.1, x.2⟩
  obtain ⟨e0, he0⟩ := hne
  have h1 := em.sat_iff p (fun _ => ⟨e0, he0⟩)
  rw [FmOps.sat_congr_lt em.M p (v := v) (w := fun _ => (em.pi ⟨e0, he0⟩).1) (by omega),
    FmOps.sat_congr_lt Set.univ p (v := w) (w := fun _ => e0) (by omega)]
  exact h1

theorem ElemTransModel.pi_eq_self_of_trans_subset (em : ElemTransModel.{u})
    {T : Set ZFSet.{u}} (hTtrans : ∀ x ∈ T, ∀ y ∈ x, y ∈ T) (hTE : T ⊆ em.E) :
    ∀ x (hx : x ∈ T), (em.pi ⟨x, hTE hx⟩).1 = x := by
  intro x
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    intro hx
    ext z
    constructor
    · intro hz
      have hzM : z ∈ em.M := em.zfc.trans _ (em.pi ⟨x, hTE hx⟩).2 _ hz
      obtain ⟨y, hy⟩ := em.pi.surjective ⟨z, hzM⟩
      have hy_val : (em.pi y).1 = z := congrArg Subtype.val hy
      have hyx : y.1 ∈ x := by
        have hmem : (em.pi y).1 ∈ (em.pi ⟨x, hTE hx⟩).1 := hy_val.symm ▸ hz
        exact (em.pi_mem y ⟨x, hTE hx⟩).mp hmem
      have hyT : y.1 ∈ T := hTtrans x hx y.1 hyx
      have heq : z = y.1 := by
        rw [← hy_val]
        exact ih y.1 hyx hyT
      exact heq ▸ hyx
    · intro hzx
      have hzT : z ∈ T := hTtrans x hx z hzx
      have heq : (em.pi ⟨z, hTE hzT⟩).1 = z := ih z hzx hzT
      rw [← heq]
      exact (em.pi_mem ⟨z, hTE hzT⟩ ⟨x, hTE hx⟩).mpr hzx

private noncomputable def collapseFn {E : Set ZFSet.{u}} [Countable E] : E → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf Subtype.val ZFSet.mem_wf) fun x rec =>
    ZFSet.range fun y : {y : E // y.1 ∈ x.1} => rec y.1 y.2

private theorem collapseFn_eq {E : Set ZFSet.{u}} [Countable E] (x : E) :
    collapseFn x = ZFSet.range fun y : {y : E // y.1 ∈ x.1} => collapseFn y.1 := by
  rw [collapseFn, WellFounded.fix_eq]

private theorem mem_collapseFn {E : Set ZFSet.{u}} [Countable E] {x : E} {z : ZFSet.{u}} :
    z ∈ collapseFn x ↔ ∃ y : E, y.1 ∈ x.1 ∧ collapseFn y = z := by
  rw [collapseFn_eq, ZFSet.mem_range]
  exact ⟨fun ⟨⟨y, hy⟩, h⟩ => ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩⟩

theorem exists_elemTransModel (S : Set ZFSet.{u}) (hS : S.Countable) :
    ∃ em : ElemTransModel.{u}, S ⊆ em.E := by
  obtain ⟨E, hSE, hEc, hElem⟩ := exists_countable_elem_submodel (S ∪ {∅})
    (hS.union (Set.countable_singleton ∅))
  have : Countable E := hEc.to_subtype
  have hEext : ∀ x y : E, (∀ z : E, z.1 ∈ x.1 ↔ z.1 ∈ y.1) → x = y := by
    intro x y h
    have hsat : Sat E (.all (FmOps.iff (.mem 0 1) (.mem 0 2))) (cons x.1 (cons y.1 (fun _ => ∅))) := by
      intro z hz
      simp only [FmOps.sat_iff, Sat, cons]
      exact h ⟨z, hz⟩
    have huniv := (hElem _ _ (fun n => by
      cases n with
      | zero => exact x.2
      | succ k => cases k with
        | zero => exact y.2
        | succ _ => exact hSE (Or.inr rfl))).mp hsat
    apply Subtype.ext
    ext z
    have := huniv z trivial
    simpa [FmOps.sat_iff, Sat, cons] using this
  have hinj : Function.Injective (collapseFn (E := E)) := by
    intro x
    induction x using (InvImage.wf Subtype.val ZFSet.mem_wf).induction with
    | h x ih =>
      intro y heq
      apply hEext
      intro z
      constructor
      · intro hzx
        have : collapseFn z ∈ collapseFn y := by
          rw [← heq]; exact mem_collapseFn.mpr ⟨z, hzx, rfl⟩
        obtain ⟨w, hwy, hcw⟩ := mem_collapseFn.mp this
        have hzw : z = w := ih z hzx hcw.symm
        exact hzw ▸ hwy
      · intro hzy
        have : collapseFn z ∈ collapseFn x := by
          rw [heq]; exact mem_collapseFn.mpr ⟨z, hzy, rfl⟩
        obtain ⟨w, hwx, hcw⟩ := mem_collapseFn.mp this
        have hzw : w = z := ih w hwx hcw
        exact hzw ▸ hwx
  let M : Set ZFSet.{u} := Set.range (collapseFn (E := E))
  have hMc : M.Countable := Set.countable_range _
  let pi : E ≃ M := Equiv.ofBijective (fun x => ⟨collapseFn x, x, rfl⟩)
    ⟨fun x y h => hinj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩
  have hpi_mem : ∀ x y : E, (pi x).1 ∈ (pi y).1 ↔ x.1 ∈ y.1 := by
    intro x y
    change collapseFn x ∈ collapseFn y ↔ x.1 ∈ y.1
    rw [mem_collapseFn]
    exact ⟨fun ⟨w, hwy, hw⟩ => hinj hw ▸ hwy, fun hxy => ⟨x, hxy, rfl⟩⟩
  have hMtrans : ∀ x ∈ M, ∀ y ∈ x, y ∈ M := by
    rintro _ ⟨x, rfl⟩ y hy
    obtain ⟨w, _, rfl⟩ := mem_collapseFn.mp hy
    exact ⟨w, rfl⟩
  have hSat_iff : ∀ (p : Fm) (v : ℕ → E),
      Sat M p (fun n => (pi (v n)).1) ↔ Sat Set.univ p (fun n => (v n).1) := by
    intro p v
    rw [← hElem p (fun n => (v n).1) (fun n => (v n).2)]
    induction p generalizing v with
    | mem i j => exact hpi_mem (v i) (v j)
    | eq i j =>
      simp only [Sat]
      exact ⟨fun h => congrArg Subtype.val (pi.injective (Subtype.ext h)),
        fun h => congrArg (fun z => (pi z).1) (Subtype.ext h)⟩
    | neg p ih => simp only [Sat, ih v]
    | and p q ihp ihq => simp only [Sat, ihp v, ihq v]
    | all p ih =>
      simp only [Sat]
      constructor
      · intro h x hx
        have := h (pi ⟨x, hx⟩).1 (pi ⟨x, hx⟩).2
        have h1 := (ih (fun n => match n with | 0 => ⟨x, hx⟩ | k + 1 => v k)).mp
        have heq1 : (fun n => (pi (match n with | 0 => ⟨x, hx⟩ | k + 1 => v k)).1) =
            cons (pi ⟨x, hx⟩).1 (fun n => (pi (v n)).1) := by funext n; cases n <;> rfl
        have heq2 : (fun n => (match n with | 0 => (⟨x, hx⟩ : E) | k + 1 => v k).1) =
            cons x (fun n => (v n).1) := by funext n; cases n <;> rfl
        rw [heq1] at h1; rw [heq2] at h1
        exact h1 this
      · intro h y hy
        obtain ⟨x, hx⟩ := pi.surjective ⟨y, hy⟩
        have h1 := (ih (fun n => match n with | 0 => x | k + 1 => v k)).mpr
        have heq1 : (fun n => (pi (match n with | 0 => x | k + 1 => v k)).1) =
            cons y (fun n => (pi (v n)).1) := by
          funext n; cases n with | zero => exact congrArg Subtype.val hx | succ k => rfl
        have heq2 : (fun n => (match n with | 0 => x | k + 1 => v k).1) =
            cons x.1 (fun n => (v n).1) := by funext n; cases n <;> rfl
        rw [heq1] at h1; rw [heq2] at h1
        exact h1 (h x.1 x.2)
  have hE0 : (∅ : ZFSet.{u}) ∈ E := hSE (Or.inr rfl)
  have hZFC : IsTransModelZFC M := by
    refine
      { trans := hMtrans
        pairing := ?_
        union := ?_
        power := ?_
        infinity := ?_
        separation := ?_
        replacement := ?_
        choice := ?_ }
    · intro x hx y hy
      obtain ⟨ex, hex⟩ := pi.surjective ⟨x, hx⟩
      obtain ⟨ey, hey⟩ := pi.surjective ⟨y, hy⟩
      have hx_eq : (pi ex).1 = x := congrArg Subtype.val hex
      have hy_eq : (pi ey).1 = y := congrArg Subtype.val hey
      have huniv : Sat Set.univ (FmOps.ex FmOps.fmIsPair)
          (fun n => match n with | 0 => ex.1 | 1 => ey.1 | _ => ∅) := by
        rw [FmOps.sat_ex]
        refine ⟨{ex.1, ey.1}, trivial, ?_⟩
        rw [FmOps.sat_fmIsPair trans_univ trivial]
        rfl
      have hm := (hSat_iff (FmOps.ex FmOps.fmIsPair)
        (fun n => match n with | 0 => ex | 1 => ey | _ => ⟨∅, hE0⟩)).mpr huniv
      rw [FmOps.sat_ex] at hm
      rcases hm with ⟨p, hpM, hp⟩
      rw [FmOps.sat_fmIsPair hMtrans (by simpa [cons] using hpM)] at hp
      simp only [cons, hx_eq, hy_eq] at hp
      exact hp ▸ hpM
    · intro x hx
      obtain ⟨ex, hex⟩ := pi.surjective ⟨x, hx⟩
      have hx_eq : (pi ex).1 = x := congrArg Subtype.val hex
      have huniv : Sat Set.univ (FmOps.ex FmOps.fmIsSUnion) (fun _ => ex.1) := by
        rw [FmOps.sat_ex]
        refine ⟨⋃₀ ex.1, trivial, ?_⟩
        rw [FmOps.sat_fmIsSUnion trans_univ trivial trivial]
        rfl
      have hm := (hSat_iff (FmOps.ex FmOps.fmIsSUnion) (fun _ => ex)).mpr huniv
      rw [FmOps.sat_ex] at hm
      rcases hm with ⟨u, huM, hu⟩
      rw [FmOps.sat_fmIsSUnion hMtrans (by simpa [cons] using huM)
        (by simpa [cons] using (pi ex).2)] at hu
      simp only [cons, hx_eq] at hu
      exact hu ▸ huM
    · intro x hx
      obtain ⟨ex, hex⟩ := pi.surjective ⟨x, hx⟩
      have hx_eq : (pi ex).1 = x := congrArg Subtype.val hex
      have huniv : Sat Set.univ (FmOps.ex FmOps.fmIsPowerset) (fun _ => ex.1) := by
        rw [FmOps.sat_ex]
        refine ⟨ex.1.powerset, trivial, ?_⟩
        rw [FmOps.sat_fmIsPowerset trans_univ]
        intro z _
        exact ZFSet.mem_powerset
      have hm := (hSat_iff (FmOps.ex FmOps.fmIsPowerset) (fun _ => ex)).mpr huniv
      rw [FmOps.sat_ex] at hm
      rcases hm with ⟨p, hpM, hp⟩
      rw [FmOps.sat_fmIsPowerset hMtrans] at hp
      simp only [cons, hx_eq] at hp
      refine ⟨p, hpM, fun y => ?_⟩
      exact ⟨fun hy => ⟨hMtrans _ hpM _ hy, (hp y (hMtrans _ hpM _ hy)).mp hy⟩,
        fun ⟨hyM, hys⟩ => (hp y hyM).mpr hys⟩
    · have huniv : Sat Set.univ (FmOps.ex FmOps.fmIsOmega) (fun _ => ∅) := by
        rw [FmOps.sat_ex]
        refine ⟨Ordinal.omega0.toZFSet, trivial, ?_⟩
        rw [FmOps.sat_fmIsOmega trans_univ trivial]
        rfl
      have hm := (hSat_iff (FmOps.ex FmOps.fmIsOmega) (fun _ => ⟨∅, hE0⟩)).mpr huniv
      rw [FmOps.sat_ex] at hm
      rcases hm with ⟨w, hwM, hw⟩
      rw [FmOps.sat_fmIsOmega hMtrans (by simpa [cons] using hwM)] at hw
      exact hw ▸ hwM
    · intro p v hv a ha
      let ev : ℕ → E := fun n => pi.symm ⟨v n, hv n⟩
      let ea : E := pi.symm ⟨a, ha⟩
      let q : Fm := FmOps.ex (.all (FmOps.iff (.mem 0 1) (.and (.mem 0 2)
        (FmOps.rename (fun k => match k with | 0 => 0 | n + 1 => n + 3) p))))
      have hv_eq : ∀ n, (pi (ev n)).1 = v n := fun n => congrArg Subtype.val (pi.apply_symm_apply _)
      have ha_eq : (pi ea).1 = a := congrArg Subtype.val (pi.apply_symm_apply _)
      have huniv : Sat Set.univ q (cons ea.1 (fun n => (ev n).1)) := by
        rw [FmOps.sat_ex]
        refine ⟨ea.1.sep (fun y => Sat Set.univ p (cons y (fun n => (ev n).1))), trivial, ?_⟩
        intro y _
        simp only [FmOps.sat_iff, Sat, cons, ZFSet.mem_sep, FmOps.sat_rename]
        have hcomp : cons y (cons (ea.1.sep fun y => Sat Set.univ p (cons y fun n => (ev n).1))
            (cons ea.1 fun n => (ev n).1)) ∘ (fun k => match k with | 0 => 0 | n + 1 => n + 3) =
            cons y (fun n => (ev n).1) := by funext n; cases n <;> rfl
        rw [hcomp]
      have hm := (hSat_iff q (fun n => match n with | 0 => ea | k + 1 => ev k)).mpr
        (by
          have heq : (fun n => (match n with | 0 => ea | k + 1 => ev k).1) =
              cons ea.1 (fun n => (ev n).1) := by funext n; cases n <;> rfl
          rwa [heq])
      rw [FmOps.sat_ex] at hm
      rcases hm with ⟨b, hbM, hb⟩
      refine ⟨b, hbM, fun y => ?_⟩
      constructor
      · intro hyb
        have hyM := hMtrans _ hbM _ hyb
        have hy := hb y hyM
        simp only [FmOps.sat_iff, Sat, cons, FmOps.sat_rename] at hy
        have hcomp : cons y (cons b (fun n => (pi (match n with | 0 => ea | k + 1 => ev k)).1)) ∘
            (fun k => match k with | 0 => 0 | n + 1 => n + 3) = cons y v := by
          funext n; cases n with | zero => rfl | succ k => exact hv_eq k
        rw [hcomp, ha_eq] at hy
        exact hy.mp hyb
      · rintro ⟨hya, hpy⟩
        have hyM := hMtrans _ ha _ hya
        have hy := hb y hyM
        simp only [FmOps.sat_iff, Sat, cons, FmOps.sat_rename] at hy
        have hcomp : cons y (cons b (fun n => (pi (match n with | 0 => ea | k + 1 => ev k)).1)) ∘
            (fun k => match k with | 0 => 0 | n + 1 => n + 3) = cons y v := by
          funext n; cases n with | zero => rfl | succ k => exact hv_eq k
        rw [hcomp, ha_eq] at hy
        exact hy.mpr ⟨hya, hpy⟩
    · intro p v hv a ha huniq
      let ev : ℕ → E := fun n => pi.symm ⟨v n, hv n⟩
      let ea : E := pi.symm ⟨a, ha⟩
      have hv_eq : ∀ n, (pi (ev n)).1 = v n := fun n => congrArg Subtype.val (pi.apply_symm_apply _)
      have ha_eq : (pi ea).1 = a := congrArg Subtype.val (pi.apply_symm_apply _)
      let p_yx (yOff xOff vOff : ℕ) : Fm :=
        FmOps.rename (fun k => match k with | 0 => yOff | 1 => xOff | n + 2 => n + vOff) p
      let q_uniq : Fm :=
        FmOps.ball 0 (FmOps.ex (.and (p_yx 0 1 3)
          (.all (FmOps.imp (p_yx 0 2 4) (.eq 0 1)))))
      have huniq_sat : Sat M q_uniq (fun n => (pi (match n with | 0 => ea | k + 1 => ev k)).1) := by
        dsimp only [q_uniq]
        rw [FmOps.sat_ball hMtrans (by simp [ha_eq, ha])]
        intro x hx
        simp only [ha_eq] at hx
        obtain ⟨y, ⟨hyM, hpy⟩, hyu⟩ := huniq x hx
        rw [FmOps.sat_ex]
        refine ⟨y, hyM, ?_⟩
        simp only [Sat, p_yx, FmOps.sat_rename]
        have hc1 : cons y (cons x (fun n => (pi (match n with | 0 => ea | k + 1 => ev k)).1)) ∘
            (fun k => match k with | 0 => 0 | 1 => 1 | n + 2 => n + 3) = cons y (cons x v) := by
          funext n; cases n with | zero => rfl | succ k => cases k with | zero => rfl | succ m => exact hv_eq m
        rw [hc1]
        refine ⟨hpy, fun y' hy'M => ?_⟩
        simp only [FmOps.sat_imp, Sat, FmOps.sat_rename]
        have hc2 : cons y' (cons y (cons x (fun n => (pi (match n with | 0 => ea | k + 1 => ev k)).1))) ∘
            (fun k => match k with | 0 => 0 | 1 => 2 | n + 2 => n + 4) = cons y' (cons x v) := by
          funext n; cases n with | zero => rfl | succ k => cases k with | zero => rfl | succ m => exact hv_eq m
        rw [hc2]
        intro hpy'
        exact hyu y' ⟨hy'M, hpy'⟩
      have huniq_univ := (hSat_iff q_uniq (fun n => match n with | 0 => ea | k + 1 => ev k)).mp huniq_sat
      have huniq_ea : ∀ x ∈ ea.1, ∃! y, y ∈ Set.univ ∧ Sat Set.univ p (cons y (cons x (fun n => (ev n).1))) := by
        dsimp only [q_uniq] at huniq_univ
        rw [FmOps.sat_ball trans_univ trivial] at huniq_univ
        intro x hx
        have hx' := huniq_univ x hx
        rw [FmOps.sat_ex] at hx'
        rcases hx' with ⟨y, _, hy1, hy2⟩
        simp only [p_yx, FmOps.sat_rename] at hy1
        have hc1 : cons y (cons x (fun n => (match n with | 0 => ea | k + 1 => ev k).1)) ∘
            (fun k => match k with | 0 => 0 | 1 => 1 | n + 2 => n + 3) = cons y (cons x (fun n => (ev n).1)) := by
          funext n; cases n with | zero => rfl | succ k => cases k <;> rfl
        rw [hc1] at hy1
        refine ⟨y, ⟨trivial, hy1⟩, fun y' ⟨_, hy'⟩ => ?_⟩
        have h2 := hy2 y' trivial
        simp only [FmOps.sat_imp, Sat, p_yx, FmOps.sat_rename] at h2
        have hc2 : cons y' (cons y (cons x (fun n => (match n with | 0 => ea | k + 1 => ev k).1))) ∘
            (fun k => match k with | 0 => 0 | 1 => 2 | n + 2 => n + 4) = cons y' (cons x (fun n => (ev n).1)) := by
          funext n; cases n with | zero => rfl | succ k => cases k <;> rfl
        rw [hc2] at h2
        exact h2 hy'
      obtain ⟨bE, _, hbE⟩ := isTransModelZFC_univ.replacement p (fun n => (ev n).1) (fun _ => trivial) ea.1 trivial huniq_ea
      let q_rep : Fm := FmOps.ex (.all (FmOps.iff (.mem 0 1) (FmOps.bex 2 (p_yx 1 0 4))))
      have hrep_univ : Sat Set.univ q_rep (fun n => (match n with | 0 => ea | k + 1 => ev k).1) := by
        dsimp only [q_rep]
        rw [FmOps.sat_ex]
        refine ⟨bE, trivial, fun y _ => ?_⟩
        rw [FmOps.sat_iff]
        change (y ∈ bE ↔ Sat Set.univ (FmOps.bex 2 (p_yx 1 0 4)) (cons y (cons bE _)))
        rw [FmOps.sat_bex trans_univ trivial, hbE y]
        simp only [Set.mem_univ, true_and, cons]
        refine exists_congr fun x => and_congr_right fun _ => ?_
        dsimp only [p_yx]
        rw [FmOps.sat_rename]
        have hc : cons x (cons y (cons bE (fun n => (match n with | 0 => ea | k + 1 => ev k).1))) ∘
            (fun k => match k with | 0 => 1 | 1 => 0 | n + 2 => n + 4) = cons y (cons x (fun n => (ev n).1)) := by
          funext n; cases n with | zero => rfl | succ k => cases k <;> rfl
        rw [hc]
      have hrep_m := (hSat_iff q_rep (fun n => match n with | 0 => ea | k + 1 => ev k)).mpr hrep_univ
      dsimp only [q_rep] at hrep_m
      rw [FmOps.sat_ex] at hrep_m
      rcases hrep_m with ⟨b, hbM, hb⟩
      refine ⟨b, hbM, fun y => ?_⟩
      constructor
      · intro hyb
        have hyM := hMtrans _ hbM _ hyb
        have hy := hb y hyM
        rw [FmOps.sat_iff] at hy
        have h2 : Sat M (FmOps.bex 2 (p_yx 1 0 4)) (cons y (cons b (fun n => (pi (match n with | 0 => ea | k + 1 => ev k)).1))) :=
          hy.mp hyb
        rw [FmOps.sat_bex hMtrans (by simp [cons, ha_eq, ha])] at h2
        obtain ⟨x, hx, hsat⟩ := h2
        simp only [cons, ha_eq] at hx
        dsimp only [p_yx] at hsat
        rw [FmOps.sat_rename] at hsat
        have hc : cons x (cons y (cons b (fun n => (pi (match n with | 0 => ea | k + 1 => ev k)).1))) ∘
            (fun k => match k with | 0 => 1 | 1 => 0 | n + 2 => n + 4) = cons y (cons x v) := by
          funext n; cases n with | zero => rfl | succ k => cases k with | zero => rfl | succ m => exact hv_eq m
        rw [hc] at hsat
        exact ⟨hyM, x, hx, hsat⟩
      · rintro ⟨hyM, x, hx, hsat⟩
        have hy := hb y hyM
        rw [FmOps.sat_iff] at hy
        apply hy.mpr
        rw [FmOps.sat_bex hMtrans (by simp [cons, ha_eq, ha])]
        refine ⟨x, by simpa [cons, ha_eq] using hx, ?_⟩
        dsimp only [p_yx]
        rw [FmOps.sat_rename]
        have hc : cons x (cons y (cons b (fun n => (pi (match n with | 0 => ea | k + 1 => ev k)).1))) ∘
            (fun k => match k with | 0 => 1 | 1 => 0 | n + 2 => n + 4) = cons y (cons x v) := by
          funext n; cases n with | zero => rfl | succ k => cases k with | zero => rfl | succ m => exact hv_eq m
        rwa [hc]
    · intro a ha hne hdisj
      obtain ⟨ea, hea⟩ := pi.surjective ⟨a, ha⟩
      have ha_eq : (pi ea).1 = a := congrArg Subtype.val hea
      let q_hyp : Fm :=
        .and (FmOps.ball 0 (FmOps.bex 0 FmOps.top))
          (FmOps.ball 0 (FmOps.ball 1 (FmOps.ball 1
            (FmOps.imp (.mem 0 1) (.eq 2 1)))))
      have hhyp_m : Sat M q_hyp (fun _ => (pi ea).1) := by
        simp only [q_hyp, Sat]
        constructor
        · rw [FmOps.sat_ball hMtrans (pi ea).2]
          intro x hx
          rw [FmOps.sat_bex hMtrans (hMtrans _ (pi ea).2 _ hx)]
          obtain ⟨z, hz⟩ := hne x (ha_eq ▸ hx)
          exact ⟨z, hz, by simp⟩
        · rw [FmOps.sat_ball hMtrans (pi ea).2]
          intro x hx
          rw [FmOps.sat_ball hMtrans (by simpa [cons] using (pi ea).2)]
          intro y hy
          rw [FmOps.sat_ball hMtrans (by simpa [cons] using hMtrans _ (pi ea).2 _ hx)]
          intro z hzx
          rw [FmOps.sat_imp]
          intro hzy
          exact hdisj x (ha_eq ▸ hx) y (ha_eq ▸ hy) z hzx hzy
      have hhyp_u := (hSat_iff q_hyp (fun _ => ea)).mp hhyp_m
      have hne_u : ∀ x ∈ ea.1, ∃ z, z ∈ x := by
        have h1 := hhyp_u.1
        rw [FmOps.sat_ball trans_univ trivial] at h1
        intro x hx
        have h2 := h1 x hx
        rw [FmOps.sat_bex trans_univ trivial] at h2
        exact let ⟨z, hz, _⟩ := h2; ⟨z, hz⟩
      have hdisj_u : ∀ x ∈ ea.1, ∀ y ∈ ea.1, ∀ z, z ∈ x → z ∈ y → x = y := by
        have h1 := hhyp_u.2
        rw [FmOps.sat_ball trans_univ trivial] at h1
        intro x hx y hy z hzx hzy
        have h2 := h1 x hx
        rw [FmOps.sat_ball trans_univ trivial] at h2
        have h3 := h2 y hy
        rw [FmOps.sat_ball trans_univ trivial] at h3
        have h4 := h3 z hzx
        rw [FmOps.sat_imp] at h4
        exact h4 hzy
      obtain ⟨cE, _, hcE⟩ := isTransModelZFC_univ.choice ea.1 trivial hne_u hdisj_u
      let q_ch : Fm := FmOps.ex (FmOps.ball 1
        (FmOps.bex 0 (.and (.mem 0 2) (FmOps.ball 1 (FmOps.imp (.mem 0 3) (.eq 0 1))))))
      have hch_u : Sat Set.univ q_ch (fun _ => ea.1) := by
        dsimp only [q_ch]
        rw [FmOps.sat_ex]
        refine ⟨cE, trivial, ?_⟩
        rw [FmOps.sat_ball trans_univ trivial]
        intro x hx
        obtain ⟨z, ⟨hzx, hzc⟩, hzu⟩ := hcE x hx
        rw [FmOps.sat_bex trans_univ trivial]
        refine ⟨z, hzx, hzc, ?_⟩
        rw [FmOps.sat_ball trans_univ trivial]
        intro z' hz'x
        rw [FmOps.sat_imp]
        intro hz'c
        exact hzu z' ⟨hz'x, hz'c⟩
      have hch_m := (hSat_iff q_ch (fun _ => ea)).mpr hch_u
      dsimp only [q_ch] at hch_m
      rw [FmOps.sat_ex] at hch_m
      rcases hch_m with ⟨c, hcM, hc⟩
      refine ⟨c, hcM, ?_⟩
      rw [FmOps.sat_ball hMtrans (by simpa [cons] using (pi ea).2)] at hc
      intro x hx
      have hx' := hc x (ha_eq.symm ▸ hx)
      rw [FmOps.sat_bex hMtrans (by simpa [cons] using hMtrans _ ha _ hx)] at hx'
      rcases hx' with ⟨z, hzx, hzc, hzu⟩
      refine ⟨z, ⟨hzx, hzc⟩, fun z' ⟨hz'x, hz'c⟩ => ?_⟩
      rw [FmOps.sat_ball hMtrans (by simpa [cons] using hMtrans _ ha _ hx)] at hzu
      have h := hzu z' hz'x
      rw [FmOps.sat_imp] at h
      exact h hz'c
  exact ⟨⟨E, M, hEc, hMc, hElem, pi, hpi_mem, hZFC⟩, Set.subset_union_left.trans hSE⟩

/-! ### Key lemmas for an arbitrary `IsTransModelZFC N` -/

/-- Well-ordering collapse inside any transitive model `N` of ZFC:
if `x ⊆ prod ω ω` belongs to `N` and codes a well-order of `ω` of order type `α`, then `α.toZFSet ∈ N`. -/
theorem ord_mem_of_wellOrder_code {N : Set ZFSet.{u}} (hN : IsTransModelZFC N)
    {α : Ordinal.{u}} {x : ZFSet.{u}} (hxN : x ∈ N)
    (e : ℕ ≃ {ξ : ZFSet.{u} // ξ ∈ α.toZFSet})
    (hcode : ∀ m n : ℕ,
      ZFSet.pair (m : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet ∈ x ↔ (e m).1 ∈ (e n).1) :
    α.toZFSet ∈ N := by
  let ω : ZFSet.{u} := Ordinal.omega0.toZFSet
  have hωN : ω ∈ N := hN.infinity
  let pred (n : ℕ) : ZFSet.{u} := ω.sep (fun k => ZFSet.pair k (n : Ordinal.{u}).toZFSet ∈ x)
  have hnat_mem : ∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ ω := fun n =>
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
  have hpred_mem_N : ∀ n : ℕ, pred n ∈ N := by
    intro n
    have hnN : (n : Ordinal.{u}).toZFSet ∈ N := hN.trans _ hωN _ (hnat_mem n)
    let p_pred : Fm := FmOps.inst3 2 0 1 FmOps.fmApp
    obtain ⟨b, hbN, hb⟩ := hN.separation p_pred
      (fun k => match k with | 0 => (n : Ordinal.{u}).toZFSet | _ => x)
      (fun k => by cases k <;> simp [hnN, hxN]) ω hωN
    have hbeq : b = pred n := by
      ext k
      rw [hb k, ZFSet.mem_sep]
      refine and_congr_right fun hk => ?_
      dsimp only [p_pred]
      rw [FmOps.inst3, FmOps.sat_rename,
        FmOps.sat_fmApp hN.trans (by simp [Function.comp, cons, hxN])]
      rfl
    exact hbeq ▸ hbN
  -- Formula `fmOrderIso` (vars: 0 = f, 1 = y, 2 = n, 3 = x, 4 = ω)
  let fmOrderIso : Fm :=
    .and (FmOps.inst1 1 FmOps.fmIsOrd)
      (.and (FmOps.ball 0 (FmOps.bex 5 (FmOps.bex 3
          (.and (FmOps.inst3 6 1 5 FmOps.fmApp) (FmOps.inst3 2 1 0 FmOps.fmIsOPair)))))
        (.and (FmOps.ball 4 (FmOps.imp (FmOps.inst3 4 0 3 FmOps.fmApp)
            (FmOps.bex 2 (FmOps.inst3 2 1 0 FmOps.fmApp))))
          (.and (FmOps.ball 1 (FmOps.bex 5
              (.and (FmOps.inst3 5 0 4 FmOps.fmApp) (FmOps.inst3 2 0 1 FmOps.fmApp))))
            (FmOps.ball 4 (FmOps.ball 5 (FmOps.ball 3 (FmOps.ball 4
              (FmOps.imp (.and (FmOps.inst3 4 3 1 FmOps.fmApp) (FmOps.inst3 4 2 0 FmOps.fmApp))
                (FmOps.iff (FmOps.inst3 7 3 2 FmOps.fmApp) (.mem 1 0))))))))))
  have hSat_orderIso : ∀ f y n_z, f ∈ N → y ∈ N → n_z ∈ N →
      (Sat N fmOrderIso (fun k => match k with | 0 => f | 1 => y | 2 => n_z | 3 => x | _ => ω) ↔
        y.IsOrdinal ∧
        (∀ p ∈ f, ∃ k ∈ ω, ∃ b ∈ y, ZFSet.pair k n_z ∈ x ∧ p = ZFSet.pair k b) ∧
        (∀ k ∈ ω, ZFSet.pair k n_z ∈ x → ∃ b ∈ y, ZFSet.pair k b ∈ f) ∧
        (∀ b ∈ y, ∃ k ∈ ω, ZFSet.pair k n_z ∈ x ∧ ZFSet.pair k b ∈ f) ∧
        (∀ k1 ∈ ω, ∀ k2 ∈ ω, ∀ b1 ∈ y, ∀ b2 ∈ y,
          ZFSet.pair k1 b1 ∈ f → ZFSet.pair k2 b2 ∈ f →
          (ZFSet.pair k1 k2 ∈ x ↔ b1 ∈ b2))) := by
    intro f y n_z hfN hyN hnN
    simp only [fmOrderIso, Sat, FmOps.inst1, FmOps.sat_rename]
    rw [FmOps.sat_fmIsOrd hN.trans (by simpa [Function.comp] using hyN)]
    refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    · rw [FmOps.sat_ball hN.trans hfN]
      refine forall₂_congr fun p hp => ?_
      rw [FmOps.sat_bex hN.trans (by simpa [cons] using hωN)]
      refine exists_congr fun k => and_congr_right fun hk => ?_
      rw [FmOps.sat_bex hN.trans (by simpa [cons] using hyN)]
      refine exists_congr fun b => and_congr_right fun hb => ?_
      simp only [Sat, FmOps.inst3, FmOps.sat_rename]
      rw [FmOps.sat_fmApp hN.trans (by simp [Function.comp, cons, hxN]),
        FmOps.sat_fmIsOPair hN.trans (by simp [Function.comp, cons, hN.trans _ hfN _ hp])]
      rfl
    · rw [FmOps.sat_ball hN.trans hωN]
      refine forall₂_congr fun k hk => ?_
      rw [FmOps.sat_imp, FmOps.inst3, FmOps.sat_rename,
        FmOps.sat_fmApp hN.trans (by simp [Function.comp, cons, hxN])]
      refine imp_congr Iff.rfl ?_
      rw [FmOps.sat_bex hN.trans (by simpa [cons] using hyN)]
      refine exists_congr fun b => and_congr_right fun hb => ?_
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hN.trans (by simp [Function.comp, cons, hfN])]
      rfl
    · rw [FmOps.sat_ball hN.trans hyN]
      refine forall₂_congr fun b hb => ?_
      rw [FmOps.sat_bex hN.trans (by simpa [cons] using hωN)]
      refine exists_congr fun k => and_congr_right fun hk => ?_
      simp only [Sat, FmOps.inst3, FmOps.sat_rename]
      rw [FmOps.sat_fmApp hN.trans (by simp [Function.comp, cons, hxN]),
        FmOps.sat_fmApp hN.trans (by simp [Function.comp, cons, hfN])]
      rfl
    · rw [FmOps.sat_ball hN.trans hωN]
      refine forall₂_congr fun k1 hk1 => ?_
      rw [FmOps.sat_ball hN.trans (by simpa [cons] using hωN)]
      refine forall₂_congr fun k2 hk2 => ?_
      rw [FmOps.sat_ball hN.trans (by simpa [cons] using hyN)]
      refine forall₂_congr fun b1 hb1 => ?_
      rw [FmOps.sat_ball hN.trans (by simpa [cons] using hyN)]
      refine forall₂_congr fun b2 hb2 => ?_
      simp only [FmOps.sat_imp, Sat, FmOps.sat_iff, FmOps.inst3, FmOps.sat_rename]
      rw [FmOps.sat_fmApp hN.trans (by simp [Function.comp, cons, hfN]),
        FmOps.sat_fmApp hN.trans (by simp [Function.comp, cons, hfN]),
        FmOps.sat_fmApp hN.trans (by simp [Function.comp, cons, hxN])]
      simp [Function.comp, cons, and_imp]
  have hiso_unique : ∀ (n : ℕ) (f y : ZFSet.{u}),
      y.IsOrdinal →
      (∀ p ∈ f, ∃ k ∈ ω, ∃ b ∈ y, ZFSet.pair k (n : Ordinal.{u}).toZFSet ∈ x ∧ p = ZFSet.pair k b) →
      (∀ k ∈ ω, ZFSet.pair k (n : Ordinal.{u}).toZFSet ∈ x → ∃ b ∈ y, ZFSet.pair k b ∈ f) →
      (∀ b ∈ y, ∃ k ∈ ω, ZFSet.pair k (n : Ordinal.{u}).toZFSet ∈ x ∧ ZFSet.pair k b ∈ f) →
      (∀ k1 ∈ ω, ∀ k2 ∈ ω, ∀ b1 ∈ y, ∀ b2 ∈ y,
        ZFSet.pair k1 b1 ∈ f → ZFSet.pair k2 b2 ∈ f → (ZFSet.pair k1 k2 ∈ x ↔ b1 ∈ b2)) →
      y = (e n).1 := by
    intro n f y hyord _ htot hsurj hord_iso
    have hpt : ∀ (m : ℕ), (e m).1 ∈ (e n).1 → ∀ b ∈ y,
        ZFSet.pair (m : Ordinal.{u}).toZFSet b ∈ f → b = (e m).1 := by
      intro m
      induction m using (InvImage.wf (fun m : ℕ => (e m).1) ZFSet.mem_wf).induction with
      | h m ih =>
        intro hmn b hby hmb
        ext z
        constructor
        · intro hzb
          have hzy : z ∈ y := hyord.mem_trans hzb hby
          obtain ⟨k, hkω, hkn, hkz⟩ := hsurj z hzy
          obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hkω
          obtain ⟨k_nat, rfl⟩ := Ordinal.lt_omega0.mp ha
          have hkm : ZFSet.pair (k_nat : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet ∈ x :=
            (hord_iso _ (hnat_mem k_nat) _ (hnat_mem m) z hzy b hby hkz hmb).mpr hzb
          have hekm : (e k_nat).1 ∈ (e m).1 := (hcode k_nat m).mp hkm
          have hekn : (e k_nat).1 ∈ (e n).1 := ((ZFSet.isOrdinal_toZFSet α).mem (e n).2).mem_trans hekm hmn
          have hzeq : z = (e k_nat).1 := ih k_nat hekm hekn z hzy hkz
          exact hzeq ▸ hekm
        · intro hzm
          have hza : z ∈ α.toZFSet := (ZFSet.isOrdinal_toZFSet α).mem_trans hzm (e m).2
          obtain ⟨k_nat, hk_eq⟩ := e.surjective ⟨z, hza⟩
          have hk_val : (e k_nat).1 = z := congrArg Subtype.val hk_eq
          have hekm : (e k_nat).1 ∈ (e m).1 := hk_val.symm ▸ hzm
          have hekn : (e k_nat).1 ∈ (e n).1 := ((ZFSet.isOrdinal_toZFSet α).mem (e n).2).mem_trans hekm hmn
          obtain ⟨b', hb'y, hkb'⟩ := htot _ (hnat_mem k_nat) ((hcode k_nat n).mpr hekn)
          have hb'eq : b' = (e k_nat).1 := ih k_nat hekm hekn b' hb'y hkb'
          have hkm : ZFSet.pair (k_nat : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet ∈ x :=
            (hcode k_nat m).mpr hekm
          have hb'b : b' ∈ b := (hord_iso _ (hnat_mem k_nat) _ (hnat_mem m) b' hb'y b hby hkb' hmb).mp hkm
          rw [hb'eq, hk_val] at hb'b
          exact hb'b
    ext z
    constructor
    · intro hzy
      obtain ⟨k, hkω, hkn, hkz⟩ := hsurj z hzy
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hkω
      obtain ⟨k_nat, rfl⟩ := Ordinal.lt_omega0.mp ha
      have hekn : (e k_nat).1 ∈ (e n).1 := (hcode k_nat n).mp hkn
      have hzeq : z = (e k_nat).1 := hpt k_nat hekn z hzy hkz
      exact hzeq ▸ hekn
    · intro hzn
      have hza : z ∈ α.toZFSet := (ZFSet.isOrdinal_toZFSet α).mem_trans hzn (e n).2
      obtain ⟨k_nat, hk_eq⟩ := e.surjective ⟨z, hza⟩
      have hk_val : (e k_nat).1 = z := congrArg Subtype.val hk_eq
      have hekn : (e k_nat).1 ∈ (e n).1 := hk_val.symm ▸ hzn
      obtain ⟨b, hby, hkb⟩ := htot _ (hnat_mem k_nat) ((hcode k_nat n).mpr hekn)
      have hbeq : b = (e k_nat).1 := hpt k_nat hekn b hby hkb
      rw [hbeq, hk_val] at hby
      exact hby
  let fmVal : Fm := FmOps.ex fmOrderIso
  let fmPairVal : Fm :=
    FmOps.ex (.and (FmOps.inst3 1 2 0 FmOps.fmIsOPair)
      (FmOps.rename (fun i => match i with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 4) fmVal))
  let graph (n : ℕ) : ZFSet.{u} :=
    ZFSet.range fun k : {k : ℕ // (e k).1 ∈ (e n).1} =>
      ZFSet.pair (k.1 : Ordinal.{u}).toZFSet (e k.1).1
  have hmem_step : ∀ n : ℕ, (e n).1 ∈ N ∧ graph n ∈ N := by
    intro n
    induction n using (InvImage.wf (fun m : ℕ => (e m).1) ZFSet.mem_wf).induction with
    | h n ih =>
      have hval_iff : ∀ k_nat : ℕ, (e k_nat).1 ∈ (e n).1 → ∀ y ∈ N,
          Sat N fmVal (cons y (cons (k_nat : Ordinal.{u}).toZFSet (fun i => match i with | 0 => x | _ => ω))) ↔
          y = (e k_nat).1 := by
        intro k_nat hkn y hyN
        have hkN : (k_nat : Ordinal.{u}).toZFSet ∈ N := hN.trans _ hωN _ (hnat_mem k_nat)
        dsimp only [fmVal]
        rw [FmOps.sat_ex]
        constructor
        · rintro ⟨f, hfN, hf⟩
          have h1 : (cons f (cons y (cons (k_nat : Ordinal.{u}).toZFSet (fun i => match i with | 0 => x | _ => ω)))) =
              (fun i => match i with | 0 => f | 1 => y | 2 => (k_nat : Ordinal.{u}).toZFSet | 3 => x | _ => ω) := by
            funext i; cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i <;> rfl
          rw [h1, hSat_orderIso f y _ hfN hyN hkN] at hf
          exact hiso_unique k_nat f y hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
        · rintro rfl
          refine ⟨graph k_nat, (ih k_nat hkn).2, ?_⟩
          have h1 : (cons (graph k_nat) (cons (e k_nat).1 (cons (k_nat : Ordinal.{u}).toZFSet (fun i => match i with | 0 => x | _ => ω)))) =
              (fun i => match i with | 0 => graph k_nat | 1 => (e k_nat).1 | 2 => (k_nat : Ordinal.{u}).toZFSet | 3 => x | _ => ω) := by
            funext i; cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i <;> rfl
          rw [h1, hSat_orderIso (graph k_nat) (e k_nat).1 _ (ih k_nat hkn).2 (ih k_nat hkn).1 hkN]
          refine ⟨(ZFSet.isOrdinal_toZFSet α).mem (e k_nat).2, ?_, ?_, ?_, ?_⟩
          · intro p hp
            obtain ⟨⟨m, hm⟩, rfl⟩ := ZFSet.mem_range.mp hp
            exact ⟨_, hnat_mem m, (e m).1, hm, (hcode m k_nat).mpr hm, rfl⟩
          · intro k hkω hkk
            obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hkω
            obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp ha
            have hm : (e m).1 ∈ (e k_nat).1 := (hcode m k_nat).mp hkk
            exact ⟨(e m).1, hm, ZFSet.mem_range.mpr ⟨⟨m, hm⟩, rfl⟩⟩
          · intro b hbk
            have hba : b ∈ α.toZFSet := (ZFSet.isOrdinal_toZFSet α).mem_trans hbk (e k_nat).2
            obtain ⟨m, hm_eq⟩ := e.surjective ⟨b, hba⟩
            have hm_val : (e m).1 = b := congrArg Subtype.val hm_eq
            have hmk : (e m).1 ∈ (e k_nat).1 := hm_val.symm ▸ hbk
            exact ⟨_, hnat_mem m, (hcode m k_nat).mpr hmk,
              ZFSet.mem_range.mpr ⟨⟨m, hmk⟩, by rw [hm_val]⟩⟩
          · intro k1 _ k2 _ b1 _ b2 _ h1m h2m
            obtain ⟨⟨m1, _⟩, he1⟩ := ZFSet.mem_range.mp h1m
            obtain ⟨⟨m2, _⟩, he2⟩ := ZFSet.mem_range.mp h2m
            obtain ⟨ek1, eb1⟩ := ZFSet.pair_inj.mp he1
            obtain ⟨ek2, eb2⟩ := ZFSet.pair_inj.mp he2
            rw [← ek1, ← ek2, ← eb1, ← eb2]
            exact hcode m1 m2
      have huniq1 : ∀ k ∈ pred n, ∃! y, y ∈ N ∧
          Sat N fmVal (cons y (cons k (fun i => match i with | 0 => x | _ => ω))) := by
        intro k hk
        obtain ⟨hkω, hkn⟩ := ZFSet.mem_sep.mp hk
        obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hkω
        obtain ⟨k_nat, rfl⟩ := Ordinal.lt_omega0.mp ha
        have hekn : (e k_nat).1 ∈ (e n).1 := (hcode k_nat n).mp hkn
        refine ⟨(e k_nat).1, ⟨(ih k_nat hekn).1, (hval_iff k_nat hekn _ (ih k_nat hekn).1).mpr rfl⟩, ?_⟩
        rintro y ⟨hyN, hsat⟩
        exact (hval_iff k_nat hekn y hyN).mp hsat
      obtain ⟨en_set, hen_N, hen_spec⟩ := hN.replacement fmVal
        (fun i => match i with | 0 => x | _ => ω) (fun i => by cases i <;> simp [hxN, hωN])
        (pred n) (hpred_mem_N n) huniq1
      have hen_eq : en_set = (e n).1 := by
        ext z
        rw [hen_spec z]
        constructor
        · rintro ⟨hzN, k, hk, hsat⟩
          obtain ⟨hkω, hkn⟩ := ZFSet.mem_sep.mp hk
          obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hkω
          obtain ⟨k_nat, rfl⟩ := Ordinal.lt_omega0.mp ha
          have hekn : (e k_nat).1 ∈ (e n).1 := (hcode k_nat n).mp hkn
          rw [(hval_iff k_nat hekn z hzN).mp hsat]
          exact hekn
        · intro hzn
          have hza : z ∈ α.toZFSet := (ZFSet.isOrdinal_toZFSet α).mem_trans hzn (e n).2
          obtain ⟨k_nat, hk_eq⟩ := e.surjective ⟨z, hza⟩
          have hk_val : (e k_nat).1 = z := congrArg Subtype.val hk_eq
          have hekn : (e k_nat).1 ∈ (e n).1 := hk_val.symm ▸ hzn
          refine ⟨hk_val ▸ (ih k_nat hekn).1, (k_nat : Ordinal.{u}).toZFSet,
            ZFSet.mem_sep.mpr ⟨hnat_mem k_nat, (hcode k_nat n).mpr hekn⟩, ?_⟩
          rw [← hk_val]
          exact (hval_iff k_nat hekn _ (ih k_nat hekn).1).mpr rfl
      have hpair_mem_N : ∀ a b, a ∈ N → b ∈ N → ZFSet.pair a b ∈ N := fun a b ha hb => by
        have h1 : ({a} : ZFSet.{u}) ∈ N := by rw [← ZFSet.pair_eq_singleton]; exact hN.pairing a ha a ha
        have h2 : ({a, b} : ZFSet.{u}) ∈ N := hN.pairing a ha b hb
        exact hN.pairing _ h1 _ h2
      have huniq2 : ∀ k ∈ pred n, ∃! p, p ∈ N ∧
          Sat N fmPairVal (cons p (cons k (fun i => match i with | 0 => x | _ => ω))) := by
        intro k hk
        obtain ⟨hkω, hkn⟩ := ZFSet.mem_sep.mp hk
        obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hkω
        obtain ⟨k_nat, rfl⟩ := Ordinal.lt_omega0.mp ha
        have hekn : (e k_nat).1 ∈ (e n).1 := (hcode k_nat n).mp hkn
        have hkN := hN.trans _ hωN _ (hnat_mem k_nat)
        have hpN := hpair_mem_N _ _ hkN (ih k_nat hekn).1
        have hpv : ∀ p ∈ N,
            Sat N fmPairVal (cons p (cons (k_nat : Ordinal.{u}).toZFSet (fun i => match i with | 0 => x | _ => ω))) ↔
            p = ZFSet.pair (k_nat : Ordinal.{u}).toZFSet (e k_nat).1 := by
          intro p hpN'
          dsimp only [fmPairVal]
          rw [FmOps.sat_ex]
          constructor
          · rintro ⟨y, hyN, hp_eq, hvy⟩
            rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hN.trans (by simpa [Function.comp, cons] using hpN')] at hp_eq
            simp only [Function.comp, cons] at hp_eq
            rw [FmOps.sat_rename] at hvy
            have hc : cons y (cons p (cons (k_nat : Ordinal.{u}).toZFSet (fun i => match i with | 0 => x | _ => ω))) ∘
                (fun i => match i with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 4) =
                cons y (cons (k_nat : Ordinal.{u}).toZFSet (fun i => match i with | 0 => x | _ => ω)) := by
              funext i; cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i <;> rfl
            rw [hc] at hvy
            rw [(hval_iff k_nat hekn y hyN).mp hvy] at hp_eq
            exact hp_eq
          · rintro rfl
            refine ⟨(e k_nat).1, (ih k_nat hekn).1, ?_, ?_⟩
            · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hN.trans (by simpa [Function.comp, cons] using hpN')]
              rfl
            · rw [FmOps.sat_rename]
              have hc : cons (e k_nat).1 (cons (ZFSet.pair (k_nat : Ordinal.{u}).toZFSet (e k_nat).1)
                  (cons (k_nat : Ordinal.{u}).toZFSet (fun i => match i with | 0 => x | _ => ω))) ∘
                  (fun i => match i with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 4) =
                  cons (e k_nat).1 (cons (k_nat : Ordinal.{u}).toZFSet (fun i => match i with | 0 => x | _ => ω)) := by
                funext i; cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i <;> rfl
              rw [hc]
              exact (hval_iff k_nat hekn _ (ih k_nat hekn).1).mpr rfl
        exact ⟨_, ⟨hpN, (hpv _ hpN).mpr rfl⟩, fun p ⟨hpN', hs⟩ => (hpv p hpN').mp hs⟩
      obtain ⟨gr_set, hgr_N, hgr_spec⟩ := hN.replacement fmPairVal
        (fun i => match i with | 0 => x | _ => ω) (fun i => by cases i <;> simp [hxN, hωN])
        (pred n) (hpred_mem_N n) huniq2
      have hgr_eq : gr_set = graph n := by
        ext p
        rw [hgr_spec p, ZFSet.mem_range]
        constructor
        · rintro ⟨hpN, k, hk, hsat⟩
          obtain ⟨hkω, hkn⟩ := ZFSet.mem_sep.mp hk
          obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hkω
          obtain ⟨k_nat, rfl⟩ := Ordinal.lt_omega0.mp ha
          have hekn : (e k_nat).1 ∈ (e n).1 := (hcode k_nat n).mp hkn
          dsimp only [fmPairVal] at hsat
          rw [FmOps.sat_ex] at hsat
          rcases hsat with ⟨y, hyN, hp_eq, hvy⟩
          rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hN.trans (by simpa [Function.comp, cons] using hpN)] at hp_eq
          simp only [Function.comp, cons] at hp_eq
          rw [FmOps.sat_rename] at hvy
          have hc : cons y (cons p (cons (k_nat : Ordinal.{u}).toZFSet (fun i => match i with | 0 => x | _ => ω))) ∘
              (fun i => match i with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 4) =
              cons y (cons (k_nat : Ordinal.{u}).toZFSet (fun i => match i with | 0 => x | _ => ω)) := by
            funext i; cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i <;> rfl
          rw [hc] at hvy
          rw [(hval_iff k_nat hekn y hyN).mp hvy] at hp_eq
          exact ⟨⟨k_nat, hekn⟩, hp_eq.symm⟩
        · rintro ⟨⟨k_nat, hekn⟩, rfl⟩
          have hkN := hN.trans _ hωN _ (hnat_mem k_nat)
          have hpN := hpair_mem_N _ _ hkN (ih k_nat hekn).1
          refine ⟨hpN, (k_nat : Ordinal.{u}).toZFSet,
            ZFSet.mem_sep.mpr ⟨hnat_mem k_nat, (hcode k_nat n).mpr hekn⟩, ?_⟩
          dsimp only [fmPairVal]
          rw [FmOps.sat_ex]
          refine ⟨(e k_nat).1, (ih k_nat hekn).1, ?_, ?_⟩
          · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hN.trans (by simpa [Function.comp, cons] using hpN)]
            rfl
          · rw [FmOps.sat_rename]
            have hc : cons (e k_nat).1 (cons (ZFSet.pair (k_nat : Ordinal.{u}).toZFSet (e k_nat).1)
                (cons (k_nat : Ordinal.{u}).toZFSet (fun i => match i with | 0 => x | _ => ω))) ∘
                (fun i => match i with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 4) =
                cons (e k_nat).1 (cons (k_nat : Ordinal.{u}).toZFSet (fun i => match i with | 0 => x | _ => ω)) := by
              funext i; cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i <;> rfl
            rw [hc]
            exact (hval_iff k_nat hekn _ (ih k_nat hekn).1).mpr rfl
      exact ⟨hen_eq ▸ hen_N, hgr_eq ▸ hgr_N⟩
  have hval_all : ∀ k_nat : ℕ, ∀ y ∈ N,
      Sat N fmVal (cons y (cons (k_nat : Ordinal.{u}).toZFSet (fun i => match i with | 0 => x | _ => ω))) ↔
      y = (e k_nat).1 := by
    intro k_nat y hyN
    have hkN := hN.trans _ hωN _ (hnat_mem k_nat)
    dsimp only [fmVal]
    rw [FmOps.sat_ex]
    constructor
    · rintro ⟨f, hfN, hf⟩
      have h1 : (cons f (cons y (cons (k_nat : Ordinal.{u}).toZFSet (fun i => match i with | 0 => x | _ => ω)))) =
          (fun i => match i with | 0 => f | 1 => y | 2 => (k_nat : Ordinal.{u}).toZFSet | 3 => x | _ => ω) := by
        funext i; cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i <;> rfl
      rw [h1, hSat_orderIso f y _ hfN hyN hkN] at hf
      exact hiso_unique k_nat f y hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
    · rintro rfl
      refine ⟨graph k_nat, (hmem_step k_nat).2, ?_⟩
      have h1 : (cons (graph k_nat) (cons (e k_nat).1 (cons (k_nat : Ordinal.{u}).toZFSet (fun i => match i with | 0 => x | _ => ω)))) =
          (fun i => match i with | 0 => graph k_nat | 1 => (e k_nat).1 | 2 => (k_nat : Ordinal.{u}).toZFSet | 3 => x | _ => ω) := by
        funext i; cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i <;> rfl
      rw [h1, hSat_orderIso (graph k_nat) (e k_nat).1 _ (hmem_step k_nat).2 (hmem_step k_nat).1 hkN]
      refine ⟨(ZFSet.isOrdinal_toZFSet α).mem (e k_nat).2, ?_, ?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨⟨m, hm⟩, rfl⟩ := ZFSet.mem_range.mp hp
        exact ⟨_, hnat_mem m, (e m).1, hm, (hcode m k_nat).mpr hm, rfl⟩
      · intro k hkω hkk
        obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hkω
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp ha
        have hm : (e m).1 ∈ (e k_nat).1 := (hcode m k_nat).mp hkk
        exact ⟨(e m).1, hm, ZFSet.mem_range.mpr ⟨⟨m, hm⟩, rfl⟩⟩
      · intro b hbk
        have hba : b ∈ α.toZFSet := (ZFSet.isOrdinal_toZFSet α).mem_trans hbk (e k_nat).2
        obtain ⟨m, hm_eq⟩ := e.surjective ⟨b, hba⟩
        have hm_val : (e m).1 = b := congrArg Subtype.val hm_eq
        have hmk : (e m).1 ∈ (e k_nat).1 := hm_val.symm ▸ hbk
        exact ⟨_, hnat_mem m, (hcode m k_nat).mpr hmk,
          ZFSet.mem_range.mpr ⟨⟨m, hmk⟩, by rw [hm_val]⟩⟩
      · intro k1 _ k2 _ b1 _ b2 _ h1m h2m
        obtain ⟨⟨m1, _⟩, he1⟩ := ZFSet.mem_range.mp h1m
        obtain ⟨⟨m2, _⟩, he2⟩ := ZFSet.mem_range.mp h2m
        obtain ⟨ek1, eb1⟩ := ZFSet.pair_inj.mp he1
        obtain ⟨ek2, eb2⟩ := ZFSet.pair_inj.mp he2
        rw [← ek1, ← ek2, ← eb1, ← eb2]
        exact hcode m1 m2
  have huniq_all : ∀ k ∈ ω, ∃! y, y ∈ N ∧
      Sat N fmVal (cons y (cons k (fun i => match i with | 0 => x | _ => ω))) := by
    intro k hkω
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hkω
    obtain ⟨k_nat, rfl⟩ := Ordinal.lt_omega0.mp ha
    exact ⟨(e k_nat).1, ⟨(hmem_step k_nat).1, (hval_all k_nat _ (hmem_step k_nat).1).mpr rfl⟩,
      fun y ⟨hyN, hs⟩ => (hval_all k_nat y hyN).mp hs⟩
  obtain ⟨aset, haN, ha_spec⟩ := hN.replacement fmVal
    (fun i => match i with | 0 => x | _ => ω) (fun i => by cases i <;> simp [hxN, hωN])
    ω hωN huniq_all
  have ha_eq : aset = α.toZFSet := by
    ext z
    rw [ha_spec z]
    constructor
    · rintro ⟨hzN, k, hkω, hs⟩
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hkω
      obtain ⟨k_nat, rfl⟩ := Ordinal.lt_omega0.mp ha
      rw [(hval_all k_nat z hzN).mp hs]
      exact (e k_nat).2
    · intro hza
      obtain ⟨k_nat, hk_eq⟩ := e.surjective ⟨z, hza⟩
      have hk_val : (e k_nat).1 = z := congrArg Subtype.val hk_eq
      refine ⟨hk_val ▸ (hmem_step k_nat).1, (k_nat : Ordinal.{u}).toZFSet, hnat_mem k_nat, ?_⟩
      rw [← hk_val]
      exact (hval_all k_nat _ (hmem_step k_nat).1).mpr rfl
  exact ha_eq ▸ haN

/-- Inside any transitive model `N` of ZFC, if `α.toZFSet ∈ N`, then the relative
von Neumann stage `V_α^N = {z ∈ N | z.rank < α}` belongs to `N`. -/
theorem vonNeumann_mem_of_ord_mem {N : Set ZFSet.{u}} (hN : IsTransModelZFC N)
    {α : Ordinal.{u}} (hαN : α.toZFSet ∈ N) :
    ∃ A ∈ N, ∀ z ∈ N, z.rank < α → z ∈ A := by
  let relV (o : Ordinal.{u}) : ZFSet.{u} := (ZFSet.vonNeumann o).sep (· ∈ N)
  have hrelV_mem : ∀ o z, z ∈ relV o ↔ z ∈ N ∧ z.rank < o := by
    intro o z
    dsimp only [relV]
    rw [ZFSet.mem_sep, ZFSet.mem_vonNeumann, and_comm]
  have hrelV_rec : ∀ o z, z ∈ relV o ↔ z ∈ N ∧ ∃ ξ < o, z ⊆ relV ξ := by
    intro o z
    rw [hrelV_mem]
    constructor
    · rintro ⟨hzN, hzlt⟩
      refine ⟨hzN, z.rank, hzlt, fun w hw => ?_⟩
      exact (hrelV_mem z.rank w).mpr ⟨hN.trans z hzN w hw, ZFSet.rank_lt_of_mem hw⟩
    · rintro ⟨hzN, ξ, hξo, hsub⟩
      refine ⟨hzN, lt_of_le_of_lt (ZFSet.rank_le_iff.mpr fun w hw => ((hrelV_mem ξ w).mp (hsub hw)).2) hξo⟩
  let fmVSeq : Fm :=
    .and (FmOps.inst2 0 1 FmOps.fmIsFuncOn)
      (FmOps.ball 1 (.all (FmOps.imp (FmOps.inst3 2 1 0 FmOps.fmApp)
        (.all (FmOps.iff (.mem 0 1)
          (FmOps.bex 2 (FmOps.ex (.and (FmOps.inst3 5 1 0 FmOps.fmApp) (FmOps.inst2 2 0 FmOps.fmSubset)))))))))
  have hSat_VSeq : ∀ F o_z, F ∈ N → o_z ∈ N →
      (Sat N fmVSeq (fun k => match k with | 0 => F | _ => o_z) ↔
        FmOps.IsFuncOn o_z F ∧
        ∀ ξ ∈ o_z, ∀ v ∈ N, ZFSet.pair ξ v ∈ F →
          ∀ z ∈ N, z ∈ v ↔ ∃ η ∈ ξ, ∃ u ∈ N, ZFSet.pair η u ∈ F ∧ z ⊆ u) := by
    intro F o_z hFN hoN
    simp only [fmVSeq, Sat, FmOps.inst2, FmOps.sat_rename]
    rw [FmOps.sat_fmIsFuncOn hN.trans (by simpa [Function.comp] using hFN) (by simpa [Function.comp] using hoN)]
    refine and_congr Iff.rfl ?_
    rw [FmOps.sat_ball hN.trans hoN]
    refine forall₂_congr fun ξ hξ => ?_
    simp only [Sat]
    refine forall₂_congr fun v hvN => ?_
    rw [FmOps.sat_imp, FmOps.inst3, FmOps.sat_rename,
      FmOps.sat_fmApp hN.trans (by simp [Function.comp, cons, hFN])]
    refine imp_congr Iff.rfl ?_
    simp only [Sat]
    refine forall₂_congr fun z hzN => ?_
    rw [FmOps.sat_iff]
    refine iff_congr Iff.rfl ?_
    rw [FmOps.sat_bex hN.trans (by simpa [cons] using hN.trans _ hoN _ hξ)]
    refine exists_congr fun η => and_congr_right fun hη => ?_
    rw [FmOps.sat_ex]
    refine exists_congr fun u => and_congr_right fun huN => ?_
    simp only [Sat, FmOps.inst3, FmOps.inst2, FmOps.sat_rename]
    rw [FmOps.sat_fmApp hN.trans (by simp [Function.comp, cons, hFN]),
      FmOps.sat_fmSubset hN.trans (by simp [Function.comp, cons, hzN])]
    rfl
  have hVSeq_unique : ∀ (o : Ordinal.{u}) (F : ZFSet.{u}), F ∈ N →
      FmOps.IsFuncOn o.toZFSet F →
      (∀ ξ ∈ o.toZFSet, ∀ v ∈ N, ZFSet.pair ξ v ∈ F →
        ∀ z ∈ N, z ∈ v ↔ ∃ η ∈ ξ, ∃ u ∈ N, ZFSet.pair η u ∈ F ∧ z ⊆ u) →
      ∀ ξ < o, ∀ v, ZFSet.pair ξ.toZFSet v ∈ F → v = relV ξ := by
    intro o F hFN hfunc hrec ξ
    induction ξ using (wellFounded_lt (α := Ordinal.{u})).induction with
    | h ξ ih =>
      intro hξo v hξv
      have hξm : ξ.toZFSet ∈ o.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hξo
      have hvN : v ∈ N := by
        have hpN := hN.trans F hFN _ hξv
        have hwN := hN.trans _ hpN {ξ.toZFSet, v} (by simp [ZFSet.pair])
        exact hN.trans _ hwN v (by simp)
      ext z
      rw [hrelV_rec]
      constructor
      · intro hzv
        have hzN := hN.trans v hvN z hzv
        obtain ⟨ηz, hηξ, u, huN, hηu, hzu⟩ := (hrec _ hξm v hvN hξv z hzN).mp hzv
        obtain ⟨η, hηlt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hηξ
        have hueq : u = relV η := ih η hηlt (hηlt.trans hξo) u hηu
        exact ⟨hzN, η, hηlt, hueq ▸ hzu⟩
      · rintro ⟨hzN, η, hηlt, hzu⟩
        refine (hrec _ hξm v hvN hξv z hzN).mpr ?_
        have hηo : η.toZFSet ∈ o.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (hηlt.trans hξo)
        obtain ⟨u, hηu, _⟩ := hfunc.2 _ hηo
        have huN : u ∈ N := by
          have hpN := hN.trans F hFN _ hηu
          have hwN := hN.trans _ hpN {η.toZFSet, u} (by simp [ZFSet.pair])
          exact hN.trans _ hwN u (by simp)
        have hueq : u = relV η := ih η hηlt (hηlt.trans hξo) u hηu
        exact ⟨η.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hηlt, u, huN, hηu, hueq.symm ▸ hzu⟩
  let fmIsRelV : Fm :=
    FmOps.ex (FmOps.ex (.and (FmOps.inst2 0 3 FmOps.fmIsSucc)
      (.and (FmOps.inst2 1 0 fmVSeq) (FmOps.inst3 1 3 2 FmOps.fmApp))))
  let fmPairRelV : Fm :=
    FmOps.ex (.and (FmOps.inst3 1 2 0 FmOps.fmIsOPair)
      (FmOps.rename (fun k => match k with | 0 => 0 | _ => 2) fmIsRelV))
  let vSeq (o : Ordinal.{u}) : ZFSet.{u} :=
    ZFSet.range fun ξ : o.toZFSet => ZFSet.pair ξ.1 (relV ξ.1.rank)
  have hvSeq_mem : ∀ (o : Ordinal.{u}) (p : ZFSet.{u}),
      p ∈ vSeq o ↔ ∃ ξ < o, ZFSet.pair ξ.toZFSet (relV ξ) = p := by
    intro o p
    dsimp only [vSeq]
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      exact ⟨ξ, hξ, by rw [Ordinal.rank_toZFSet]⟩
    · rintro ⟨ξ, hξ, rfl⟩
      exact ⟨⟨ξ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ⟩, by rw [Ordinal.rank_toZFSet]⟩
  have hpair_mem_N : ∀ a b, a ∈ N → b ∈ N → ZFSet.pair a b ∈ N := fun a b ha hb => by
    have h1 : ({a} : ZFSet.{u}) ∈ N := by rw [← ZFSet.pair_eq_singleton]; exact hN.pairing a ha a ha
    have h2 : ({a, b} : ZFSet.{u}) ∈ N := hN.pairing a ha b hb
    exact hN.pairing _ h1 _ h2
  have hsucc_mem_N : ∀ a, a ∈ N → insert a a ∈ N := fun a ha => by
    have h1 : ({a} : ZFSet.{u}) ∈ N := by rw [← ZFSet.pair_eq_singleton]; exact hN.pairing a ha a ha
    have h2 : ({a, {a}} : ZFSet.{u}) ∈ N := hN.pairing a ha {a} h1
    have hu : ⋃₀ ({a, {a}} : ZFSet.{u}) ∈ N := hN.union _ h2
    have heq : ⋃₀ ({a, {a}} : ZFSet.{u}) = insert a a := by
      ext z; simp [ZFSet.mem_insert_iff, or_comm]
    exact heq ▸ hu
  have hstep : ∀ o ≤ α, vSeq o ∈ N ∧ relV o ∈ N := by
    intro o
    induction o using (wellFounded_lt (α := Ordinal.{u})).induction with
    | h o ih =>
      intro hoα
      have hoN : o.toZFSet ∈ N := by
        rcases lt_or_eq_of_le hoα with hlt | rfl
        · exact hN.trans _ hαN _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
        · exact hαN
      have hisV_iff : ∀ ξ < o, ∀ v ∈ N,
          Sat N fmIsRelV (cons v (cons ξ.toZFSet (fun _ => ∅))) ↔ v = relV ξ := by
        intro ξ hξo v hvN
        have hξN : ξ.toZFSet ∈ N := hN.trans _ hoN _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξo)
        dsimp only [fmIsRelV]
        rw [FmOps.sat_ex]
        constructor
        · rintro ⟨F, hFN, h1⟩
          rw [FmOps.sat_ex] at h1
          rcases h1 with ⟨s, hsN, hs_eq, hseq, hmem⟩
          rw [FmOps.inst2, FmOps.sat_rename,
            FmOps.sat_fmIsSucc hN.trans (by simpa [Function.comp, cons] using hsN)
              (by simpa [Function.comp, cons] using hξN)] at hs_eq
          simp only [Function.comp, cons] at hs_eq
          rw [FmOps.inst2, FmOps.sat_rename] at hseq
          have hc : (cons s (cons F (cons v (cons ξ.toZFSet fun _ => ∅))) ∘
              fun k => match k with | 0 => 1 | _ => 0) =
              (fun k => match k with | 0 => F | _ => s) := by funext k; cases k <;> rfl
          rw [hc, hSat_VSeq F s hFN hsN] at hseq
          rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hN.trans (by simp [Function.comp, cons, hFN])] at hmem
          simp only [Function.comp, cons] at hmem
          have hseq' : s = (ξ + 1).toZFSet := by rw [Ordinal.toZFSet_add_one]; exact hs_eq
          rw [hseq'] at hseq
          exact hVSeq_unique (ξ + 1) F hFN hseq.1 hseq.2 ξ (Order.lt_succ ξ) v hmem
        · rintro rfl
          have hih := ih ξ hξo (le_of_lt (hξo.trans_le hoα))
          have hpairN := hpair_mem_N ξ.toZFSet (relV ξ) hξN hih.2
          have hsingN : ({ZFSet.pair ξ.toZFSet (relV ξ)} : ZFSet.{u}) ∈ N := by
            rw [← ZFSet.pair_eq_singleton]; exact hN.pairing _ hpairN _ hpairN
          have hF1N : vSeq (ξ + 1) ∈ N := by
            have hu := hN.union _ (hN.pairing _ hih.1 _ hsingN)
            have heq : ⋃₀ ({vSeq ξ, {ZFSet.pair ξ.toZFSet (relV ξ)}} : ZFSet.{u}) = vSeq (ξ + 1) := by
              ext p
              simp only [ZFSet.mem_sUnion, ZFSet.mem_pair, hvSeq_mem]
              constructor
              · rintro ⟨w, rfl | rfl, hp⟩
                · obtain ⟨η, hη, rfl⟩ := (hvSeq_mem ξ p).mp hp
                  exact ⟨η, hη.trans (Order.lt_succ ξ), rfl⟩
                · rw [ZFSet.mem_singleton] at hp
                  exact ⟨ξ, Order.lt_succ ξ, hp.symm⟩
              · rintro ⟨η, hη, rfl⟩
                rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hη
                rcases lt_or_eq_of_le hη with hlt | rfl
                · exact ⟨vSeq ξ, Or.inl rfl, (hvSeq_mem ξ _).mpr ⟨η, hlt, rfl⟩⟩
                · exact ⟨_, Or.inr rfl, by simp⟩
            exact heq ▸ hu
          have hsN : (ξ + 1).toZFSet ∈ N := by rw [Ordinal.toZFSet_add_one]; exact hsucc_mem_N _ hξN
          refine ⟨vSeq (ξ + 1), hF1N, ?_⟩
          rw [FmOps.sat_ex]
          refine ⟨(ξ + 1).toZFSet, hsN, ?_, ?_, ?_⟩
          · rw [FmOps.inst2, FmOps.sat_rename,
              FmOps.sat_fmIsSucc hN.trans (by simpa [Function.comp, cons] using hsN)
                (by simpa [Function.comp, cons] using hξN)]
            simp [Function.comp, cons, Ordinal.toZFSet_add_one]
          · rw [FmOps.inst2, FmOps.sat_rename]
            have hc : (cons (ξ + 1).toZFSet (cons (vSeq (ξ + 1)) (cons (relV ξ) (cons ξ.toZFSet fun _ => ∅))) ∘
                fun k => match k with | 0 => 1 | _ => 0) =
                (fun k => match k with | 0 => vSeq (ξ + 1) | _ => (ξ + 1).toZFSet) := by
              funext k; cases k <;> rfl
            rw [hc, hSat_VSeq _ _ hF1N hsN]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro p hp
              obtain ⟨η, hη, rfl⟩ := (hvSeq_mem _ p).mp hp
              exact ⟨η.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hη, relV η, rfl⟩
            · intro a ha
              obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
              refine ⟨relV η, (hvSeq_mem _ _).mpr ⟨η, hη, rfl⟩, fun w hw => ?_⟩
              obtain ⟨η', _, he⟩ := (hvSeq_mem _ _).mp hw
              obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
              have := Ordinal.toZFSet_injective e1
              subst this; exact e2.symm
            · intro a ha v' _ hav' z hzN
              obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
              obtain ⟨η', _, he⟩ := (hvSeq_mem _ _).mp hav'
              obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
              have := Ordinal.toZFSet_injective e1
              subst this; subst e2
              rw [hrelV_rec]
              simp only [hzN, true_and]
              constructor
              · rintro ⟨ζ, hζη, hzζ⟩
                have hζlt : ζ < ξ + 1 := hζη.trans hη
                have hηle : η' ≤ ξ := Order.lt_succ_iff.mp (by rwa [Order.succ_eq_add_one])
                have hζo : ζ < o := (lt_of_lt_of_le hζη hηle).trans hξo
                have hζN : relV ζ ∈ N := (ih ζ hζo (le_of_lt (hζo.trans_le hoα))).2
                exact ⟨ζ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hζη, relV ζ, hζN,
                  (hvSeq_mem _ _).mpr ⟨ζ, hζlt, rfl⟩, hzζ⟩
              · rintro ⟨ζz, hζη, u, _, hζu, hzu⟩
                obtain ⟨ζ, hζlt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hζη
                obtain ⟨ζ', _, he'⟩ := (hvSeq_mem _ _).mp hζu
                obtain ⟨e1', e2'⟩ := ZFSet.pair_inj.mp he'
                have hζeq : ζ' = ζ := Ordinal.toZFSet_injective e1'
                rw [← e2', hζeq] at hzu
                exact ⟨ζ, hζlt, hzu⟩
          · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hN.trans (by simp [Function.comp, cons, hF1N])]
            exact (hvSeq_mem _ _).mpr ⟨ξ, Order.lt_succ ξ, rfl⟩
      have huniq_p : ∀ a ∈ o.toZFSet, ∃! p, p ∈ N ∧
          Sat N fmPairRelV (cons p (cons a (fun _ => ∅))) := by
        intro a ha
        obtain ⟨ξ, hξo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
        have hih := ih ξ hξo (le_of_lt (hξo.trans_le hoα))
        have hξN := hN.trans _ hoN _ ha
        have hpN := hpair_mem_N ξ.toZFSet (relV ξ) hξN hih.2
        have hiff : ∀ p ∈ N, Sat N fmPairRelV (cons p (cons ξ.toZFSet (fun _ => ∅))) ↔
            p = ZFSet.pair ξ.toZFSet (relV ξ) := by
          intro p hpN'
          dsimp only [fmPairRelV]
          rw [FmOps.sat_ex]
          constructor
          · rintro ⟨v, hvN, hp_eq, hvs⟩
            rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hN.trans (by simpa [Function.comp, cons] using hpN')] at hp_eq
            simp only [Function.comp, cons] at hp_eq
            rw [FmOps.sat_rename] at hvs
            have hvs' : Sat N fmIsRelV (cons v (cons ξ.toZFSet (fun _ => ∅))) := by
              refine (FmOps.sat_congr_lt N fmIsRelV ?_).mp hvs
              intro i hi
              have hmv : FmOps.maxVar fmIsRelV ≤ 2 := by decide
              have hi2 : i < 2 := by omega
              interval_cases i <;> rfl
            rw [(hisV_iff ξ hξo v hvN).mp hvs'] at hp_eq
            exact hp_eq
          · rintro rfl
            refine ⟨relV ξ, hih.2, ?_, ?_⟩
            · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hN.trans (by simpa [Function.comp, cons] using hpN')]
              rfl
            · rw [FmOps.sat_rename]
              refine (FmOps.sat_congr_lt N fmIsRelV ?_).mpr ((hisV_iff ξ hξo _ hih.2).mpr rfl)
              intro i hi
              have hmv : FmOps.maxVar fmIsRelV ≤ 2 := by decide
              have hi2 : i < 2 := by omega
              interval_cases i <;> rfl
        exact ⟨_, ⟨hpN, (hiff _ hpN).mpr rfl⟩, fun p ⟨hpN', hs⟩ => (hiff p hpN').mp hs⟩
      obtain ⟨vs, hvsN, hvs_spec⟩ := hN.replacement fmPairRelV (fun _ => ∅)
        (fun _ => by
          have : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet := by
            rw [← Ordinal.toZFSet_zero]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
          exact hN.trans _ hN.infinity _ this)
        o.toZFSet hoN huniq_p
      have hvs_eq : vs = vSeq o := by
        ext p
        rw [hvs_spec p, hvSeq_mem]
        constructor
        · rintro ⟨hpN, a, ha, hs⟩
          obtain ⟨ξ, hξo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
          dsimp only [fmPairRelV] at hs
          rw [FmOps.sat_ex] at hs
          rcases hs with ⟨v, hvN, hp_eq, hvs⟩
          rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hN.trans (by simpa [Function.comp, cons] using hpN)] at hp_eq
          simp only [Function.comp, cons] at hp_eq
          rw [FmOps.sat_rename] at hvs
          have hvs' : Sat N fmIsRelV (cons v (cons ξ.toZFSet (fun _ => ∅))) := by
            refine (FmOps.sat_congr_lt N fmIsRelV ?_).mp hvs
            intro i hi
            have hmv : FmOps.maxVar fmIsRelV ≤ 2 := by decide
            have hi2 : i < 2 := by omega
            interval_cases i <;> rfl
          rw [(hisV_iff ξ hξo v hvN).mp hvs'] at hp_eq
          exact ⟨ξ, hξo, hp_eq.symm⟩
        · rintro ⟨ξ, hξo, rfl⟩
          have hih := ih ξ hξo (le_of_lt (hξo.trans_le hoα))
          have hξN := hN.trans _ hoN _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξo)
          have hpN := hpair_mem_N ξ.toZFSet (relV ξ) hξN hih.2
          refine ⟨hpN, ξ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hξo, ?_⟩
          dsimp only [fmPairRelV]
          rw [FmOps.sat_ex]
          refine ⟨relV ξ, hih.2, ?_, ?_⟩
          · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hN.trans (by simpa [Function.comp, cons] using hpN)]
            rfl
          · rw [FmOps.sat_rename]
            refine (FmOps.sat_congr_lt N fmIsRelV ?_).mpr ((hisV_iff ξ hξo _ hih.2).mpr rfl)
            intro i hi
            have hmv : FmOps.maxVar fmIsRelV ≤ 2 := by decide
            have hi2 : i < 2 := by omega
            interval_cases i <;> rfl
      have hvSeq_N : vSeq o ∈ N := hvs_eq ▸ hvsN
      let fmPowRelV : Fm :=
        FmOps.ex (.and (FmOps.rename (fun k => match k with | 0 => 0 | _ => 2) fmIsRelV)
          (FmOps.inst2 1 0 FmOps.fmIsPowerset))
      have huniq_pow : ∀ a ∈ o.toZFSet, ∃! w, w ∈ N ∧
          Sat N fmPowRelV (cons w (cons a (fun _ => ∅))) := by
        intro a ha
        obtain ⟨ξ, hξo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
        have hih := ih ξ hξo (le_of_lt (hξo.trans_le hoα))
        obtain ⟨pw, hpwN, hpw_spec⟩ := hN.power (relV ξ) hih.2
        have hiff : ∀ w ∈ N, Sat N fmPowRelV (cons w (cons ξ.toZFSet (fun _ => ∅))) ↔ w = pw := by
          intro w hwN
          dsimp only [fmPowRelV]
          rw [FmOps.sat_ex]
          constructor
          · rintro ⟨v, hvN, hvs, hwp⟩
            rw [FmOps.sat_rename] at hvs
            have hvs' : Sat N fmIsRelV (cons v (cons ξ.toZFSet (fun _ => ∅))) := by
              refine (FmOps.sat_congr_lt N fmIsRelV ?_).mp hvs
              intro i hi
              have hmv : FmOps.maxVar fmIsRelV ≤ 2 := by decide
              have hi2 : i < 2 := by omega
              interval_cases i <;> rfl
            have hveq : v = relV ξ := (hisV_iff ξ hξo v hvN).mp hvs'
            rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsPowerset hN.trans] at hwp
            simp only [Function.comp, cons] at hwp
            subst hveq
            ext z
            rw [hpw_spec z]
            exact ⟨fun hzw => ⟨hN.trans w hwN z hzw, (hwp z (hN.trans w hwN z hzw)).mp hzw⟩,
              fun ⟨hzN, hzs⟩ => (hwp z hzN).mpr hzs⟩
          · rintro rfl
            refine ⟨relV ξ, hih.2, ?_, ?_⟩
            · rw [FmOps.sat_rename]
              refine (FmOps.sat_congr_lt N fmIsRelV ?_).mpr ((hisV_iff ξ hξo _ hih.2).mpr rfl)
              intro i hi
              have hmv : FmOps.maxVar fmIsRelV ≤ 2 := by decide
              have hi2 : i < 2 := by omega
              interval_cases i <;> rfl
            · rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsPowerset hN.trans]
              intro z hzN
              simp only [Function.comp, cons, hpw_spec z, hzN, true_and]
        exact ⟨pw, ⟨hpwN, (hiff pw hpwN).mpr rfl⟩, fun w ⟨hwN, hs⟩ => (hiff w hwN).mp hs⟩
      obtain ⟨fam, hfamN, hfam_spec⟩ := hN.replacement fmPowRelV (fun _ => ∅)
        (fun _ => by
          have : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet := by
            rw [← Ordinal.toZFSet_zero]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
          exact hN.trans _ hN.infinity _ this)
        o.toZFSet hoN huniq_pow
      have hrelV_eq : ⋃₀ fam = relV o := by
        ext z
        rw [ZFSet.mem_sUnion, hrelV_rec]
        constructor
        · rintro ⟨w, hw, hzw⟩
          obtain ⟨hwN, a, ha, hs⟩ := (hfam_spec w).mp hw
          obtain ⟨ξ, hξo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
          dsimp only [fmPowRelV] at hs
          rw [FmOps.sat_ex] at hs
          rcases hs with ⟨v, hvN, hvs, hwp⟩
          rw [FmOps.sat_rename] at hvs
          have hvs' : Sat N fmIsRelV (cons v (cons ξ.toZFSet (fun _ => ∅))) := by
            refine (FmOps.sat_congr_lt N fmIsRelV ?_).mp hvs
            intro i hi
            have hmv : FmOps.maxVar fmIsRelV ≤ 2 := by decide
            have hi2 : i < 2 := by omega
            interval_cases i <;> rfl
          have hveq : v = relV ξ := (hisV_iff ξ hξo v hvN).mp hvs'
          rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsPowerset hN.trans] at hwp
          simp only [Function.comp, cons] at hwp
          have hzN := hN.trans w hwN z hzw
          exact ⟨hzN, ξ, hξo, hveq ▸ (hwp z hzN).mp hzw⟩
        · rintro ⟨hzN, ξ, hξo, hzsub⟩
          have hih := ih ξ hξo (le_of_lt (hξo.trans_le hoα))
          obtain ⟨pw, hpwN, hpw_spec⟩ := hN.power (relV ξ) hih.2
          refine ⟨pw, (hfam_spec pw).mpr ⟨hpwN, ξ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hξo, ?_⟩,
            (hpw_spec z).mpr ⟨hzN, hzsub⟩⟩
          dsimp only [fmPowRelV]
          rw [FmOps.sat_ex]
          refine ⟨relV ξ, hih.2, ?_, ?_⟩
          · rw [FmOps.sat_rename]
            refine (FmOps.sat_congr_lt N fmIsRelV ?_).mpr ((hisV_iff ξ hξo _ hih.2).mpr rfl)
            intro i hi
            have hmv : FmOps.maxVar fmIsRelV ≤ 2 := by decide
            have hi2 : i < 2 := by omega
            interval_cases i <;> rfl
          · rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsPowerset hN.trans]
            intro y hyN
            simp only [Function.comp, cons, hpw_spec y, hyN, true_and]
      exact ⟨hvSeq_N, hrelV_eq ▸ hN.union fam hfamN⟩
  exact ⟨relV α, (hstep α le_rfl).2, fun z hzN hzlt => (hrelV_mem α z).mpr ⟨hzN, hzlt⟩⟩

/-! ## Section 3: General Forcing Framework and Set Forcing ZFC Theorem -/

/-! ### Helper closure properties of `ElemTransModel` transferred from `Set.univ` -/

theorem ElemTransModel.pair_mem (em : ElemTransModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ em.M) (hb : b ∈ em.M) : ZFSet.pair a b ∈ em.M := by
  have h1 : ({a} : ZFSet.{u}) ∈ em.M := by rw [← ZFSet.pair_eq_singleton]; exact em.zfc.pairing a ha a ha
  have h2 : ({a, b} : ZFSet.{u}) ∈ em.M := em.zfc.pairing a ha b hb
  exact em.zfc.pairing _ h1 _ h2

theorem ElemTransModel.prod_mem (em : ElemTransModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ em.M) (hb : b ∈ em.M) : ZFSet.prod a b ∈ em.M := by
  obtain ⟨ea, hea⟩ := em.pi.surjective ⟨a, ha⟩
  obtain ⟨eb, heb⟩ := em.pi.surjective ⟨b, hb⟩
  have ha_eq : (em.pi ea).1 = a := congrArg Subtype.val hea
  have hb_eq : (em.pi eb).1 = b := congrArg Subtype.val heb
  have huniv : Sat Set.univ (FmOps.ex FmOps.fmIsProd)
      (fun n => match n with | 0 => ea.1 | _ => eb.1) := by
    rw [FmOps.sat_ex]
    refine ⟨ZFSet.prod ea.1 eb.1, trivial, ?_⟩
    rw [FmOps.sat_fmIsProd trans_univ trivial trivial trivial]
    rfl
  have hm := (em.sat_iff (FmOps.ex FmOps.fmIsProd)
    (fun n => match n with | 0 => ea | _ => eb)).mpr huniv
  rw [FmOps.sat_ex] at hm
  rcases hm with ⟨p, hpM, hp⟩
  rw [FmOps.sat_fmIsProd em.zfc.trans (by simpa [cons] using hpM)
    (by simp [cons, ha_eq, ha]) (by simp [cons, hb_eq, hb])] at hp
  simp only [cons, ha_eq, hb_eq] at hp
  exact hp ▸ hpM

theorem ElemTransModel.empty_mem (em : ElemTransModel.{u}) : (∅ : ZFSet.{u}) ∈ em.M := by
  have : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet := by
    rw [← Ordinal.toZFSet_zero]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
  exact em.zfc.trans _ em.zfc.infinity _ this

theorem ElemTransModel.union2_mem (em : ElemTransModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ em.M) (hb : b ∈ em.M) : a ∪ b ∈ em.M := by
  have hu := em.zfc.union _ (em.zfc.pairing a ha b hb)
  have heq : ⋃₀ ({a, b} : ZFSet.{u}) = a ∪ b := by ext z; simp
  exact heq ▸ hu

theorem ElemTransModel.sat_of_univ (em : ElemTransModel.{u}) {p : Fm}
    {v : ℕ → ZFSet.{u}} (hv : ∀ n, v n ∈ em.M)
    (h : ∀ w : ℕ → ZFSet.{u}, Sat Set.univ p w) : Sat em.M p v := by
  let ev : ℕ → em.E := fun n => em.pi.symm ⟨v n, hv n⟩
  have heq : (fun n => (em.pi (ev n)).1) = v := by
    funext n; exact congrArg Subtype.val (em.pi.apply_symm_apply _)
  rw [← heq]
  exact (em.sat_iff p ev).mpr (h _)

/-! ### Names, valuation, and canonical check names -/

theorem pair_fst_mem_sUnion_sUnion {σ p τ : ZFSet.{u}} (h : ZFSet.pair σ p ∈ τ) :
    σ ∈ ⋃₀ ⋃₀ τ := by
  rw [ZFSet.mem_sUnion]
  refine ⟨{σ}, ?_, by simp⟩
  rw [ZFSet.mem_sUnion]
  exact ⟨ZFSet.pair σ p, h, by simp [ZFSet.pair]⟩

theorem pair_fst_rank_lt {σ p τ : ZFSet.{u}} (h : ZFSet.pair σ p ∈ τ) :
    σ.rank < τ.rank :=
  (ZFSet.rank_lt_of_mem (pair_fst_mem_sUnion_sUnion h)).trans_le
    ((ZFSet.rank_sUnion_le _).trans (ZFSet.rank_sUnion_le τ))

noncomputable def val (G τ : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun σ : (⋃₀ ⋃₀ τ).sep (fun σ => ∃ p ∈ G, ZFSet.pair σ p ∈ τ) => val G σ.1
termination_by τ.rank
decreasing_by
  exact (ZFSet.rank_lt_of_mem (ZFSet.mem_sep.mp σ.2).1).trans_le
    ((ZFSet.rank_sUnion_le _).trans (ZFSet.rank_sUnion_le τ))

theorem mem_val {G τ y : ZFSet.{u}} :
    y ∈ val G τ ↔ ∃ σ p, p ∈ G ∧ ZFSet.pair σ p ∈ τ ∧ val G σ = y := by
  rw [val, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨σ, hσ⟩, rfl⟩
    obtain ⟨_, p, hpG, hmem⟩ := ZFSet.mem_sep.mp hσ
    exact ⟨σ, p, hpG, hmem, rfl⟩
  · rintro ⟨σ, p, hpG, hmem, rfl⟩
    exact ⟨⟨σ, ZFSet.mem_sep.mpr ⟨pair_fst_mem_sUnion_sUnion hmem, p, hpG, hmem⟩⟩, rfl⟩

theorem val_rank_le (G τ : ZFSet.{u}) : (val G τ).rank ≤ τ.rank := by
  rw [ZFSet.rank_le_iff]
  intro y hy
  obtain ⟨σ, p, _, hmem, rfl⟩ := mem_val.mp hy
  exact (val_rank_le G σ).trans_lt (pair_fst_rank_lt hmem)
termination_by τ.rank
decreasing_by exact pair_fst_rank_lt hmem

noncomputable def check (one x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun y : x => ZFSet.pair (check one y.1) one
termination_by x.rank
decreasing_by exact ZFSet.rank_lt_of_mem y.2

theorem mem_check {one x w : ZFSet.{u}} :
    w ∈ check one x ↔ ∃ y ∈ x, ZFSet.pair (check one y) one = w := by
  rw [check, ZFSet.mem_range]
  exact ⟨fun ⟨⟨y, hy⟩, h⟩ => ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩⟩

theorem val_check {G one : ZFSet.{u}} (h1 : one ∈ G) (x : ZFSet.{u}) :
    val G (check one x) = x := by
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    ext z
    rw [mem_val]
    constructor
    · rintro ⟨σ, p, _, hmem, rfl⟩
      obtain ⟨y, hy, heq⟩ := mem_check.mp hmem
      obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp heq
      rw [ih y hy]
      exact hy
    · intro hz
      exact ⟨check one z, one, h1, mem_check.mpr ⟨z, hz, rfl⟩, ih z hz⟩

/-- Witness table formula for `check`: vars 0 = F, 1 = T, 2 = one. -/
def fmCheckTable : Fm :=
  .and (FmOps.inst1 1 FmOps.fmIsTrans)
    (.and (FmOps.inst2 0 1 FmOps.fmIsFuncOn)
      (FmOps.ball 1 (.all (FmOps.imp (FmOps.inst3 2 1 0 FmOps.fmApp)
        (.and
          (FmOps.ball 0 (FmOps.bex 2 (FmOps.ex
            (.and (FmOps.inst3 5 1 0 FmOps.fmApp) (FmOps.inst3 2 0 7 FmOps.fmIsOPair)))))
          (FmOps.ball 1 (.all (FmOps.imp (FmOps.inst3 4 1 0 FmOps.fmApp)
            (FmOps.inst3 2 0 6 FmOps.fmApp)))))))))

theorem sat_fmCheckTable {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
    {F T one : ZFSet.{u}} (hFM : F ∈ M) (hTM : T ∈ M) :
    Sat M fmCheckTable (fun k => match k with | 0 => F | 1 => T | _ => one) ↔
      T.IsTransitive ∧ FmOps.IsFuncOn T F ∧
      ∀ y ∈ T, ∀ c ∈ M, ZFSet.pair y c ∈ F →
        (∀ w ∈ c, ∃ z ∈ y, ∃ cz ∈ M, ZFSet.pair z cz ∈ F ∧ w = ZFSet.pair cz one) ∧
        (∀ z ∈ y, ∀ cz ∈ M, ZFSet.pair z cz ∈ F → ZFSet.pair cz one ∈ c) := by
  simp only [fmCheckTable, Sat, FmOps.inst1, FmOps.inst2, FmOps.sat_rename]
  rw [FmOps.sat_fmIsTrans hT (by simpa [Function.comp] using hTM),
    FmOps.sat_fmIsFuncOn hT (by simpa [Function.comp] using hFM) (by simpa [Function.comp] using hTM)]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [FmOps.sat_ball hT hTM]
  refine forall₂_congr fun y hy => ?_
  have hyM := hT _ hTM _ hy
  simp only [Sat]
  refine forall₂_congr fun c hcM => ?_
  rw [FmOps.sat_imp, FmOps.inst3, FmOps.sat_rename,
    FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFM])]
  refine imp_congr Iff.rfl ?_
  simp only [Sat]
  refine and_congr ?_ ?_
  · rw [FmOps.sat_ball hT (by simpa [cons] using hcM)]
    refine forall₂_congr fun w hw => ?_
    rw [FmOps.sat_bex hT (by simpa [cons] using hyM)]
    refine exists_congr fun z => and_congr_right fun hz => ?_
    rw [FmOps.sat_ex]
    refine exists_congr fun cz => and_congr_right fun hczM => ?_
    simp only [Sat, FmOps.inst3, FmOps.sat_rename]
    rw [FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFM]),
      FmOps.sat_fmIsOPair hT (by simp [Function.comp, cons, hT _ hcM _ hw])]
    rfl
  · rw [FmOps.sat_ball hT (by simpa [cons] using hyM)]
    refine forall₂_congr fun z hz => ?_
    simp only [Sat]
    refine forall₂_congr fun cz hczM => ?_
    rw [FmOps.sat_imp, FmOps.inst3, FmOps.sat_rename, FmOps.inst3, FmOps.sat_rename,
      FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFM]),
      FmOps.sat_fmApp hT (by simp [Function.comp, cons, hcM])]
    rfl

theorem checkTable_unique {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
    {F T one : ZFSet.{u}} (hFM : F ∈ M) (hTM : T ∈ M)
    (hTab : T.IsTransitive ∧ FmOps.IsFuncOn T F ∧
      ∀ y ∈ T, ∀ c ∈ M, ZFSet.pair y c ∈ F →
        (∀ w ∈ c, ∃ z ∈ y, ∃ cz ∈ M, ZFSet.pair z cz ∈ F ∧ w = ZFSet.pair cz one) ∧
        (∀ z ∈ y, ∀ cz ∈ M, ZFSet.pair z cz ∈ F → ZFSet.pair cz one ∈ c)) :
    ∀ y ∈ T, ∀ c, ZFSet.pair y c ∈ F → c = check one y := by
  intro y
  induction y using ZFSet.mem_wf.induction with
  | h y ih =>
    intro hyT c hyc
    have hcM : c ∈ M := by
      have hpM := hT F hFM _ hyc
      have hwM := hT _ hpM {y, c} (by simp [ZFSet.pair])
      exact hT _ hwM c (by simp)
    obtain ⟨h1, h2⟩ := hTab.2.2 y hyT c hcM hyc
    ext w
    rw [mem_check]
    constructor
    · intro hwc
      obtain ⟨z, hzy, cz, _, hzcz, rfl⟩ := h1 w hwc
      have hzT := hTab.1.mem_trans hzy hyT
      exact ⟨z, hzy, by rw [ih z hzy hzT cz hzcz]⟩
    · rintro ⟨z, hzy, rfl⟩
      have hzT := hTab.1.mem_trans hzy hyT
      obtain ⟨cz, hzcz, _⟩ := hTab.2.1.2 z hzT
      have hczM : cz ∈ M := by
        have hpM := hT F hFM _ hzcz
        have hwM := hT _ hpM {z, cz} (by simp [ZFSet.pair])
        exact hT _ hwM cz (by simp)
      have hczeq : cz = check one z := ih z hzy hzT cz hzcz
      exact hczeq ▸ h2 z hzy cz hczM hzcz

theorem ElemTransModel.check_mem (em : ElemTransModel.{u}) {one x : ZFSet.{u}}
    (h1 : one ∈ em.M) (hx : x ∈ em.M) : check one x ∈ em.M := by
  -- Closed formula with params (0 = one, 1 = x):
  -- `∃ F T c, x ∈ T ∧ fmCheckTable F T one ∧ pair x c ∈ F`
  let q : Fm := FmOps.ex (FmOps.ex (FmOps.ex
    (.and (.mem 4 1) (.and (FmOps.inst3 2 1 3 fmCheckTable) (FmOps.inst3 2 4 0 FmOps.fmApp)))))
  have huniv : ∀ w : ℕ → ZFSet.{u}, Sat Set.univ q w := by
    intro w
    dsimp only [q]
    rw [FmOps.sat_ex]
    let T : ZFSet.{u} := ZFSet.vonNeumann (Order.succ (w 1).rank)
    let F : ZFSet.{u} := ZFSet.range fun y : T => ZFSet.pair y.1 (check (w 0) y.1)
    have hxT : w 1 ∈ T := ZFSet.mem_vonNeumann_succ (w 1)
    refine ⟨F, trivial, ?_⟩
    rw [FmOps.sat_ex]
    refine ⟨T, trivial, ?_⟩
    rw [FmOps.sat_ex]
    refine ⟨check (w 0) (w 1), trivial, hxT, ?_, ?_⟩
    · rw [FmOps.inst3, FmOps.sat_rename]
      have hc : (cons (check (w 0) (w 1)) (cons T (cons F w)) ∘
          fun k => match k with | 0 => 2 | 1 => 1 | _ => 3) =
          (fun k => match k with | 0 => F | 1 => T | _ => w 0) := by
        funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
      rw [hc, sat_fmCheckTable trans_univ trivial trivial]
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · intro a ha b hb
        rw [ZFSet.mem_vonNeumann] at ha ⊢
        exact (ZFSet.rank_lt_of_mem hb).trans ha
      · intro p hp
        obtain ⟨⟨y, hy⟩, rfl⟩ := ZFSet.mem_range.mp hp
        exact ⟨y, hy, check (w 0) y, rfl⟩
      · intro y hy
        refine ⟨check (w 0) y, ZFSet.mem_range.mpr ⟨⟨y, hy⟩, rfl⟩, fun c hc => ?_⟩
        obtain ⟨⟨y', _⟩, he⟩ := ZFSet.mem_range.mp hc
        obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
        subst e1; exact e2.symm
      · intro y hy c _ hyc
        obtain ⟨⟨y', _⟩, he⟩ := ZFSet.mem_range.mp hyc
        obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
        subst e1; subst e2
        constructor
        · intro u hu
          obtain ⟨z, hzy, rfl⟩ := mem_check.mp hu
          have hzT : z ∈ T := by
            rw [ZFSet.mem_vonNeumann] at hy ⊢; exact (ZFSet.rank_lt_of_mem hzy).trans hy
          exact ⟨z, hzy, check (w 0) z, trivial, ZFSet.mem_range.mpr ⟨⟨z, hzT⟩, rfl⟩, rfl⟩
        · intro z hzy cz _ hzcz
          obtain ⟨⟨z', _⟩, he'⟩ := ZFSet.mem_range.mp hzcz
          obtain ⟨e1', e2'⟩ := ZFSet.pair_inj.mp he'
          subst e1'; subst e2'
          exact mem_check.mpr ⟨z', hzy, rfl⟩
    · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp trans_univ trivial]
      exact ZFSet.mem_range.mpr ⟨⟨w 1, hxT⟩, rfl⟩
  have hm := em.sat_of_univ (v := fun n => match n with | 0 => one | _ => x)
    (fun n => by cases n <;> simp [h1, hx]) huniv
  dsimp only [q] at hm
  rw [FmOps.sat_ex] at hm; rcases hm with ⟨F, hFM, hm⟩
  rw [FmOps.sat_ex] at hm; rcases hm with ⟨T, hTM, hm⟩
  rw [FmOps.sat_ex] at hm; rcases hm with ⟨c, hcM, hxT, htab, hmem⟩
  rw [FmOps.inst3, FmOps.sat_rename] at htab
  have hc : (cons c (cons T (cons F fun n => match n with | 0 => one | _ => x)) ∘
      fun k => match k with | 0 => 2 | 1 => 1 | _ => 3) =
      (fun k => match k with | 0 => F | 1 => T | _ => one) := by
    funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
  rw [hc, sat_fmCheckTable em.zfc.trans hFM hTM] at htab
  rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hFM])] at hmem
  simp only [Function.comp, cons] at hmem hxT
  have hceq : c = check one x := checkTable_unique em.zfc.trans hFM hTM htab x hxT c hmem
  exact hceq ▸ hcM

/-- Generic extension `W[G] = {val G τ | τ ∈ W}`. -/
def extModel (W : Set ZFSet.{u}) (G : ZFSet.{u}) : Set ZFSet.{u} :=
  { z : ZFSet.{u} | ∃ τ ∈ W, val G τ = z }

/-! ### Preorders, Filters, and Abstract Compound Forcing -/

structure IsPreorder (P le one : ZFSet.{u}) : Prop where
  le_sub : le ⊆ ZFSet.prod P P
  one_mem : one ∈ P
  refl : ∀ p ∈ P, ZFSet.pair p p ∈ le
  trans : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, ZFSet.pair p q ∈ le → ZFSet.pair q r ∈ le → ZFSet.pair p r ∈ le
  le_one : ∀ p ∈ P, ZFSet.pair p one ∈ le

structure IsFilter (P le one G : ZFSet.{u}) : Prop where
  sub : G ⊆ P
  one_mem : one ∈ G
  up : ∀ p ∈ G, ∀ q ∈ P, ZFSet.pair p q ∈ le → q ∈ G
  compat : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, ZFSet.pair r p ∈ le ∧ ZFSet.pair r q ∈ le

structure IsSetGeneric (W : Set ZFSet.{u}) (P le one G : ZFSet.{u}) : Prop where
  filter : IsFilter P le one G
  meets : ∀ D ∈ W, D ⊆ P → (∀ p ∈ P, ∃ q ∈ D, ZFSet.pair q p ∈ le) → ∃ p ∈ G, p ∈ D

/-- Interleave two assignments: even indices come from `v`, odd indices from `params`. -/
def interleave (v params : ℕ → ZFSet.{u}) (n : ℕ) : ZFSet.{u} :=
  if n % 2 = 0 then v (n / 2) else params (n / 2)

def swapAdj (k : ℕ) : ℕ :=
  if k % 2 = 0 then k + 1 else k - 1

theorem cons_interleave_swapAdj (τ p : ZFSet.{u}) (v params : ℕ → ZFSet.{u}) :
    (cons τ (cons p (interleave v params))) ∘ swapAdj =
      cons p (interleave (cons τ v) params) := by
  funext k
  cases k with
  | zero => simp [Function.comp, swapAdj, cons]
  | succ m =>
    simp only [Function.comp, cons, interleave, swapAdj]
    by_cases hm : m % 2 = 0
    · have hodd : (m + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte, hm, Nat.add_sub_cancel]
      rcases Nat.even_iff.mpr hm with ⟨r, rfl⟩
      cases r with
      | zero => simp [cons]
      | succ j =>
        have h2 : (j + 1 + (j + 1)) / 2 = j + 1 := by omega
        have h3 : (j + j) % 2 = 0 := by omega
        have h4 : (j + j) / 2 = j := by omega
        have h5 : j + 1 + (j + 1) = (j + j) + 2 := by omega
        rw [h2, h5]
        simp [h3, h4]
    · have hev : (m + 1) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte, hm]

theorem cons_cons_interleave_swapAdj (q π z dom P : ZFSet.{u}) (v params : ℕ → ZFSet.{u}) :
    (cons q (cons π (cons z (cons dom (cons P (interleave v params))))) ∘
      fun k => match k with | 0 => 0 | 1 => 1 | m + 2 => swapAdj (m + 2) + 3) =
      cons q (interleave (cons π v) params) := by
  funext k
  cases k with
  | zero => rfl
  | succ k => cases k with
    | zero => rfl
    | succ m =>
      simp only [Function.comp, swapAdj, cons, interleave]
      by_cases hm : (m + 2) % 2 = 0
      · have h1 : (m + 1) % 2 ≠ 0 := by omega
        have h2 : (m + 1) / 2 = m / 2 := by omega
        simp [hm, h1, h2]
      · have h1 : (m + 1) % 2 = 0 := by omega
        simp only [hm, ↓reduceIte, h1]
        cases m with
        | zero => omega
        | succ m' =>
          have hm1 : m' % 2 = 0 := by omega
          have hm2 : (m' + 1 + 1) / 2 = m' / 2 + 1 := by omega
          have hsub : m' + 1 + 2 - 1 = m' + 2 := by omega
          rw [hsub]
          simp [hm1, hm2]

/-- Abstract forcing interface shared by both set forcing (`W_0[G]`) and class forcing (`M_0[G]`). -/
structure AtomicForcing (W : Set ZFSet.{u}) where
  P : Set ZFSet.{u}
  P_sub : P ⊆ W
  le : ZFSet.{u} → ZFSet.{u} → Prop
  one : ZFSet.{u}
  one_mem : one ∈ P
  refl : ∀ p ∈ P, le p p
  trans : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, le p q → le q r → le p r
  le_one : ∀ p ∈ P, le p one
  G : ZFSet.{u}
  G_sub : ∀ p ∈ G, p ∈ P
  G_one : one ∈ G
  G_up : ∀ p ∈ G, ∀ q ∈ P, le p q → q ∈ G
  G_compat : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, le r p ∧ le r q
  G_meets_def : ∀ (d : Fm) (v : ℕ → ZFSet.{u}), (∀ n, v n ∈ W) →
    (∀ p ∈ P, ∃ q ∈ P, le q p ∧ Sat W d (cons q v)) →
    ∃ p ∈ G, Sat W d (cons p v)
  fMem : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop
  fEq : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop
  fMem_mono : ∀ p ∈ P, ∀ q ∈ P, le q p → ∀ τ ∈ W, ∀ σ ∈ W, fMem p τ σ → fMem q τ σ
  fEq_mono : ∀ p ∈ P, ∀ q ∈ P, le q p → ∀ τ ∈ W, ∀ σ ∈ W, fEq p τ σ → fEq q τ σ
  fMem_dense : ∀ p ∈ P, ∀ τ ∈ W, ∀ σ ∈ W,
    (∀ q ∈ P, le q p → ∃ r ∈ P, le r q ∧ fMem r τ σ) → fMem p τ σ
  fEq_dense : ∀ p ∈ P, ∀ τ ∈ W, ∀ σ ∈ W,
    (∀ q ∈ P, le q p → ∃ r ∈ P, le r q ∧ fEq r τ σ) → fEq p τ σ
  atomic_mem_truth : ∀ τ ∈ W, ∀ σ ∈ W, val G τ ∈ val G σ ↔ ∃ p ∈ G, fMem p τ σ
  atomic_eq_truth : ∀ τ ∈ W, ∀ σ ∈ W, val G τ = val G σ ↔ ∃ p ∈ G, fEq p τ σ
  params : ℕ → ZFSet.{u}
  params_mem : ∀ n, params n ∈ W
  fmP : Fm
  fmLe : Fm
  fmFMem : Fm
  fmFEq : Fm
  sat_fmP : ∀ p ∈ W, Sat W fmP (cons p params) ↔ p ∈ P
  sat_fmLe : ∀ q ∈ W, ∀ p ∈ W, Sat W fmLe (cons q (cons p params)) ↔ q ∈ P ∧ p ∈ P ∧ le q p
  sat_fmFMem : ∀ p ∈ W, ∀ τ ∈ W, ∀ σ ∈ W,
    Sat W fmFMem (cons p (cons τ (cons σ params))) ↔ p ∈ P ∧ fMem p τ σ
  sat_fmFEq : ∀ p ∈ W, ∀ τ ∈ W, ∀ σ ∈ W,
    Sat W fmFEq (cons p (cons τ (cons σ params))) ↔ p ∈ P ∧ fEq p τ σ

namespace AtomicForcing

variable {W : Set ZFSet.{u}} (af : AtomicForcing W)

def Forces (p : ZFSet.{u}) : Fm → (ℕ → ZFSet.{u}) → Prop
  | .mem i j, v => af.fMem p (v i) (v j)
  | .eq i j, v => af.fEq p (v i) (v j)
  | .neg φ, v => ∀ q ∈ af.P, af.le q p → ¬ Forces q φ v
  | .and φ ψ, v => Forces p φ v ∧ Forces p ψ v
  | .all φ, v => ∀ τ ∈ W, Forces p φ (cons τ v)

theorem forces_mono {p q : ZFSet.{u}} (hp : p ∈ af.P) (hq : q ∈ af.P) (hqp : af.le q p)
    (φ : Fm) {v : ℕ → ZFSet.{u}} (hv : ∀ n, v n ∈ W) :
    af.Forces p φ v → af.Forces q φ v := by
  induction φ generalizing p q v with
  | mem i j => exact af.fMem_mono p hp q hq hqp (v i) (hv i) (v j) (hv j)
  | eq i j => exact af.fEq_mono p hp q hq hqp (v i) (hv i) (v j) (hv j)
  | neg φ _ =>
    intro h r hr hrq
    exact h r hr (af.trans r hr q hq p hp hrq hqp)
  | and φ ψ ih1 ih2 =>
    rintro ⟨h1, h2⟩
    exact ⟨ih1 hp hq hqp hv h1, ih2 hp hq hqp hv h2⟩
  | all φ ih =>
    intro h τ hτ
    exact ih hp hq hqp (fun n => by cases n <;> simp [cons, hτ, hv]) (h τ hτ)

theorem forces_dense {p : ZFSet.{u}} (hp : p ∈ af.P) (φ : Fm) {v : ℕ → ZFSet.{u}}
    (hv : ∀ n, v n ∈ W) :
    (∀ q ∈ af.P, af.le q p → ∃ r ∈ af.P, af.le r q ∧ af.Forces r φ v) →
    af.Forces p φ v := by
  induction φ generalizing p v with
  | mem i j => exact af.fMem_dense p hp (v i) (hv i) (v j) (hv j)
  | eq i j => exact af.fEq_dense p hp (v i) (hv i) (v j) (hv j)
  | neg φ _ =>
    intro hd q hq hqp hfq
    obtain ⟨r, hr, hrq, hfr⟩ := hd q hq hqp
    exact hfr r hr (af.refl r hr) (af.forces_mono hq hr hrq φ hv hfq)
  | and φ ψ ih1 ih2 =>
    intro hd
    refine ⟨ih1 hp hv fun q hq hqp => ?_, ih2 hp hv fun q hq hqp => ?_⟩
    · obtain ⟨r, hr, hrq, h1, _⟩ := hd q hq hqp; exact ⟨r, hr, hrq, h1⟩
    · obtain ⟨r, hr, hrq, _, h2⟩ := hd q hq hqp; exact ⟨r, hr, hrq, h2⟩
  | all φ ih =>
    intro hd τ hτ
    refine ih hp (fun n => by cases n <;> simp [cons, hτ, hv]) fun q hq hqp => ?_
    obtain ⟨r, hr, hrq, h⟩ := hd q hq hqp
    exact ⟨r, hr, hrq, h τ hτ⟩

def forcesFm : Fm → Fm
  | .mem i j =>
    FmOps.rename (fun k => match k with | 0 => 0 | 1 => 2 * i + 1 | 2 => 2 * j + 1 | m + 3 => 2 * m + 2) af.fmFMem
  | .eq i j =>
    FmOps.rename (fun k => match k with | 0 => 0 | 1 => 2 * i + 1 | 2 => 2 * j + 1 | m + 3 => 2 * m + 2) af.fmFEq
  | .neg φ =>
    .and (FmOps.rename (fun k => match k with | 0 => 0 | m + 1 => 2 * m + 2) af.fmP)
      (.all (FmOps.imp
        (FmOps.rename (fun k => match k with | 0 => 0 | 1 => 1 | m + 2 => 2 * m + 3) af.fmLe)
        (.neg (FmOps.rename (fun k => match k with | 0 => 0 | m + 1 => m + 2) (forcesFm φ)))))
  | .and φ ψ => .and (forcesFm φ) (forcesFm ψ)
  | .all φ =>
    .and (FmOps.rename (fun k => match k with | 0 => 0 | m + 1 => 2 * m + 2) af.fmP)
      (.all (FmOps.rename swapAdj (forcesFm φ)))

theorem sat_forcesFm (φ : Fm) {p : ZFSet.{u}} (hpW : p ∈ W) {v : ℕ → ZFSet.{u}}
    (hv : ∀ n, v n ∈ W) :
    Sat W (af.forcesFm φ) (cons p (interleave v af.params)) ↔ p ∈ af.P ∧ af.Forces p φ v := by
  induction φ generalizing p v with
  | mem i j =>
    dsimp only [forcesFm, Forces]
    rw [FmOps.sat_rename]
    have hc : (cons p (interleave v af.params) ∘
        fun k => match k with | 0 => 0 | 1 => 2 * i + 1 | 2 => 2 * j + 1 | m + 3 => 2 * m + 2) =
        cons p (cons (v i) (cons (v j) af.params)) := by
      funext k
      cases k with
      | zero => rfl
      | succ k => cases k with
        | zero => simp [Function.comp, cons, interleave]
        | succ k => cases k with
          | zero => simp [Function.comp, cons, interleave]
          | succ m =>
            have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
            have h2 : (2 * m + 1) / 2 = m := by omega
            simp [Function.comp, cons, interleave, h1, h2]
    rw [hc, af.sat_fmFMem p hpW (v i) (hv i) (v j) (hv j)]
  | eq i j =>
    dsimp only [forcesFm, Forces]
    rw [FmOps.sat_rename]
    have hc : (cons p (interleave v af.params) ∘
        fun k => match k with | 0 => 0 | 1 => 2 * i + 1 | 2 => 2 * j + 1 | m + 3 => 2 * m + 2) =
        cons p (cons (v i) (cons (v j) af.params)) := by
      funext k
      cases k with
      | zero => rfl
      | succ k => cases k with
        | zero => simp [Function.comp, cons, interleave]
        | succ k => cases k with
          | zero => simp [Function.comp, cons, interleave]
          | succ m =>
            have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
            have h2 : (2 * m + 1) / 2 = m := by omega
            simp [Function.comp, cons, interleave, h1, h2]
    rw [hc, af.sat_fmFEq p hpW (v i) (hv i) (v j) (hv j)]
  | neg φ ih =>
    dsimp only [forcesFm, Forces]
    simp only [Sat, FmOps.sat_rename, FmOps.sat_imp]
    have hcP : (cons p (interleave v af.params) ∘ fun k => match k with | 0 => 0 | m + 1 => 2 * m + 2) =
        cons p af.params := by
      funext k; cases k with
      | zero => rfl
      | succ m =>
        have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * m + 1) / 2 = m := by omega
        simp [Function.comp, cons, interleave, h1, h2]
    rw [hcP, af.sat_fmP p hpW]
    refine and_congr_right fun hpP => ?_
    constructor
    · intro h q hqP hqp hfq
      have hqW := af.P_sub hqP
      have h1 := h q hqW
      have hcLe : (cons q (cons p (interleave v af.params)) ∘
          fun k => match k with | 0 => 0 | 1 => 1 | m + 2 => 2 * m + 3) =
          cons q (cons p af.params) := by
        funext k; cases k with
        | zero => rfl
        | succ k => cases k with
          | zero => rfl
          | succ m =>
            have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
            have h2 : (2 * m + 1) / 2 = m := by omega
            simp [Function.comp, cons, interleave, h1, h2]
      have hcF : (cons q (cons p (interleave v af.params)) ∘
          fun k => match k with | 0 => 0 | m + 1 => m + 2) =
          cons q (interleave v af.params) := by
        funext k; cases k <;> rfl
      rw [hcLe, af.sat_fmLe q hqW p hpW, hcF, ih hqW hv] at h1
      exact h1 ⟨hqP, hpP, hqp⟩ ⟨hqP, hfq⟩
    · intro h q hqW hle hfq
      have hcLe : (cons q (cons p (interleave v af.params)) ∘
          fun k => match k with | 0 => 0 | 1 => 1 | m + 2 => 2 * m + 3) =
          cons q (cons p af.params) := by
        funext k; cases k with
        | zero => rfl
        | succ k => cases k with
          | zero => rfl
          | succ m =>
            have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
            have h2 : (2 * m + 1) / 2 = m := by omega
            simp [Function.comp, cons, interleave, h1, h2]
      have hcF : (cons q (cons p (interleave v af.params)) ∘
          fun k => match k with | 0 => 0 | m + 1 => m + 2) =
          cons q (interleave v af.params) := by
        funext k; cases k <;> rfl
      rw [hcLe, af.sat_fmLe q hqW p hpW] at hle
      rw [hcF, ih hqW hv] at hfq
      exact h q hle.1 hle.2.2 hfq.2
  | and φ ψ ih1 ih2 =>
    dsimp only [forcesFm, Forces]
    simp only [Sat, ih1 hpW hv, ih2 hpW hv]
    tauto
  | all φ ih =>
    dsimp only [forcesFm, Forces]
    simp only [Sat, FmOps.sat_rename]
    have hcP : (cons p (interleave v af.params) ∘ fun k => match k with | 0 => 0 | m + 1 => 2 * m + 2) =
        cons p af.params := by
      funext k; cases k with
      | zero => rfl
      | succ m =>
        have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * m + 1) / 2 = m := by omega
        simp [Function.comp, cons, interleave, h1, h2]
    rw [hcP, af.sat_fmP p hpW]
    refine and_congr_right fun hpP => forall₂_congr fun τ hτ => ?_
    rw [cons_interleave_swapAdj, ih hpW (fun n => by cases n with | zero => exact hτ | succ k => exact hv k)]
    simp [hpP]

theorem truth_lemma (φ : Fm) {v : ℕ → ZFSet.{u}} (hv : ∀ n, v n ∈ W) :
    Sat (extModel W af.G) φ (fun n => val af.G (v n)) ↔ ∃ p ∈ af.G, af.Forces p φ v := by
  induction φ generalizing v with
  | mem i j => exact af.atomic_mem_truth (v i) (hv i) (v j) (hv j)
  | eq i j => exact af.atomic_eq_truth (v i) (hv i) (v j) (hv j)
  | neg φ ih =>
    simp only [Sat, Forces, ih hv]
    constructor
    · intro hnot
      -- Dense subclass: `q ⊩ φ ∨ q ⊩ ¬φ`
      let d : Fm := FmOps.or (af.forcesFm φ) (af.forcesFm (.neg φ))
      have hint_mem : ∀ n, interleave v af.params n ∈ W := fun n => by
        dsimp only [interleave]; split_ifs <;> [exact hv _; exact af.params_mem _]
      have hdense : ∀ p ∈ af.P, ∃ q ∈ af.P, af.le q p ∧ Sat W d (cons q (interleave v af.params)) := by
        intro p hpP
        by_cases hex : ∃ q ∈ af.P, af.le q p ∧ af.Forces q φ v
        · obtain ⟨q, hqP, hqp, hfq⟩ := hex
          refine ⟨q, hqP, hqp, ?_⟩
          dsimp only [d]; rw [FmOps.sat_or]
          exact Or.inl ((af.sat_forcesFm φ (af.P_sub hqP) hv).mpr ⟨hqP, hfq⟩)
        · refine ⟨p, hpP, af.refl p hpP, ?_⟩
          dsimp only [d]; rw [FmOps.sat_or]
          right
          refine (af.sat_forcesFm (.neg φ) (af.P_sub hpP) hv).mpr ⟨hpP, fun q hqP hqp hfq => hex ⟨q, hqP, hqp, hfq⟩⟩
      obtain ⟨p, hpG, hpd⟩ := af.G_meets_def d (interleave v af.params) hint_mem hdense
      have hpW := af.P_sub (af.G_sub p hpG)
      dsimp only [d] at hpd
      rw [FmOps.sat_or, af.sat_forcesFm φ hpW hv, af.sat_forcesFm (.neg φ) hpW hv] at hpd
      rcases hpd with ⟨_, hfp⟩ | ⟨_, hfnp⟩
      · exact (hnot ⟨p, hpG, hfp⟩).elim
      · exact ⟨p, hpG, hfnp⟩
    · rintro ⟨p, hpG, hfnp⟩ ⟨q, hqG, hfq⟩
      obtain ⟨r, hrG, hrp, hrq⟩ := af.G_compat p hpG q hqG
      exact hfnp r (af.G_sub r hrG) hrp (af.forces_mono (af.G_sub q hqG) (af.G_sub r hrG) hrq φ hv hfq)
  | and φ ψ ih1 ih2 =>
    simp only [Sat, Forces, ih1 hv, ih2 hv]
    constructor
    · rintro ⟨⟨p1, hp1G, hf1⟩, ⟨p2, hp2G, hf2⟩⟩
      obtain ⟨r, hrG, hr1, hr2⟩ := af.G_compat p1 hp1G p2 hp2G
      exact ⟨r, hrG,
        af.forces_mono (af.G_sub p1 hp1G) (af.G_sub r hrG) hr1 φ hv hf1,
        af.forces_mono (af.G_sub p2 hp2G) (af.G_sub r hrG) hr2 ψ hv hf2⟩
    · rintro ⟨p, hpG, h1, h2⟩
      exact ⟨⟨p, hpG, h1⟩, ⟨p, hpG, h2⟩⟩
  | all φ ih =>
    simp only [Sat, Forces]
    constructor
    · intro hall
      have hall' : ∀ τ ∈ W, ∃ p ∈ af.G, af.Forces p φ (cons τ v) := by
        intro τ hτ
        have h := hall (val af.G τ) ⟨τ, hτ, rfl⟩
        have heq : cons (val af.G τ) (fun n => val af.G (v n)) = (fun n => val af.G (cons τ v n)) := by
          funext n; cases n <;> rfl
        rw [heq] at h
        exact (ih (fun n => by cases n <;> simp [cons, hτ, hv])).mp h
      -- Dense subclass: `(q ⊩ ∀ x, φ) ∨ (∃ τ, q ⊩ ¬φ(τ))`
      let d : Fm := FmOps.or (af.forcesFm (.all φ))
        (FmOps.ex (FmOps.rename swapAdj (af.forcesFm (.neg φ))))
      have hint_mem : ∀ n, interleave v af.params n ∈ W := fun n => by
        dsimp only [interleave]; split_ifs <;> [exact hv _; exact af.params_mem _]
      have hdense : ∀ p ∈ af.P, ∃ q ∈ af.P, af.le q p ∧ Sat W d (cons q (interleave v af.params)) := by
        intro p hpP
        by_cases hall_p : ∀ τ ∈ W, af.Forces p φ (cons τ v)
        · refine ⟨p, hpP, af.refl p hpP, ?_⟩
          dsimp only [d]; rw [FmOps.sat_or]
          exact Or.inl ((af.sat_forcesFm (.all φ) (af.P_sub hpP) hv).mpr ⟨hpP, hall_p⟩)
        · push_neg at hall_p
          obtain ⟨τ, hτ, hnf⟩ := hall_p
          have hnd : ¬ (∀ q ∈ af.P, af.le q p → ∃ r ∈ af.P, af.le r q ∧ af.Forces r φ (cons τ v)) :=
            fun hd => hnf (af.forces_dense hpP φ (fun n => by cases n <;> simp [cons, hτ, hv]) hd)
          push_neg at hnd
          obtain ⟨q, hqP, hqp, hnq⟩ := hnd
          refine ⟨q, hqP, hqp, ?_⟩
          dsimp only [d]; rw [FmOps.sat_or]
          right
          rw [FmOps.sat_ex]
          refine ⟨τ, hτ, ?_⟩
          rw [FmOps.sat_rename, cons_interleave_swapAdj,
            af.sat_forcesFm (.neg φ) (af.P_sub hqP) (fun n => by cases n <;> simp [cons, hτ, hv])]
          exact ⟨hqP, hnq⟩
      obtain ⟨p, hpG, hpd⟩ := af.G_meets_def d (interleave v af.params) hint_mem hdense
      have hpW := af.P_sub (af.G_sub p hpG)
      dsimp only [d] at hpd
      rw [FmOps.sat_or, af.sat_forcesFm (.all φ) hpW hv, FmOps.sat_ex] at hpd
      rcases hpd with ⟨_, hfp⟩ | ⟨τ, hτ, hfn⟩
      · exact ⟨p, hpG, hfp⟩
      · exfalso
        rw [FmOps.sat_rename, cons_interleave_swapAdj,
          af.sat_forcesFm (.neg φ) hpW (fun n => by cases n <;> simp [cons, hτ, hv])] at hfn
        obtain ⟨q, hqG, hfq⟩ := hall' τ hτ
        obtain ⟨r, hrG, hrp, hrq⟩ := af.G_compat p hpG q hqG
        exact hfn.2 r (af.G_sub r hrG) hrp
          (af.forces_mono (af.G_sub q hqG) (af.G_sub r hrG) hrq φ
            (fun n => by cases n <;> simp [cons, hτ, hv]) hfq)
    · rintro ⟨p, hpG, hf⟩ y ⟨τ, hτ, rfl⟩
      have heq : cons (val af.G τ) (fun n => val af.G (v n)) = (fun n => val af.G (cons τ v n)) := by
        funext n; cases n <;> rfl
      rw [heq]
      exact (ih (fun n => by cases n <;> simp [cons, hτ, hv])).mpr ⟨p, hpG, hf τ hτ⟩

end AtomicForcing

/-! ### Concrete Atomic Set Forcing Relation -/

noncomputable def rankPair (τ σ : ZFSet.{u}) : Ordinal.{u} × Ordinal.{u} :=
  (max τ.rank σ.rank, min τ.rank σ.rank)

theorem rankPair_lt_right {τ π σ : ZFSet.{u}} (h : π.rank < σ.rank) :
    Prod.Lex (· < ·) (· < ·) (rankPair τ π) (rankPair τ σ) := by
  dsimp only [rankPair]
  by_cases hle : σ.rank ≤ τ.rank
  · have h1 : max τ.rank π.rank = τ.rank := max_eq_left (le_of_lt (lt_of_lt_of_le h hle))
    have h2 : max τ.rank σ.rank = τ.rank := max_eq_left hle
    have h3 : min τ.rank π.rank = π.rank := min_eq_right (le_of_lt (lt_of_lt_of_le h hle))
    have h4 : min τ.rank σ.rank = σ.rank := min_eq_right hle
    rw [h1, h2, h3, h4]
    exact Prod.Lex.right _ h
  · have hlt : τ.rank < σ.rank := lt_of_not_ge hle
    have h2 : max τ.rank σ.rank = σ.rank := max_eq_right (le_of_lt hlt)
    rw [h2]
    exact Prod.Lex.left _ _ (max_lt hlt h)

theorem rankPair_lt_left {π τ σ : ZFSet.{u}} (h : π.rank < τ.rank) :
    Prod.Lex (· < ·) (· < ·) (rankPair π σ) (rankPair τ σ) := by
  have hc1 : rankPair π σ = rankPair σ π := by simp [rankPair, max_comm, min_comm]
  have hc2 : rankPair τ σ = rankPair σ τ := by simp [rankPair, max_comm, min_comm]
  rw [hc1, hc2]
  exact rankPair_lt_right h

theorem wf_rankPair :
    WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) (fun x : ZFSet.{u} × ZFSet.{u} => rankPair x.1 x.2)) :=
  InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt)

noncomputable def forcesAtom (P le : ZFSet.{u}) :
    ZFSet.{u} × ZFSet.{u} → (ZFSet.{u} → Prop) × (ZFSet.{u} → Prop) :=
  WellFounded.fix wf_rankPair fun x rec =>
    let τ := x.1
    let σ := x.2
    let fMem (p : ZFSet.{u}) : Prop :=
      p ∈ P ∧ ∀ q ∈ P, ZFSet.pair q p ∈ le →
        ∃ r ∈ P, ZFSet.pair r q ∈ le ∧
          ∃ π s, ∃ (hmem : ZFSet.pair π s ∈ σ), ZFSet.pair r s ∈ le ∧
            (rec (τ, π) (rankPair_lt_right (pair_fst_rank_lt hmem))).2 r
    let fEq (p : ZFSet.{u}) : Prop :=
      p ∈ P ∧
        (∀ π s, (h : ZFSet.pair π s ∈ τ) →
          ∀ q ∈ P, ZFSet.pair q p ∈ le → ZFSet.pair q s ∈ le →
            ∃ r ∈ P, ZFSet.pair r q ∈ le ∧
              (rec (π, σ) (rankPair_lt_left (pair_fst_rank_lt h))).1 r) ∧
        (∀ π s, (h : ZFSet.pair π s ∈ σ) →
          ∀ q ∈ P, ZFSet.pair q p ∈ le → ZFSet.pair q s ∈ le →
            ∃ r ∈ P, ZFSet.pair r q ∈ le ∧
              (rec (π, τ) (by
                have h1 : rankPair π τ = rankPair τ π := by simp [rankPair, max_comm, min_comm]
                change Prod.Lex (· < ·) (· < ·) (rankPair π τ) (rankPair τ σ)
                rw [h1]; exact rankPair_lt_right (pair_fst_rank_lt h))).1 r)
    (fMem, fEq)

def forcesMemSet (P le p τ σ : ZFSet.{u}) : Prop := (forcesAtom P le (τ, σ)).1 p
def forcesEqSet (P le p τ σ : ZFSet.{u}) : Prop := (forcesAtom P le (τ, σ)).2 p

theorem forcesMemSet_iff {P le p τ σ : ZFSet.{u}} :
    forcesMemSet P le p τ σ ↔
      p ∈ P ∧ ∀ q ∈ P, ZFSet.pair q p ∈ le →
        ∃ r ∈ P, ZFSet.pair r q ∈ le ∧
          ∃ π s, ZFSet.pair π s ∈ σ ∧ ZFSet.pair r s ∈ le ∧ forcesEqSet P le r τ π := by
  dsimp only [forcesMemSet, forcesEqSet, forcesAtom]
  rw [WellFounded.fix_eq]
  simp only [exists_prop]

theorem forcesEqSet_iff {P le p τ σ : ZFSet.{u}} :
    forcesEqSet P le p τ σ ↔
      p ∈ P ∧
        (∀ π s, ZFSet.pair π s ∈ τ →
          ∀ q ∈ P, ZFSet.pair q p ∈ le → ZFSet.pair q s ∈ le →
            ∃ r ∈ P, ZFSet.pair r q ∈ le ∧ forcesMemSet P le r π σ) ∧
        (∀ π s, ZFSet.pair π s ∈ σ →
          ∀ q ∈ P, ZFSet.pair q p ∈ le → ZFSet.pair q s ∈ le →
            ∃ r ∈ P, ZFSet.pair r q ∈ le ∧ forcesMemSet P le r π τ) := by
  dsimp only [forcesMemSet, forcesEqSet, forcesAtom]
  rw [WellFounded.fix_eq]

theorem forcesMemSet_mono {P le one : ZFSet.{u}} (hP : IsPreorder P le one)
    {p q τ σ : ZFSet.{u}} (hq : q ∈ P) (hqp : ZFSet.pair q p ∈ le) :
    forcesMemSet P le p τ σ → forcesMemSet P le q τ σ := by
  intro h
  rw [forcesMemSet_iff] at h ⊢
  refine ⟨hq, fun q' hq' hq'q => h.2 q' hq' (hP.trans q' hq' q hq p h.1 hq'q hqp)⟩

theorem forcesEqSet_mono {P le one : ZFSet.{u}} (hP : IsPreorder P le one)
    {p q τ σ : ZFSet.{u}} (hq : q ∈ P) (hqp : ZFSet.pair q p ∈ le) :
    forcesEqSet P le p τ σ → forcesEqSet P le q τ σ := by
  intro h
  rw [forcesEqSet_iff] at h ⊢
  refine ⟨hq,
    fun π s hmem q' hq' hq'q hq's => h.2.1 π s hmem q' hq' (hP.trans q' hq' q hq p h.1 hq'q hqp) hq's,
    fun π s hmem q' hq' hq'q hq's => h.2.2 π s hmem q' hq' (hP.trans q' hq' q hq p h.1 hq'q hqp) hq's⟩

theorem forcesMemSet_dense {P le one : ZFSet.{u}} (hP : IsPreorder P le one)
    {p τ σ : ZFSet.{u}} (hp : p ∈ P)
    (hd : ∀ q ∈ P, ZFSet.pair q p ∈ le → ∃ r ∈ P, ZFSet.pair r q ∈ le ∧ forcesMemSet P le r τ σ) :
    forcesMemSet P le p τ σ := by
  rw [forcesMemSet_iff]
  refine ⟨hp, fun q hq hqp => ?_⟩
  obtain ⟨r, hr, hrq, hfr⟩ := hd q hq hqp
  rw [forcesMemSet_iff] at hfr
  obtain ⟨r', hr', hr'r, π, s, hmem, hr's, hfeq⟩ := hfr.2 r hr (hP.refl r hr)
  exact ⟨r', hr', hP.trans r' hr' r hr q hq hr'r hrq, π, s, hmem, hr's, hfeq⟩

theorem forcesEqSet_dense {P le one : ZFSet.{u}} (hP : IsPreorder P le one)
    {p τ σ : ZFSet.{u}} (hp : p ∈ P)
    (hd : ∀ q ∈ P, ZFSet.pair q p ∈ le → ∃ r ∈ P, ZFSet.pair r q ∈ le ∧ forcesEqSet P le r τ σ) :
    forcesEqSet P le p τ σ := by
  rw [forcesEqSet_iff]
  refine ⟨hp, fun π s hmem q hq hqp hqs => ?_, fun π s hmem q hq hqp hqs => ?_⟩
  · obtain ⟨r, hr, hrq, hfr⟩ := hd q hq hqp
    rw [forcesEqSet_iff] at hfr
    have hrs : ZFSet.pair r s ∈ le := by
      have hsP : s ∈ P := (ZFSet.pair_mem_prod.mp (hP.le_sub hqs)).2
      exact hP.trans r hr q hq s hsP hrq hqs
    obtain ⟨r', hr', hr'r, hfm⟩ := hfr.2.1 π s hmem r hr (hP.refl r hr) hrs
    exact ⟨r', hr', hP.trans r' hr' r hr q hq hr'r hrq, hfm⟩
  · obtain ⟨r, hr, hrq, hfr⟩ := hd q hq hqp
    rw [forcesEqSet_iff] at hfr
    have hrs : ZFSet.pair r s ∈ le := by
      have hsP : s ∈ P := (ZFSet.pair_mem_prod.mp (hP.le_sub hqs)).2
      exact hP.trans r hr q hq s hsP hrq hqs
    obtain ⟨r', hr', hr'r, hfm⟩ := hfr.2.2 π s hmem r hr (hP.refl r hr) hrs
    exact ⟨r', hr', hP.trans r' hr' r hr q hq hr'r hrq, hfm⟩

/-! ### First-order definability of `forcesMemSet` and `forcesEqSet` -/

/-- `pair (v 1) (pair (v 2) (v 3)) ∈ v 0` (assuming `M` closed under pairing). -/
def fmTriple : Fm :=
  FmOps.ex (.and (FmOps.inst3 0 3 4 FmOps.fmIsOPair) (FmOps.inst3 1 2 0 FmOps.fmApp))

theorem sat_fmTriple {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
    (hPair : ∀ a ∈ M, ∀ b ∈ M, ZFSet.pair a b ∈ M)
    {v : ℕ → ZFSet.{u}} (h0 : v 0 ∈ M) (h2 : v 2 ∈ M) (h3 : v 3 ∈ M) :
    Sat M fmTriple v ↔ ZFSet.pair (v 1) (ZFSet.pair (v 2) (v 3)) ∈ v 0 := by
  dsimp only [fmTriple]
  rw [FmOps.sat_ex]
  constructor
  · rintro ⟨u, huM, heq, hmem⟩
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hT (by simpa [Function.comp, cons] using huM)] at heq
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simpa [Function.comp, cons] using h0)] at hmem
    simp only [Function.comp, cons] at heq hmem
    exact heq ▸ hmem
  · intro h
    refine ⟨ZFSet.pair (v 2) (v 3), hPair _ h2 _ h3, ?_, ?_⟩
    · rw [FmOps.inst3, FmOps.sat_rename,
        FmOps.sat_fmIsOPair hT (by simpa [Function.comp, cons] using hPair _ h2 _ h3)]
      rfl
    · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simpa [Function.comp, cons] using h0)]
      exact h

/-- `fmForcesTable`: vars 0 = S_mem, 1 = S_eq, 2 = T, 3 = P, 4 = le. -/
def fmForcesTable : Fm :=
  -- Subformula for one direction of `S_eq` (vars: 0 = σ, 1 = τ, 2 = p, 3 = S_mem, 4 = S_eq, 5 = T, 6 = P, 7 = le):
  -- `∀ π ∈ T, ∀ s ∈ P, pair π s ∈ τ → ∀ q ∈ P, pair q p ∈ le → pair q s ∈ le → ∃ r ∈ P, pair r q ∈ le ∧ triple S_mem r π σ`
  let eqDir (tIdx sIdx : ℕ) : Fm :=
    FmOps.ball 5 (FmOps.ball 7
      (FmOps.imp (FmOps.inst3 (tIdx + 2) 1 0 FmOps.fmApp)
        (FmOps.ball 8
          (FmOps.imp (.and (FmOps.inst3 10 0 5 FmOps.fmApp) (FmOps.inst3 10 0 1 FmOps.fmApp))
            (FmOps.bex 9
              (.and (FmOps.inst3 11 0 1 FmOps.fmApp)
                (FmOps.inst4 7 0 3 (sIdx + 4) fmTriple)))))))
  .and (FmOps.inst1 2 FmOps.fmIsTrans)
    (FmOps.ball 3 (FmOps.ball 3 (FmOps.ball 4
      (.and
        (FmOps.iff (FmOps.inst4 3 2 1 0 fmTriple)
          (FmOps.ball 6
            (FmOps.imp (FmOps.inst3 8 0 3 FmOps.fmApp)
              (FmOps.bex 7
                (.and (FmOps.inst3 9 0 1 FmOps.fmApp)
                  (FmOps.bex 7 (FmOps.bex 9
                    (.and (FmOps.inst3 4 1 0 FmOps.fmApp)
                      (.and (FmOps.inst3 11 2 0 FmOps.fmApp)
                        (FmOps.inst4 8 2 5 1 fmTriple))))))))))
        (FmOps.iff (FmOps.inst4 4 2 1 0 fmTriple)
          (.and (eqDir 1 0) (eqDir 0 1)))))))

theorem sat_fmForcesTable {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
    (hPair : ∀ a ∈ M, ∀ b ∈ M, ZFSet.pair a b ∈ M)
    {Sm Se T P le : ZFSet.{u}}
    (hSm : Sm ∈ M) (hSe : Se ∈ M) (hTM : T ∈ M) (hPM : P ∈ M) (hleM : le ∈ M) :
    Sat M fmForcesTable (fun k => match k with | 0 => Sm | 1 => Se | 2 => T | 3 => P | _ => le) ↔
      T.IsTransitive ∧
      ∀ p ∈ P, ∀ τ ∈ T, ∀ σ ∈ T,
        (ZFSet.pair p (ZFSet.pair τ σ) ∈ Sm ↔
          ∀ q ∈ P, ZFSet.pair q p ∈ le →
            ∃ r ∈ P, ZFSet.pair r q ∈ le ∧
              ∃ π ∈ T, ∃ s ∈ P, ZFSet.pair π s ∈ σ ∧ ZFSet.pair r s ∈ le ∧
                ZFSet.pair r (ZFSet.pair τ π) ∈ Se) ∧
        (ZFSet.pair p (ZFSet.pair τ σ) ∈ Se ↔
          (∀ π ∈ T, ∀ s ∈ P, ZFSet.pair π s ∈ τ →
            ∀ q ∈ P, ZFSet.pair q p ∈ le → ZFSet.pair q s ∈ le →
              ∃ r ∈ P, ZFSet.pair r q ∈ le ∧ ZFSet.pair r (ZFSet.pair π σ) ∈ Sm) ∧
          (∀ π ∈ T, ∀ s ∈ P, ZFSet.pair π s ∈ σ →
            ∀ q ∈ P, ZFSet.pair q p ∈ le → ZFSet.pair q s ∈ le →
              ∃ r ∈ P, ZFSet.pair r q ∈ le ∧ ZFSet.pair r (ZFSet.pair π τ) ∈ Sm)) := by
  dsimp only [fmForcesTable]
  simp only [Sat, FmOps.inst1, FmOps.sat_rename]
  rw [FmOps.sat_fmIsTrans hT (by simpa [Function.comp] using hTM)]
  refine and_congr Iff.rfl ?_
  rw [FmOps.sat_ball hT hPM]
  refine forall₂_congr fun p hpP => ?_
  rw [FmOps.sat_ball hT (by simpa [cons] using hTM)]
  refine forall₂_congr fun τ hτT => ?_
  have hτM := hT _ hTM _ hτT
  rw [FmOps.sat_ball hT (by simpa [cons] using hTM)]
  refine forall₂_congr fun σ hσT => ?_
  have hσM := hT _ hTM _ hσT
  simp only [Sat, FmOps.sat_iff]
  refine and_congr ?_ ?_
  · rw [FmOps.inst4, FmOps.sat_rename,
      sat_fmTriple hT hPair (by simp [Function.comp, cons, hSm])
        (by simp [Function.comp, cons, hτM]) (by simp [Function.comp, cons, hσM])]
    refine iff_congr Iff.rfl ?_
    rw [FmOps.sat_ball hT (by simpa [cons] using hPM)]
    refine forall₂_congr fun q hqP => ?_
    rw [FmOps.sat_imp, FmOps.inst3, FmOps.sat_rename,
      FmOps.sat_fmApp hT (by simp [Function.comp, cons, hleM])]
    refine imp_congr Iff.rfl ?_
    rw [FmOps.sat_bex hT (by simpa [cons] using hPM)]
    refine exists_congr fun r => and_congr_right fun hrP => ?_
    simp only [Sat, FmOps.inst3, FmOps.sat_rename]
    rw [FmOps.sat_fmApp hT (by simp [Function.comp, cons, hleM])]
    refine and_congr Iff.rfl ?_
    rw [FmOps.sat_bex hT (by simpa [cons] using hTM)]
    refine exists_congr fun π => and_congr_right fun hπT => ?_
    have hπM := hT _ hTM _ hπT
    rw [FmOps.sat_bex hT (by simpa [cons] using hPM)]
    refine exists_congr fun s => and_congr_right fun hsP => ?_
    simp only [Sat, FmOps.inst3, FmOps.inst4, FmOps.sat_rename]
    rw [FmOps.sat_fmApp hT (by simp [Function.comp, cons, hσM]),
      FmOps.sat_fmApp hT (by simp [Function.comp, cons, hleM]),
      sat_fmTriple hT hPair (by simp [Function.comp, cons, hSe])
        (by simp [Function.comp, cons, hτM]) (by simp [Function.comp, cons, hπM])]
    rfl
  · rw [FmOps.inst4, FmOps.sat_rename,
      sat_fmTriple hT hPair (by simp [Function.comp, cons, hSe])
        (by simp [Function.comp, cons, hτM]) (by simp [Function.comp, cons, hσM])]
    refine iff_congr Iff.rfl (and_congr ?_ ?_)
    · rw [FmOps.sat_ball hT (by simpa [cons] using hTM)]
      refine forall₂_congr fun π hπT => ?_
      have hπM := hT _ hTM _ hπT
      rw [FmOps.sat_ball hT (by simpa [cons] using hPM)]
      refine forall₂_congr fun s hsP => ?_
      rw [FmOps.sat_imp, FmOps.inst3, FmOps.sat_rename,
        FmOps.sat_fmApp hT (by simp [Function.comp, cons, hτM])]
      refine imp_congr Iff.rfl ?_
      rw [FmOps.sat_ball hT (by simpa [cons] using hPM)]
      refine forall₂_congr fun q hqP => ?_
      rw [FmOps.sat_imp]
      have hpre : Sat M ((FmOps.inst3 10 0 5 FmOps.fmApp).and (FmOps.inst3 10 0 1 FmOps.fmApp))
          (cons q (cons s (cons π (cons σ (cons τ (cons p fun k =>
            match k with | 0 => Sm | 1 => Se | 2 => T | 3 => P | _ => le)))))) ↔
          ZFSet.pair q p ∈ le ∧ ZFSet.pair q s ∈ le := by
        simp only [Sat, FmOps.inst3, FmOps.sat_rename]
        rw [FmOps.sat_fmApp hT (by simp [Function.comp, cons, hleM]),
          FmOps.sat_fmApp hT (by simp [Function.comp, cons, hleM])]
        rfl
      have hpost : Sat M (FmOps.bex 9 ((FmOps.inst3 11 0 1 FmOps.fmApp).and (FmOps.inst4 7 0 3 4 fmTriple)))
          (cons q (cons s (cons π (cons σ (cons τ (cons p fun k =>
            match k with | 0 => Sm | 1 => Se | 2 => T | 3 => P | _ => le)))))) ↔
          ∃ r ∈ P, ZFSet.pair r q ∈ le ∧ ZFSet.pair r (ZFSet.pair π σ) ∈ Sm := by
        rw [FmOps.sat_bex hT (by simpa [cons] using hPM)]
        refine exists_congr fun r => and_congr_right fun hrP => ?_
        simp only [Sat, FmOps.inst3, FmOps.inst4, FmOps.sat_rename]
        rw [FmOps.sat_fmApp hT (by simp [Function.comp, cons, hleM]),
          sat_fmTriple hT hPair (by simp [Function.comp, cons, hSm])
            (by simp [Function.comp, cons, hπM]) (by simp [Function.comp, cons, hσM])]
        rfl
      rw [hpre, hpost, and_imp]
    · rw [FmOps.sat_ball hT (by simpa [cons] using hTM)]
      refine forall₂_congr fun π hπT => ?_
      have hπM := hT _ hTM _ hπT
      rw [FmOps.sat_ball hT (by simpa [cons] using hPM)]
      refine forall₂_congr fun s hsP => ?_
      rw [FmOps.sat_imp, FmOps.inst3, FmOps.sat_rename,
        FmOps.sat_fmApp hT (by simp [Function.comp, cons, hσM])]
      refine imp_congr Iff.rfl ?_
      rw [FmOps.sat_ball hT (by simpa [cons] using hPM)]
      refine forall₂_congr fun q hqP => ?_
      rw [FmOps.sat_imp]
      have hpre : Sat M ((FmOps.inst3 10 0 5 FmOps.fmApp).and (FmOps.inst3 10 0 1 FmOps.fmApp))
          (cons q (cons s (cons π (cons σ (cons τ (cons p fun k =>
            match k with | 0 => Sm | 1 => Se | 2 => T | 3 => P | _ => le)))))) ↔
          ZFSet.pair q p ∈ le ∧ ZFSet.pair q s ∈ le := by
        simp only [Sat, FmOps.inst3, FmOps.sat_rename]
        rw [FmOps.sat_fmApp hT (by simp [Function.comp, cons, hleM]),
          FmOps.sat_fmApp hT (by simp [Function.comp, cons, hleM])]
        rfl
      have hpost : Sat M (FmOps.bex 9 ((FmOps.inst3 11 0 1 FmOps.fmApp).and (FmOps.inst4 7 0 3 5 fmTriple)))
          (cons q (cons s (cons π (cons σ (cons τ (cons p fun k =>
            match k with | 0 => Sm | 1 => Se | 2 => T | 3 => P | _ => le)))))) ↔
          ∃ r ∈ P, ZFSet.pair r q ∈ le ∧ ZFSet.pair r (ZFSet.pair π τ) ∈ Sm := by
        rw [FmOps.sat_bex hT (by simpa [cons] using hPM)]
        refine exists_congr fun r => and_congr_right fun hrP => ?_
        simp only [Sat, FmOps.inst3, FmOps.inst4, FmOps.sat_rename]
        rw [FmOps.sat_fmApp hT (by simp [Function.comp, cons, hleM]),
          sat_fmTriple hT hPair (by simp [Function.comp, cons, hSm])
            (by simp [Function.comp, cons, hπM]) (by simp [Function.comp, cons, hτM])]
        rfl
      rw [hpre, hpost, and_imp]

theorem forcesTable_unique {Sm Se T P le : ZFSet.{u}} (hle_sub : le ⊆ ZFSet.prod P P)
    (hTab : T.IsTransitive ∧
      ∀ p ∈ P, ∀ τ ∈ T, ∀ σ ∈ T,
        (ZFSet.pair p (ZFSet.pair τ σ) ∈ Sm ↔
          ∀ q ∈ P, ZFSet.pair q p ∈ le →
            ∃ r ∈ P, ZFSet.pair r q ∈ le ∧
              ∃ π ∈ T, ∃ s ∈ P, ZFSet.pair π s ∈ σ ∧ ZFSet.pair r s ∈ le ∧
                ZFSet.pair r (ZFSet.pair τ π) ∈ Se) ∧
        (ZFSet.pair p (ZFSet.pair τ σ) ∈ Se ↔
          (∀ π ∈ T, ∀ s ∈ P, ZFSet.pair π s ∈ τ →
            ∀ q ∈ P, ZFSet.pair q p ∈ le → ZFSet.pair q s ∈ le →
              ∃ r ∈ P, ZFSet.pair r q ∈ le ∧ ZFSet.pair r (ZFSet.pair π σ) ∈ Sm) ∧
          (∀ π ∈ T, ∀ s ∈ P, ZFSet.pair π s ∈ σ →
            ∀ q ∈ P, ZFSet.pair q p ∈ le → ZFSet.pair q s ∈ le →
              ∃ r ∈ P, ZFSet.pair r q ∈ le ∧ ZFSet.pair r (ZFSet.pair π τ) ∈ Sm))) :
    ∀ x : ZFSet.{u} × ZFSet.{u}, x.1 ∈ T → x.2 ∈ T → ∀ p ∈ P,
      (ZFSet.pair p (ZFSet.pair x.1 x.2) ∈ Sm ↔ forcesMemSet P le p x.1 x.2) ∧
      (ZFSet.pair p (ZFSet.pair x.1 x.2) ∈ Se ↔ forcesEqSet P le p x.1 x.2) := by
  intro x
  induction x using wf_rankPair.induction with
  | h x ih =>
    rcases x with ⟨τ, σ⟩
    intro hτT hσT p hpP
    have hmem_T : ∀ {a b c}, c ∈ T → ZFSet.pair a b ∈ c → a ∈ T := fun {a b c} hc hab =>
      hTab.1.mem_trans (by simp : a ∈ ({a} : ZFSet.{u}))
        (hTab.1.mem_trans (by simp [ZFSet.pair] : ({a} : ZFSet.{u}) ∈ ZFSet.pair a b)
          (hTab.1.mem_trans hab hc))
    obtain ⟨h1, h2⟩ := hTab.2 p hpP τ hτT σ hσT
    constructor
    · rw [h1, forcesMemSet_iff]
      simp only [hpP, true_and]
      refine forall₂_congr fun q hqP => imp_congr Iff.rfl (exists_congr fun r => and_congr_right fun hrP =>
        and_congr_right fun _ => ?_)
      constructor
      · rintro ⟨π, hπT, s, hsP, hmem, hrs, hse⟩
        exact ⟨π, s, hmem, hrs, (ih (τ, π) (rankPair_lt_right (pair_fst_rank_lt hmem)) hτT hπT r hrP).2.mp hse⟩
      · rintro ⟨π, s, hmem, hrs, hfe⟩
        have hπT := hmem_T hσT hmem
        have hsP := (ZFSet.pair_mem_prod.mp (hle_sub hrs)).2
        exact ⟨π, hπT, s, hsP, hmem, hrs, (ih (τ, π) (rankPair_lt_right (pair_fst_rank_lt hmem)) hτT hπT r hrP).2.mpr hfe⟩
    · rw [h2, forcesEqSet_iff]
      simp only [hpP, true_and]
      refine and_congr ?_ ?_
      · constructor
        · intro H π s hmem q hqP hqp hqs
          have hπT := hmem_T hτT hmem
          have hsP := (ZFSet.pair_mem_prod.mp (hle_sub hqs)).2
          obtain ⟨r, hrP, hrq, hsm⟩ := H π hπT s hsP hmem q hqP hqp hqs
          exact ⟨r, hrP, hrq, (ih (π, σ) (rankPair_lt_left (pair_fst_rank_lt hmem)) hπT hσT r hrP).1.mp hsm⟩
        · intro H π hπT s hsP hmem q hqP hqp hqs
          obtain ⟨r, hrP, hrq, hfm⟩ := H π s hmem q hqP hqp hqs
          exact ⟨r, hrP, hrq, (ih (π, σ) (rankPair_lt_left (pair_fst_rank_lt hmem)) hπT hσT r hrP).1.mpr hfm⟩
      · constructor
        · intro H π s hmem q hqP hqp hqs
          have hπT := hmem_T hσT hmem
          have hsP := (ZFSet.pair_mem_prod.mp (hle_sub hqs)).2
          obtain ⟨r, hrP, hrq, hsm⟩ := H π hπT s hsP hmem q hqP hqp hqs
          have hlt : Prod.Lex (· < ·) (· < ·) (rankPair π τ) (rankPair τ σ) := by
            have hc : rankPair π τ = rankPair τ π := by simp [rankPair, max_comm, min_comm]
            rw [hc]; exact rankPair_lt_right (pair_fst_rank_lt hmem)
          exact ⟨r, hrP, hrq, (ih (π, τ) hlt hπT hτT r hrP).1.mp hsm⟩
        · intro H π hπT s hsP hmem q hqP hqp hqs
          obtain ⟨r, hrP, hrq, hfm⟩ := H π s hmem q hqP hqp hqs
          have hlt : Prod.Lex (· < ·) (· < ·) (rankPair π τ) (rankPair τ σ) := by
            have hc : rankPair π τ = rankPair τ π := by simp [rankPair, max_comm, min_comm]
            rw [hc]; exact rankPair_lt_right (pair_fst_rank_lt hmem)
          exact ⟨r, hrP, hrq, (ih (π, τ) hlt hπT hτT r hrP).1.mpr hfm⟩

/-- `fmForcesMemSet`: vars 0 = p, 1 = τ, 2 = σ, 3 = P, 4 = le. -/
def fmForcesMemSet : Fm :=
  .and (.mem 0 3)
    (FmOps.ex (FmOps.ex (FmOps.ex
      (.and (.mem 4 0) (.and (.mem 5 0)
        (.and (FmOps.inst5 2 1 0 6 7 fmForcesTable)
          (FmOps.inst4 2 3 4 5 fmTriple)))))))

/-- `fmForcesEqSet`: vars 0 = p, 1 = τ, 2 = σ, 3 = P, 4 = le. -/
def fmForcesEqSet : Fm :=
  .and (.mem 0 3)
    (FmOps.ex (FmOps.ex (FmOps.ex
      (.and (.mem 4 0) (.and (.mem 5 0)
        (.and (FmOps.inst5 2 1 0 6 7 fmForcesTable)
          (FmOps.inst4 1 3 4 5 fmTriple)))))))

theorem ElemTransModel.exists_forcesTable (em : ElemTransModel.{u})
    {P le τ σ : ZFSet.{u}} (hPM : P ∈ em.M) (hleM : le ∈ em.M)
    (hle_sub : le ⊆ ZFSet.prod P P) (hτM : τ ∈ em.M) (hσM : σ ∈ em.M) :
    ∃ Sm ∈ em.M, ∃ Se ∈ em.M, ∃ T ∈ em.M,
      τ ∈ T ∧ σ ∈ T ∧
      Sat em.M fmForcesTable (fun k => match k with | 0 => Sm | 1 => Se | 2 => T | 3 => P | _ => le) := by
  -- Closed over params (0 = τ, 1 = σ, 2 = P, 3 = le):
  -- `le ⊆ prod P P → ∃ Sm Se T, τ ∈ T ∧ σ ∈ T ∧ fmForcesTable Sm Se T P le`
  let fmLeSub : Fm := FmOps.ball 3 (FmOps.bex 3 (FmOps.bex 4 (FmOps.inst3 2 1 0 FmOps.fmIsOPair)))
  let q : Fm := FmOps.imp fmLeSub
    (FmOps.ex (FmOps.ex (FmOps.ex
      (.and (.mem 3 0) (.and (.mem 4 0) (FmOps.inst5 2 1 0 5 6 fmForcesTable))))))
  have huniv : ∀ w : ℕ → ZFSet.{u}, Sat Set.univ q w := by
    intro w
    dsimp only [q, fmLeSub]
    rw [FmOps.sat_imp, FmOps.sat_ball trans_univ trivial]
    intro hsub
    have hle_sub_w : w 3 ⊆ ZFSet.prod (w 2) (w 2) := by
      intro z hz
      have h := hsub z hz
      rw [FmOps.sat_bex trans_univ trivial] at h
      rcases h with ⟨a, ha, h⟩
      rw [FmOps.sat_bex trans_univ trivial] at h
      rcases h with ⟨b, hb, h⟩
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair trans_univ trivial] at h
      exact ZFSet.mem_prod.mpr ⟨a, ha, b, hb, h⟩
    let T : ZFSet.{u} := ZFSet.vonNeumann (Order.succ (max (w 0).rank (w 1).rank))
    let Sm : ZFSet.{u} := (ZFSet.prod (w 2) (ZFSet.prod T T)).sep fun z =>
      ∃ p ∈ w 2, ∃ a ∈ T, ∃ b ∈ T, z = ZFSet.pair p (ZFSet.pair a b) ∧ forcesMemSet (w 2) (w 3) p a b
    let Se : ZFSet.{u} := (ZFSet.prod (w 2) (ZFSet.prod T T)).sep fun z =>
      ∃ p ∈ w 2, ∃ a ∈ T, ∃ b ∈ T, z = ZFSet.pair p (ZFSet.pair a b) ∧ forcesEqSet (w 2) (w 3) p a b
    have hTtrans : T.IsTransitive := fun a ha b hb => by
      rw [ZFSet.mem_vonNeumann] at ha ⊢; exact (ZFSet.rank_lt_of_mem hb).trans ha
    have hSm_iff : ∀ p ∈ w 2, ∀ a ∈ T, ∀ b ∈ T,
        ZFSet.pair p (ZFSet.pair a b) ∈ Sm ↔ forcesMemSet (w 2) (w 3) p a b := by
      intro p hp a ha b hb
      dsimp only [Sm]; rw [ZFSet.mem_sep]
      constructor
      · rintro ⟨_, p', _, a', _, b', _, heq, hf⟩
        obtain ⟨rfl, he2⟩ := ZFSet.pair_inj.mp heq
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he2
        exact hf
      · intro hf
        exact ⟨ZFSet.pair_mem_prod.mpr ⟨hp, ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩⟩,
          p, hp, a, ha, b, hb, rfl, hf⟩
    have hSe_iff : ∀ p ∈ w 2, ∀ a ∈ T, ∀ b ∈ T,
        ZFSet.pair p (ZFSet.pair a b) ∈ Se ↔ forcesEqSet (w 2) (w 3) p a b := by
      intro p hp a ha b hb
      dsimp only [Se]; rw [ZFSet.mem_sep]
      constructor
      · rintro ⟨_, p', _, a', _, b', _, heq, hf⟩
        obtain ⟨rfl, he2⟩ := ZFSet.pair_inj.mp heq
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he2
        exact hf
      · intro hf
        exact ⟨ZFSet.pair_mem_prod.mpr ⟨hp, ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩⟩,
          p, hp, a, ha, b, hb, rfl, hf⟩
    rw [FmOps.sat_ex]; refine ⟨Sm, trivial, ?_⟩
    rw [FmOps.sat_ex]; refine ⟨Se, trivial, ?_⟩
    rw [FmOps.sat_ex]; refine ⟨T, trivial, ?_, ?_, ?_⟩
    · exact ZFSet.mem_vonNeumann.mpr (lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _))
    · exact ZFSet.mem_vonNeumann.mpr (lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _))
    · rw [FmOps.inst5, FmOps.sat_rename]
      have hc : (cons T (cons Se (cons Sm w)) ∘ fun k => match k with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 5 | _ => 6) =
          (fun k => match k with | 0 => Sm | 1 => Se | 2 => T | 3 => w 2 | _ => w 3) := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
      rw [hc, sat_fmForcesTable trans_univ (fun _ _ _ _ => trivial) trivial trivial trivial trivial trivial]
      refine ⟨hTtrans, fun p hp a ha b hb => ⟨?_, ?_⟩⟩
      · rw [hSm_iff p hp a ha b hb, forcesMemSet_iff]
        simp only [hp, true_and]
        refine forall₂_congr fun q hq => imp_congr Iff.rfl (exists_congr fun r => and_congr_right fun hr =>
          and_congr_right fun _ => ?_)
        constructor
        · rintro ⟨π, s, hmem, hrs, hfe⟩
          have hπT : π ∈ T := hTtrans.mem_trans (by simp : π ∈ ({π} : ZFSet.{u}))
            (hTtrans.mem_trans (by simp [ZFSet.pair] : ({π} : ZFSet.{u}) ∈ ZFSet.pair π s)
              (hTtrans.mem_trans hmem hb))
          have hsP := (ZFSet.pair_mem_prod.mp (hle_sub_w hrs)).2
          exact ⟨π, hπT, s, hsP, hmem, hrs, (hSe_iff r hr a ha π hπT).mpr hfe⟩
        · rintro ⟨π, hπT, s, _, hmem, hrs, hse⟩
          exact ⟨π, s, hmem, hrs, (hSe_iff r hr a ha π hπT).mp hse⟩
      · rw [hSe_iff p hp a ha b hb, forcesEqSet_iff]
        simp only [hp, true_and]
        refine and_congr ?_ ?_
        · constructor
          · intro H π hπT s _ hmem q hq hqp hqs
            obtain ⟨r, hr, hrq, hfm⟩ := H π s hmem q hq hqp hqs
            exact ⟨r, hr, hrq, (hSm_iff r hr π hπT b hb).mpr hfm⟩
          · intro H π s hmem q hq hqp hqs
            have hπT : π ∈ T := hTtrans.mem_trans (by simp : π ∈ ({π} : ZFSet.{u}))
              (hTtrans.mem_trans (by simp [ZFSet.pair] : ({π} : ZFSet.{u}) ∈ ZFSet.pair π s)
                (hTtrans.mem_trans hmem ha))
            have hsP := (ZFSet.pair_mem_prod.mp (hle_sub_w hqs)).2
            obtain ⟨r, hr, hrq, hsm⟩ := H π hπT s hsP hmem q hq hqp hqs
            exact ⟨r, hr, hrq, (hSm_iff r hr π hπT b hb).mp hsm⟩
        · constructor
          · intro H π hπT s _ hmem q hq hqp hqs
            obtain ⟨r, hr, hrq, hfm⟩ := H π s hmem q hq hqp hqs
            exact ⟨r, hr, hrq, (hSm_iff r hr π hπT a ha).mpr hfm⟩
          · intro H π s hmem q hq hqp hqs
            have hπT : π ∈ T := hTtrans.mem_trans (by simp : π ∈ ({π} : ZFSet.{u}))
              (hTtrans.mem_trans (by simp [ZFSet.pair] : ({π} : ZFSet.{u}) ∈ ZFSet.pair π s)
                (hTtrans.mem_trans hmem hb))
            have hsP := (ZFSet.pair_mem_prod.mp (hle_sub_w hqs)).2
            obtain ⟨r, hr, hrq, hsm⟩ := H π hπT s hsP hmem q hq hqp hqs
            exact ⟨r, hr, hrq, (hSm_iff r hr π hπT a ha).mp hsm⟩
  have hm := em.sat_of_univ (v := fun k => match k with | 0 => τ | 1 => σ | 2 => P | _ => le)
    (fun k => by cases k with | zero => exact hτM | succ k => cases k with | zero => exact hσM | succ k => cases k <;> simp [hPM, hleM]) huniv
  dsimp only [q] at hm
  rw [FmOps.sat_imp] at hm
  have hsub_sat : Sat em.M fmLeSub (fun k => match k with | 0 => τ | 1 => σ | 2 => P | _ => le) := by
    dsimp only [fmLeSub]
    rw [FmOps.sat_ball em.zfc.trans hleM]
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hle_sub hz)
    rw [FmOps.sat_bex em.zfc.trans (by simpa [cons] using hPM)]
    refine ⟨a, ha, ?_⟩
    rw [FmOps.sat_bex em.zfc.trans (by simpa [cons] using hPM)]
    refine ⟨b, hb, ?_⟩
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, em.zfc.trans _ hleM _ hz])]
    rfl
  have hex := hm hsub_sat
  rw [FmOps.sat_ex] at hex; rcases hex with ⟨Sm, hSm, hex⟩
  rw [FmOps.sat_ex] at hex; rcases hex with ⟨Se, hSe, hex⟩
  rw [FmOps.sat_ex] at hex; rcases hex with ⟨T, hTM, hτT, hσT, htab⟩
  rw [FmOps.inst5, FmOps.sat_rename] at htab
  have hc : (cons T (cons Se (cons Sm fun k => match k with | 0 => τ | 1 => σ | 2 => P | _ => le)) ∘
      fun k => match k with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 5 | _ => 6) =
      (fun k => match k with | 0 => Sm | 1 => Se | 2 => T | 3 => P | _ => le) := by
    funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
  rw [hc] at htab
  exact ⟨Sm, hSm, Se, hSe, T, hTM, hτT, hσT, htab⟩

theorem ElemTransModel.sat_fmForcesMemSet (em : ElemTransModel.{u})
    {P le p τ σ : ZFSet.{u}} (hPM : P ∈ em.M) (hleM : le ∈ em.M)
    (hle_sub : le ⊆ ZFSet.prod P P) (hpM : p ∈ em.M) (hτM : τ ∈ em.M) (hσM : σ ∈ em.M) :
    Sat em.M fmForcesMemSet (cons p (cons τ (cons σ (fun k => match k with | 0 => P | _ => le)))) ↔
      p ∈ P ∧ forcesMemSet P le p τ σ := by
  dsimp only [fmForcesMemSet]
  simp only [Sat, cons]
  refine and_congr_right fun hpP => ?_
  rw [FmOps.sat_ex]
  constructor
  · rintro ⟨Sm, hSm, h1⟩
    rw [FmOps.sat_ex] at h1; rcases h1 with ⟨Se, hSe, h2⟩
    rw [FmOps.sat_ex] at h2; rcases h2 with ⟨T, hTM, hτT, hσT, htab, htr⟩
    rw [FmOps.inst5, FmOps.sat_rename] at htab
    have hc : (cons T (cons Se (cons Sm (cons p (cons τ (cons σ fun k => match k with | 0 => P | _ => le))))) ∘
        fun k => match k with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 6 | _ => 7) =
        (fun k => match k with | 0 => Sm | 1 => Se | 2 => T | 3 => P | _ => le) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc, sat_fmForcesTable em.zfc.trans (fun _ ha _ hb => em.pair_mem ha hb) hSm hSe hTM hPM hleM] at htab
    rw [FmOps.inst4, FmOps.sat_rename,
      sat_fmTriple em.zfc.trans (fun _ ha _ hb => em.pair_mem ha hb)
        (by simp [Function.comp, cons, hSm]) (by simp [Function.comp, cons, hτM]) (by simp [Function.comp, cons, hσM])] at htr
    simp only [Function.comp, cons] at htr hτT hσT
    exact (forcesTable_unique hle_sub htab (τ, σ) hτT hσT p hpP).1.mp htr
  · intro hfm
    obtain ⟨Sm, hSm, Se, hSe, T, hTM, hτT, hσT, htab⟩ :=
      em.exists_forcesTable hPM hleM hle_sub hτM hσM
    refine ⟨Sm, hSm, ?_⟩
    rw [FmOps.sat_ex]; refine ⟨Se, hSe, ?_⟩
    rw [FmOps.sat_ex]; refine ⟨T, hTM, hτT, hσT, ?_, ?_⟩
    · rw [FmOps.inst5, FmOps.sat_rename]
      have hc : (cons T (cons Se (cons Sm (cons p (cons τ (cons σ fun k => match k with | 0 => P | _ => le))))) ∘
          fun k => match k with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 6 | _ => 7) =
          (fun k => match k with | 0 => Sm | 1 => Se | 2 => T | 3 => P | _ => le) := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
      rwa [hc]
    · rw [sat_fmForcesTable em.zfc.trans (fun _ ha _ hb => em.pair_mem ha hb) hSm hSe hTM hPM hleM] at htab
      rw [FmOps.inst4, FmOps.sat_rename,
        sat_fmTriple em.zfc.trans (fun _ ha _ hb => em.pair_mem ha hb)
          (by simp [Function.comp, cons, hSm]) (by simp [Function.comp, cons, hτM]) (by simp [Function.comp, cons, hσM])]
      exact (forcesTable_unique hle_sub htab (τ, σ) hτT hσT p hpP).1.mpr hfm

theorem ElemTransModel.sat_fmForcesEqSet (em : ElemTransModel.{u})
    {P le p τ σ : ZFSet.{u}} (hPM : P ∈ em.M) (hleM : le ∈ em.M)
    (hle_sub : le ⊆ ZFSet.prod P P) (hpM : p ∈ em.M) (hτM : τ ∈ em.M) (hσM : σ ∈ em.M) :
    Sat em.M fmForcesEqSet (cons p (cons τ (cons σ (fun k => match k with | 0 => P | _ => le)))) ↔
      p ∈ P ∧ forcesEqSet P le p τ σ := by
  dsimp only [fmForcesEqSet]
  simp only [Sat, cons]
  refine and_congr_right fun hpP => ?_
  rw [FmOps.sat_ex]
  constructor
  · rintro ⟨Sm, hSm, h1⟩
    rw [FmOps.sat_ex] at h1; rcases h1 with ⟨Se, hSe, h2⟩
    rw [FmOps.sat_ex] at h2; rcases h2 with ⟨T, hTM, hτT, hσT, htab, htr⟩
    rw [FmOps.inst5, FmOps.sat_rename] at htab
    have hc : (cons T (cons Se (cons Sm (cons p (cons τ (cons σ fun k => match k with | 0 => P | _ => le))))) ∘
        fun k => match k with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 6 | _ => 7) =
        (fun k => match k with | 0 => Sm | 1 => Se | 2 => T | 3 => P | _ => le) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc, sat_fmForcesTable em.zfc.trans (fun _ ha _ hb => em.pair_mem ha hb) hSm hSe hTM hPM hleM] at htab
    rw [FmOps.inst4, FmOps.sat_rename,
      sat_fmTriple em.zfc.trans (fun _ ha _ hb => em.pair_mem ha hb)
        (by simp [Function.comp, cons, hSe]) (by simp [Function.comp, cons, hτM]) (by simp [Function.comp, cons, hσM])] at htr
    simp only [Function.comp, cons] at htr hτT hσT
    exact (forcesTable_unique hle_sub htab (τ, σ) hτT hσT p hpP).2.mp htr
  · intro hfe
    obtain ⟨Sm, hSm, Se, hSe, T, hTM, hτT, hσT, htab⟩ :=
      em.exists_forcesTable hPM hleM hle_sub hτM hσM
    refine ⟨Sm, hSm, ?_⟩
    rw [FmOps.sat_ex]; refine ⟨Se, hSe, ?_⟩
    rw [FmOps.sat_ex]; refine ⟨T, hTM, hτT, hσT, ?_, ?_⟩
    · rw [FmOps.inst5, FmOps.sat_rename]
      have hc : (cons T (cons Se (cons Sm (cons p (cons τ (cons σ fun k => match k with | 0 => P | _ => le))))) ∘
          fun k => match k with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 6 | _ => 7) =
          (fun k => match k with | 0 => Sm | 1 => Se | 2 => T | 3 => P | _ => le) := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
      rwa [hc]
    · rw [sat_fmForcesTable em.zfc.trans (fun _ ha _ hb => em.pair_mem ha hb) hSm hSe hTM hPM hleM] at htab
      rw [FmOps.inst4, FmOps.sat_rename,
        sat_fmTriple em.zfc.trans (fun _ ha _ hb => em.pair_mem ha hb)
          (by simp [Function.comp, cons, hSe]) (by simp [Function.comp, cons, hτM]) (by simp [Function.comp, cons, hσM])]
      exact (forcesTable_unique hle_sub htab (τ, σ) hτT hσT p hpP).2.mpr hfe

/-! ### Atomic Truth Lemma for Set Forcing and `AtomicForcing` instance -/

theorem setForcing_atomic_truth (em : ElemTransModel.{u})
    {P le one G : ZFSet.{u}} (hPM : P ∈ em.M) (hleM : le ∈ em.M)
    (hP : IsPreorder P le one) (hG : IsSetGeneric em.M P le one G) :
    ∀ x : ZFSet.{u} × ZFSet.{u}, x.1 ∈ em.M → x.2 ∈ em.M →
      (val G x.1 ∈ val G x.2 ↔ ∃ p ∈ G, forcesMemSet P le p x.1 x.2) ∧
      (val G x.1 = val G x.2 ↔ ∃ p ∈ G, forcesEqSet P le p x.1 x.2) := by
  intro x
  induction x using wf_rankPair.induction with
  | h x ih =>
    rcases x with ⟨τ, σ⟩
    intro hτM hσM
    have hmem_M : ∀ {a b c}, c ∈ em.M → ZFSet.pair a b ∈ c → a ∈ em.M := fun {a b c} hc hab =>
      em.zfc.trans _ (em.zfc.trans _ (em.zfc.trans _ hc _ hab) ({a} : ZFSet.{u}) (by simp [ZFSet.pair])) a (by simp)
    have hmem_truth : val G τ ∈ val G σ ↔ ∃ p ∈ G, forcesMemSet P le p τ σ := by
      constructor
      · intro hval
        obtain ⟨π, s, hsG, hmem, heq⟩ := mem_val.mp hval
        have hπM := hmem_M hσM hmem
        obtain ⟨p1, hp1G, hfe⟩ := (ih (τ, π) (rankPair_lt_right (pair_fst_rank_lt hmem)) hτM hπM).2.mp heq.symm
        obtain ⟨p, hpG, hpp1, hps⟩ := hG.filter.compat p1 hp1G s hsG
        have hpP := hG.filter.sub hpG
        refine ⟨p, hpG, forcesMemSet_iff.mpr ⟨hpP, fun q hqP hqp => ?_⟩⟩
        have hqs := hP.trans q hqP p hpP s (hG.filter.sub hsG) hqp hps
        have hqp1 := hP.trans q hqP p hpP p1 (hG.filter.sub hp1G) hqp hpp1
        exact ⟨q, hqP, hP.refl q hqP, π, s, hmem, hqs, forcesEqSet_mono hP hqP hqp1 hfe⟩
      · rintro ⟨p, hpG, hfm⟩
        have hpP := hG.filter.sub hpG
        have hpM := em.zfc.trans P hPM p hpP
        -- Dense set D ∈ em.M:
        -- `r ∈ P` such that either `(r ≤ p ∧ ∃ π ∈ ⋃₀ ⋃₀ σ, ∃ s ∈ P, pair π s ∈ σ ∧ r ≤ s ∧ r ⊩* τ = π)`
        -- or `∀ r' ∈ P, r' ≤ r → ¬ r' ≤ p`
        let domσ : ZFSet.{u} := ⋃₀ ⋃₀ σ
        have hdomσM : domσ ∈ em.M := em.zfc.union _ (em.zfc.union _ hσM)
        -- params for separation on `P`: 0 = r (bound), 1 = p, 2 = τ, 3 = σ, 4 = domσ, 5 = P, 6 = le
        let fmD : Fm := FmOps.or
          (.and (FmOps.inst3 6 0 1 FmOps.fmApp)
            (FmOps.bex 4 (FmOps.bex 6
              (.and (FmOps.inst3 5 1 0 FmOps.fmApp)
                (.and (FmOps.inst3 8 2 0 FmOps.fmApp)
                  (FmOps.rename (fun k => match k with | 0 => 2 | 1 => 4 | 2 => 1 | 3 => 7 | _ => 8) fmForcesEqSet))))))
          (FmOps.ball 5 (FmOps.imp (FmOps.inst3 7 0 1 FmOps.fmApp) (.neg (FmOps.inst3 7 0 2 FmOps.fmApp))))
        let vD : ℕ → ZFSet.{u} := fun k => match k with | 0 => p | 1 => τ | 2 => σ | 3 => domσ | 4 => P | _ => le
        have hvD : ∀ n, vD n ∈ em.M := fun n => by
          cases n with | zero => exact hpM | succ n => cases n with | zero => exact hτM | succ n => cases n with | zero => exact hσM | succ n => cases n with | zero => exact hdomσM | succ n => cases n with | zero => exact hPM | succ _ => exact hleM
        obtain ⟨D, hDM, hDspec⟩ := em.zfc.separation fmD vD hvD P hPM
        have hD_iff : ∀ r, r ∈ D ↔ r ∈ P ∧
            ((ZFSet.pair r p ∈ le ∧ ∃ π ∈ domσ, ∃ s ∈ P, ZFSet.pair π s ∈ σ ∧ ZFSet.pair r s ∈ le ∧ forcesEqSet P le r τ π) ∨
             (∀ r' ∈ P, ZFSet.pair r' r ∈ le → ZFSet.pair r' p ∉ le)) := by
          intro r
          rw [hDspec r]
          refine and_congr_right fun hrP => ?_
          have hrM := em.zfc.trans P hPM r hrP
          dsimp only [fmD]
          rw [FmOps.sat_or]
          refine or_congr ?_ ?_
          · simp only [Sat, FmOps.inst3, FmOps.sat_rename]
            rw [FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vD, hleM])]
            refine and_congr Iff.rfl ?_
            rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vD, hdomσM])]
            refine exists_congr fun π => and_congr_right fun hπ => ?_
            have hπM := em.zfc.trans _ hdomσM _ hπ
            rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vD, hPM])]
            refine exists_congr fun s => and_congr_right fun hsP => ?_
            simp only [Sat, FmOps.inst3, FmOps.sat_rename]
            rw [FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vD, hσM]),
              FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vD, hleM])]
            refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
            have hc' : (cons s (cons π (cons r vD)) ∘ fun k => match k with | 0 => 2 | 1 => 4 | 2 => 1 | 3 => 7 | _ => 8) =
                cons r (cons τ (cons π (fun k => match k with | 0 => P | _ => le))) := by
              funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
            rw [hc', em.sat_fmForcesEqSet hPM hleM hP.le_sub hrM hτM hπM]
            simp [hrP]
          · rw [FmOps.sat_ball em.zfc.trans (by simp [cons, vD, hPM])]
            refine forall₂_congr fun r' hr'P => ?_
            rw [FmOps.sat_imp, Sat, FmOps.inst3, FmOps.sat_rename, FmOps.inst3, FmOps.sat_rename,
              FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vD, hleM]),
              FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vD, hleM])]
            rfl
        have hD_dense : ∀ q ∈ P, ∃ r ∈ D, ZFSet.pair r q ∈ le := by
          intro q hqP
          by_cases hcompat : ∃ q' ∈ P, ZFSet.pair q' q ∈ le ∧ ZFSet.pair q' p ∈ le
          · obtain ⟨q', hq'P, hq'q, hq'p⟩ := hcompat
            obtain ⟨r, hrP, hrq', π, s, hmem, hrs, hfe⟩ := (forcesMemSet_iff.mp hfm).2 q' hq'P hq'p
            have hrq := hP.trans r hrP q' hq'P q hqP hrq' hq'q
            have hrp := hP.trans r hrP q' hq'P p hpP hrq' hq'p
            have hsP := (ZFSet.pair_mem_prod.mp (hP.le_sub hrs)).2
            exact ⟨r, (hD_iff r).mpr ⟨hrP, Or.inl ⟨hrp, π, pair_fst_mem_sUnion_sUnion hmem, s, hsP, hmem, hrs, hfe⟩⟩, hrq⟩
          · push_neg at hcompat
            exact ⟨q, (hD_iff q).mpr ⟨hqP, Or.inr hcompat⟩, hP.refl q hqP⟩
        obtain ⟨r, hrG, hrD⟩ := hG.meets D hDM (fun z hz => ((hD_iff z).mp hz).1) hD_dense
        obtain ⟨hrP, ⟨_, π, _, s, hsP, hmem, hrs, hfe⟩ | hincomp⟩ := (hD_iff r).mp hrD
        · have hsG := hG.filter.up r hrG s hsP hrs
          have hπM := hmem_M hσM hmem
          have heq := (ih (τ, π) (rankPair_lt_right (pair_fst_rank_lt hmem)) hτM hπM).2.mpr ⟨r, hrG, hfe⟩
          exact mem_val.mpr ⟨π, s, hsG, hmem, heq.symm⟩
        · obtain ⟨r', hr'G, hr'r, hr'p⟩ := hG.filter.compat r hrG p hpG
          exact (hincomp r' (hG.filter.sub hr'G) hr'r hr'p).elim
    refine ⟨hmem_truth, ?_⟩
    -- Now prove equality truth:
    constructor
    · intro heq
      -- Dense set `D ∈ em.M`:
      -- `r ∈ P` such that either `r ⊩* τ = σ`
      -- or `(∃ π ∈ domτ, ∃ s ∈ P, pair π s ∈ τ ∧ r ≤ s ∧ ∀ r' ∈ P, r' ≤ r → ¬ r' ⊩* π ∈ σ)`
      -- or `(∃ π ∈ domσ, ∃ s ∈ P, pair π s ∈ σ ∧ r ≤ s ∧ ∀ r' ∈ P, r' ≤ r → ¬ r' ⊩* π ∈ τ)`
      let domτ : ZFSet.{u} := ⋃₀ ⋃₀ τ
      let domσ : ZFSet.{u} := ⋃₀ ⋃₀ σ
      have hdomτM : domτ ∈ em.M := em.zfc.union _ (em.zfc.union _ hτM)
      have hdomσM : domσ ∈ em.M := em.zfc.union _ (em.zfc.union _ hσM)
      -- vars: 0 = r (bound), 1 = τ, 2 = σ, 3 = domτ, 4 = domσ, 5 = P, 6 = le
      let branch (domIdx tIdx oIdx : ℕ) : Fm :=
        FmOps.bex domIdx (FmOps.bex 6
          (.and (FmOps.inst3 (tIdx + 2) 1 0 FmOps.fmApp)
            (.and (FmOps.inst3 8 2 0 FmOps.fmApp)
              (FmOps.ball 7 (FmOps.imp (FmOps.inst3 9 0 3 FmOps.fmApp)
                (.neg (FmOps.rename (fun k => match k with | 0 => 0 | 1 => 2 | 2 => oIdx + 3 | 3 => 8 | _ => 9) fmForcesMemSet)))))))
      let fmD : Fm := FmOps.or
        (FmOps.rename (fun k => match k with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | _ => 6) fmForcesEqSet)
        (FmOps.or (branch 3 1 2) (branch 4 2 1))
      let vD : ℕ → ZFSet.{u} := fun k => match k with | 0 => τ | 1 => σ | 2 => domτ | 3 => domσ | 4 => P | _ => le
      have hvD : ∀ n, vD n ∈ em.M := fun n => by
        cases n with | zero => exact hτM | succ n => cases n with | zero => exact hσM | succ n => cases n with | zero => exact hdomτM | succ n => cases n with | zero => exact hdomσM | succ n => cases n with | zero => exact hPM | succ _ => exact hleM
      obtain ⟨D, hDM, hDspec⟩ := em.zfc.separation fmD vD hvD P hPM
      have hD_iff : ∀ r, r ∈ D ↔ r ∈ P ∧
          (forcesEqSet P le r τ σ ∨
           (∃ π ∈ domτ, ∃ s ∈ P, ZFSet.pair π s ∈ τ ∧ ZFSet.pair r s ∈ le ∧
             ∀ r' ∈ P, ZFSet.pair r' r ∈ le → ¬ forcesMemSet P le r' π σ) ∨
           (∃ π ∈ domσ, ∃ s ∈ P, ZFSet.pair π s ∈ σ ∧ ZFSet.pair r s ∈ le ∧
             ∀ r' ∈ P, ZFSet.pair r' r ∈ le → ¬ forcesMemSet P le r' π τ)) := by
        intro r
        rw [hDspec r]
        refine and_congr_right fun hrP => ?_
        have hrM := em.zfc.trans P hPM r hrP
        dsimp only [fmD, branch]
        rw [FmOps.sat_or, FmOps.sat_or, FmOps.sat_rename]
        have hc0 : (cons r vD ∘ fun k => match k with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | _ => 6) =
            cons r (cons τ (cons σ (fun k => match k with | 0 => P | _ => le))) := by
          funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
        rw [hc0, em.sat_fmForcesEqSet hPM hleM hP.le_sub hrM hτM hσM]
        simp only [hrP, true_and]
        refine or_congr Iff.rfl (or_congr ?_ ?_)
        · rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vD, hdomτM])]
          refine exists_congr fun π => and_congr_right fun hπ => ?_
          have hπM := em.zfc.trans _ hdomτM _ hπ
          rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vD, hPM])]
          refine exists_congr fun s => and_congr_right fun hsP => ?_
          simp only [Sat, FmOps.inst3, FmOps.sat_rename]
          rw [FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vD, hτM]),
            FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vD, hleM])]
          refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
          rw [FmOps.sat_ball em.zfc.trans (by simp [cons, vD, hPM])]
          refine forall₂_congr fun r' hr'P => ?_
          have hr'M := em.zfc.trans P hPM r' hr'P
          simp only [FmOps.sat_imp, Sat, FmOps.inst3, FmOps.sat_rename]
          rw [FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vD, hleM])]
          have hc1 : (cons r' (cons s (cons π (cons r vD))) ∘ fun k => match k with | 0 => 0 | 1 => 2 | 2 => 5 | 3 => 8 | _ => 9) =
              cons r' (cons π (cons σ (fun k => match k with | 0 => P | _ => le))) := by
            funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
          rw [hc1, em.sat_fmForcesMemSet hPM hleM hP.le_sub hr'M hπM hσM]
          simp only [Function.comp, cons, vD] at hr'P ⊢
          simp [hr'P]
        · rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vD, hdomσM])]
          refine exists_congr fun π => and_congr_right fun hπ => ?_
          have hπM := em.zfc.trans _ hdomσM _ hπ
          rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vD, hPM])]
          refine exists_congr fun s => and_congr_right fun hsP => ?_
          simp only [Sat, FmOps.inst3, FmOps.sat_rename]
          rw [FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vD, hσM]),
            FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vD, hleM])]
          refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
          rw [FmOps.sat_ball em.zfc.trans (by simp [cons, vD, hPM])]
          refine forall₂_congr fun r' hr'P => ?_
          have hr'M := em.zfc.trans P hPM r' hr'P
          simp only [FmOps.sat_imp, Sat, FmOps.inst3, FmOps.sat_rename]
          rw [FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vD, hleM])]
          have hc2 : (cons r' (cons s (cons π (cons r vD))) ∘ fun k => match k with | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 9) =
              cons r' (cons π (cons τ (fun k => match k with | 0 => P | _ => le))) := by
            funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
          rw [hc2, em.sat_fmForcesMemSet hPM hleM hP.le_sub hr'M hπM hτM]
          simp only [Function.comp, cons, vD] at hr'P ⊢
          simp [hr'P]
      have hD_dense : ∀ q ∈ P, ∃ r ∈ D, ZFSet.pair r q ∈ le := by
        intro q hqP
        by_cases hfe : forcesEqSet P le q τ σ
        · exact ⟨q, (hD_iff q).mpr ⟨hqP, Or.inl hfe⟩, hP.refl q hqP⟩
        · rw [forcesEqSet_iff] at hfe
          simp only [hqP, true_and] at hfe
          rw [not_and_or] at hfe
          push_neg at hfe
          rcases hfe with ⟨π, s, hmem, r, hrP, hrq, hrs, hnr⟩ | ⟨π, s, hmem, r, hrP, hrq, hrs, hnr⟩
          · have hsP := (ZFSet.pair_mem_prod.mp (hP.le_sub hrs)).2
            exact ⟨r, (hD_iff r).mpr ⟨hrP, Or.inr (Or.inl ⟨π, pair_fst_mem_sUnion_sUnion hmem, s, hsP, hmem, hrs, hnr⟩)⟩, hrq⟩
          · have hsP := (ZFSet.pair_mem_prod.mp (hP.le_sub hrs)).2
            exact ⟨r, (hD_iff r).mpr ⟨hrP, Or.inr (Or.inr ⟨π, pair_fst_mem_sUnion_sUnion hmem, s, hsP, hmem, hrs, hnr⟩)⟩, hrq⟩
      obtain ⟨r, hrG, hrD⟩ := hG.meets D hDM (fun z hz => ((hD_iff z).mp hz).1) hD_dense
      obtain ⟨hrP, hfe | ⟨π, _, s, hsP, hmem, hrs, hnr⟩ | ⟨π, _, s, hsP, hmem, hrs, hnr⟩⟩ := (hD_iff r).mp hrD
      · exact ⟨r, hrG, hfe⟩
      · exfalso
        have hsG := hG.filter.up r hrG s hsP hrs
        have hv : val G π ∈ val G σ := heq ▸ mem_val.mpr ⟨π, s, hsG, hmem, rfl⟩
        have hπM := hmem_M hτM hmem
        obtain ⟨p1, hp1G, hfm⟩ := (ih (π, σ) (rankPair_lt_left (pair_fst_rank_lt hmem)) hπM hσM).1.mp hv
        obtain ⟨r', hr'G, hr'r, hr'p1⟩ := hG.filter.compat r hrG p1 hp1G
        exact hnr r' (hG.filter.sub hr'G) hr'r (forcesMemSet_mono hP (hG.filter.sub hr'G) hr'p1 hfm)
      · exfalso
        have hsG := hG.filter.up r hrG s hsP hrs
        have hv : val G π ∈ val G τ := heq.symm ▸ mem_val.mpr ⟨π, s, hsG, hmem, rfl⟩
        have hπM := hmem_M hσM hmem
        have hlt : Prod.Lex (· < ·) (· < ·) (rankPair π τ) (rankPair τ σ) := by
          have hc : rankPair π τ = rankPair τ π := by simp [rankPair, max_comm, min_comm]
          rw [hc]; exact rankPair_lt_right (pair_fst_rank_lt hmem)
        obtain ⟨p1, hp1G, hfm⟩ := (ih (π, τ) hlt hπM hτM).1.mp hv
        obtain ⟨r', hr'G, hr'r, hr'p1⟩ := hG.filter.compat r hrG p1 hp1G
        exact hnr r' (hG.filter.sub hr'G) hr'r (forcesMemSet_mono hP (hG.filter.sub hr'G) hr'p1 hfm)
    · rintro ⟨p, hpG, hfe⟩
      have hpP := hG.filter.sub hpG
      have hpM := em.zfc.trans P hPM p hpP
      have hdir : ∀ (a b : ZFSet.{u}), a ∈ em.M → b ∈ em.M →
          (∀ π s, ZFSet.pair π s ∈ a →
            ∀ q ∈ P, ZFSet.pair q p ∈ le → ZFSet.pair q s ∈ le →
              ∃ r ∈ P, ZFSet.pair r q ∈ le ∧ forcesMemSet P le r π b) →
          (∀ π s, ZFSet.pair π s ∈ a →
            (val G π ∈ val G b ↔ ∃ q ∈ G, forcesMemSet P le q π b)) →
          val G a ⊆ val G b := by
        intro a b haM hbM hstep hih y hy
        obtain ⟨π, s, hsG, hmem, rfl⟩ := mem_val.mp hy
        have hπM := hmem_M haM hmem
        have hsP := hG.filter.sub hsG
        have hsM := em.zfc.trans P hPM s hsP
        -- Dense set `D`: `(r ≤ p ∧ r ≤ s ∧ r ⊩* π ∈ b) ∨ (∀ r' ≤ r, ¬(r' ≤ p ∧ r' ≤ s))`
        -- vars: 0 = r (bound), 1 = p, 2 = s, 3 = π, 4 = b, 5 = P, 6 = le
        let fmD : Fm := FmOps.or
          (.and (FmOps.inst3 6 0 1 FmOps.fmApp)
            (.and (FmOps.inst3 6 0 2 FmOps.fmApp)
              (FmOps.rename (fun k => match k with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 5 | _ => 6) fmForcesMemSet)))
          (FmOps.ball 5 (FmOps.imp (FmOps.inst3 7 0 1 FmOps.fmApp)
            (.neg (.and (FmOps.inst3 7 0 2 FmOps.fmApp) (FmOps.inst3 7 0 3 FmOps.fmApp)))))
        let vD : ℕ → ZFSet.{u} := fun k => match k with | 0 => p | 1 => s | 2 => π | 3 => b | 4 => P | _ => le
        have hvD : ∀ n, vD n ∈ em.M := fun n => by
          cases n with | zero => exact hpM | succ n => cases n with | zero => exact hsM | succ n => cases n with | zero => exact hπM | succ n => cases n with | zero => exact hbM | succ n => cases n with | zero => exact hPM | succ _ => exact hleM
        obtain ⟨D, hDM, hDspec⟩ := em.zfc.separation fmD vD hvD P hPM
        have hD_iff : ∀ r, r ∈ D ↔ r ∈ P ∧
            ((ZFSet.pair r p ∈ le ∧ ZFSet.pair r s ∈ le ∧ forcesMemSet P le r π b) ∨
             (∀ r' ∈ P, ZFSet.pair r' r ∈ le → ¬ (ZFSet.pair r' p ∈ le ∧ ZFSet.pair r' s ∈ le))) := by
          intro r
          rw [hDspec r]
          refine and_congr_right fun hrP => ?_
          have hrM := em.zfc.trans P hPM r hrP
          dsimp only [fmD]
          rw [FmOps.sat_or]
          refine or_congr ?_ ?_
          · simp only [Sat, FmOps.inst3, FmOps.sat_rename]
            rw [FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vD, hleM]),
              FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vD, hleM])]
            have hc : (cons r vD ∘ fun k => match k with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 5 | _ => 6) =
                cons r (cons π (cons b (fun k => match k with | 0 => P | _ => le))) := by
              funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
            rw [hc, em.sat_fmForcesMemSet hPM hleM hP.le_sub hrM hπM hbM]
            simp [Function.comp, cons, vD, hrP]
          · rw [FmOps.sat_ball em.zfc.trans (by simp [cons, vD, hPM])]
            refine forall₂_congr fun r' hr'P => ?_
            simp only [FmOps.sat_imp, Sat, FmOps.inst3, FmOps.sat_rename]
            rw [FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vD, hleM]),
              FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vD, hleM]),
              FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vD, hleM])]
            rfl
        have hD_dense : ∀ q ∈ P, ∃ r ∈ D, ZFSet.pair r q ∈ le := by
          intro q hqP
          by_cases hcompat : ∃ q' ∈ P, ZFSet.pair q' q ∈ le ∧ ZFSet.pair q' p ∈ le ∧ ZFSet.pair q' s ∈ le
          · obtain ⟨q', hq'P, hq'q, hq'p, hq's⟩ := hcompat
            obtain ⟨r, hrP, hrq', hfm⟩ := hstep π s hmem q' hq'P hq'p hq's
            have hrq := hP.trans r hrP q' hq'P q hqP hrq' hq'q
            have hrp := hP.trans r hrP q' hq'P p hpP hrq' hq'p
            have hrs := hP.trans r hrP q' hq'P s hsP hrq' hq's
            exact ⟨r, (hD_iff r).mpr ⟨hrP, Or.inl ⟨hrp, hrs, hfm⟩⟩, hrq⟩
          · push_neg at hcompat
            exact ⟨q, (hD_iff q).mpr ⟨hqP, Or.inr fun r' hr'P hr'q ⟨hr'p, hr's⟩ => hcompat r' hr'P hr'q hr'p hr's⟩, hP.refl q hqP⟩
        obtain ⟨r, hrG, hrD⟩ := hG.meets D hDM (fun z hz => ((hD_iff z).mp hz).1) hD_dense
        obtain ⟨_, ⟨_, _, hfm⟩ | hincomp⟩ := (hD_iff r).mp hrD
        · exact (hih π s hmem).mpr ⟨r, hrG, hfm⟩
        · obtain ⟨r1, hr1G, hr1r, hr1p⟩ := hG.filter.compat r hrG p hpG
          obtain ⟨r2, hr2G, hr2r1, hr2s⟩ := hG.filter.compat r1 hr1G s hsG
          have hr2P := hG.filter.sub hr2G
          have hr2r := hP.trans r2 hr2P r1 (hG.filter.sub hr1G) r (hG.filter.sub hrG) hr2r1 hr1r
          have hr2p := hP.trans r2 hr2P r1 (hG.filter.sub hr1G) p hpP hr2r1 hr1p
          exact (hincomp r2 hr2P hr2r ⟨hr2p, hr2s⟩).elim
      have hfe' := forcesEqSet_iff.mp hfe
      exact le_antisymm
        (hdir τ σ hτM hσM hfe'.2.1 fun π s hmem =>
          (ih (π, σ) (rankPair_lt_left (pair_fst_rank_lt hmem)) (hmem_M hτM hmem) hσM).1)
        (hdir σ τ hσM hτM hfe'.2.2 fun π s hmem =>
          (ih (π, τ) (by
            have hc : rankPair π τ = rankPair τ π := by simp [rankPair, max_comm, min_comm]
            change Prod.Lex (· < ·) (· < ·) (rankPair π τ) (rankPair τ σ)
            rw [hc]; exact rankPair_lt_right (pair_fst_rank_lt hmem)) (hmem_M hσM hmem) hτM).1)

/-- Package set forcing over `em.M` as an `AtomicForcing em.M`. -/
def setAtomicForcing (em : ElemTransModel.{u}) {P le one G : ZFSet.{u}}
    (hPM : P ∈ em.M) (hleM : le ∈ em.M) (hP : IsPreorder P le one)
    (hG : IsSetGeneric em.M P le one G) : AtomicForcing em.M where
  P := { p | p ∈ P }
  P_sub := fun p hp => em.zfc.trans P hPM p hp
  le := fun q p => ZFSet.pair q p ∈ le
  one := one
  one_mem := hP.one_mem
  refl := hP.refl
  trans := hP.trans
  le_one := hP.le_one
  G := G
  G_sub := fun p hp => hG.filter.sub hp
  G_one := hG.filter.one_mem
  G_up := hG.filter.up
  G_compat := hG.filter.compat
  G_meets_def := fun d v hv hdense => by
    obtain ⟨D, hDM, hDspec⟩ := em.zfc.separation d v hv P hPM
    have hDsub : D ⊆ P := fun z hz => ((hDspec z).mp hz).1
    have hDdn : ∀ p ∈ P, ∃ q ∈ D, ZFSet.pair q p ∈ le := fun p hp => by
      obtain ⟨q, hqP, hqp, hsd⟩ := hdense p hp
      exact ⟨q, (hDspec q).mpr ⟨hqP, hsd⟩, hqp⟩
    obtain ⟨p, hpG, hpD⟩ := hG.meets D hDM hDsub hDdn
    exact ⟨p, hpG, ((hDspec p).mp hpD).2⟩
  fMem := forcesMemSet P le
  fEq := forcesEqSet P le
  fMem_mono := fun _ _ q hq hqp _ _ _ _ => forcesMemSet_mono hP hq hqp
  fEq_mono := fun _ _ q hq hqp _ _ _ _ => forcesEqSet_mono hP hq hqp
  fMem_dense := fun p hp _ _ _ _ => forcesMemSet_dense hP hp
  fEq_dense := fun p hp _ _ _ _ => forcesEqSet_dense hP hp
  atomic_mem_truth := fun τ hτ σ hσ => (setForcing_atomic_truth em hPM hleM hP hG (τ, σ) hτ hσ).1
  atomic_eq_truth := fun τ hτ σ hσ => (setForcing_atomic_truth em hPM hleM hP hG (τ, σ) hτ hσ).2
  params := fun k => match k with | 0 => P | _ => le
  params_mem := fun k => by cases k <;> simp [hPM, hleM]
  fmP := .mem 0 1
  fmLe := .and (.mem 0 2) (.and (.mem 1 2) (FmOps.inst3 3 0 1 FmOps.fmApp))
  fmFMem := fmForcesMemSet
  fmFEq := fmForcesEqSet
  sat_fmP := fun _ _ => Iff.rfl
  sat_fmLe := fun q _ p _ => by
    simp only [Sat, FmOps.inst3, FmOps.sat_rename]
    rw [FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hleM])]
    rfl
  sat_fmFMem := fun p hp τ hτ σ hσ => em.sat_fmForcesMemSet hPM hleM hP.le_sub hp hτ hσ
  sat_fmFEq := fun p hp τ hτ σ hσ => em.sat_fmForcesEqSet hPM hleM hP.le_sub hp hτ hσ

/-! ### The Fundamental Theorem of Set Forcing: `IsTransModelZFC (extModel em.M G)` -/

theorem isTransModelZFC_setForcing (em : ElemTransModel.{u})
    {P le one G : ZFSet.{u}} (hPM : P ∈ em.M) (hleM : le ∈ em.M)
    (hP : IsPreorder P le one) (hG : IsSetGeneric em.M P le one G) :
    IsTransModelZFC (extModel em.M G) := by
  let af := setAtomicForcing em hPM hleM hP hG
  have h1M : one ∈ em.M := em.zfc.trans P hPM one hP.one_mem
  have htrans : ∀ x ∈ extModel em.M G, ∀ y ∈ x, y ∈ extModel em.M G := by
    rintro x ⟨τ, hτM, rfl⟩ y hy
    obtain ⟨σ, p, _, hmem, rfl⟩ := mem_val.mp hy
    have hσM := em.zfc.trans _ (em.zfc.trans _ (em.zfc.trans _ hτM _ hmem) {σ} (by simp [ZFSet.pair])) σ (by simp)
    exact ⟨σ, hσM, rfl⟩
  have hsep : ∀ (p : Fm) (v : ℕ → ZFSet.{u}), (∀ n, v n ∈ extModel em.M G) → ∀ a ∈ extModel em.M G,
      ∃ b ∈ extModel em.M G, ∀ y, y ∈ b ↔ y ∈ a ∧ Sat (extModel em.M G) p (cons y v) := by
    intro φ v hv a ha
    obtain ⟨τ, hτM, rfl⟩ := ha
    let vdot : ℕ → ZFSet.{u} := fun n => Classical.choose (hv n)
    have hvdotM : ∀ n, vdot n ∈ em.M := fun n => (Classical.choose_spec (hv n)).1
    have hvdot_val : ∀ n, val G (vdot n) = v n := fun n => (Classical.choose_spec (hv n)).2
    let dom : ZFSet.{u} := ⋃₀ ⋃₀ τ
    have hdomM : dom ∈ em.M := em.zfc.union _ (em.zfc.union _ hτM)
    have hprodM : ZFSet.prod dom P ∈ em.M := em.prod_mem hdomM hPM
    -- Formula `ψ`: `var 0 ∈ var 1 ∧ φ(var 0, var 2, ...)`
    let ψ : Fm := .and (.mem 0 1) (FmOps.rename (fun k => match k with | 0 => 0 | n + 1 => n + 2) φ)
    -- For each `z = pair π q ∈ prod dom P`, check `af.Forces q ψ (cons π (cons τ vdot))`
    let fmSep : Fm := FmOps.bex 1 (FmOps.bex 3
      (.and (FmOps.inst3 2 1 0 FmOps.fmIsOPair)
        (FmOps.rename (fun k => match k with
          | 0 => 0 -- q
          | 1 => 1 -- π
          | 2 => 3 -- params 0 = P (Wait: use interleave!)
          | n + 3 => n + 5) (af.forcesFm ψ))))
    -- Simpler! Build the parameter vector `w := cons dom (cons P (interleave (cons τ vdot) af.params))`
    -- Under `cons z w`: 0 = z, 1 = dom, 2 = P, 3 = τ, 4 = params 0, 5 = vdot 0, 6 = params 1, ...
    -- Under `bex 1 (bex 3 (...))`: 0 = q, 1 = π, 2 = z, 3 = dom, 4 = P, 5 = τ, 6 = params 0, 7 = vdot 0, 8 = params 1, ...
    -- Notice `cons q (interleave (cons π (cons τ vdot)) af.params)` maps:
    --   0 -> q (idx 0)
    --   1 -> π (idx 1)
    --   2 -> params 0 (idx 6)
    --   3 -> τ (idx 5)
    --   2*n + 4 -> params (n+1) (idx 2*n + 8)
    --   2*n + 5 -> vdot n (idx 2*n + 7)
    -- In general for k ≥ 2: `swapAdj k + 3`!!
    -- CHECK `swapAdj k + 3`:
    --   k = 2: 3 + 3 = 6 (params 0) ✓
    --   k = 3: 2 + 3 = 5 (τ) ✓
    --   k = 4: 5 + 3 = 8 (params 1) ✓
    --   k = 5: 4 + 3 = 7 (vdot 0) ✓
    let fmSep' : Fm := FmOps.bex 1 (FmOps.bex 3
      (.and (FmOps.inst3 2 1 0 FmOps.fmIsOPair)
        (FmOps.rename (fun k => match k with | 0 => 0 | 1 => 1 | m + 2 => swapAdj (m + 2) + 3) (af.forcesFm ψ))))
    let w : ℕ → ZFSet.{u} := cons dom (cons P (interleave (cons τ vdot) af.params))
    have hwM : ∀ n, w n ∈ em.M := fun n => by
      cases n with
      | zero => exact hdomM
      | succ n => cases n with
        | zero => exact hPM
        | succ m =>
          dsimp only [w, cons, interleave]
          split_ifs
          · cases h : m / 2 <;> simp [cons, hτM, hvdotM]
          · exact af.params_mem _
    obtain ⟨bdot, hbdotM, hbdot_spec⟩ := em.zfc.separation fmSep' w hwM (ZFSet.prod dom P) hprodM
    have hbdot_iff : ∀ z, z ∈ bdot ↔ ∃ π ∈ dom, ∃ q ∈ P, z = ZFSet.pair π q ∧ af.Forces q ψ (cons π (cons τ vdot)) := by
      intro z
      rw [hbdot_spec z]
      constructor
      · rintro ⟨hzprod, hsat⟩
        have hzM := em.zfc.trans _ hprodM _ hzprod
        dsimp only [fmSep'] at hsat
        rw [FmOps.sat_bex em.zfc.trans (by simp [cons, w, hdomM])] at hsat
        rcases hsat with ⟨π, hπ, hsat⟩
        have hπM := em.zfc.trans _ hdomM _ hπ
        rw [FmOps.sat_bex em.zfc.trans (by simp [cons, w, hPM])] at hsat
        rcases hsat with ⟨q, hqP, heq, hfq⟩
        have hqM := em.zfc.trans P hPM q hqP
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])] at heq
        simp only [Function.comp, cons] at heq
        rw [FmOps.sat_rename] at hfq
        rw [cons_cons_interleave_swapAdj, af.sat_forcesFm ψ hqM (fun n => by cases n with | zero => exact hπM | succ n => cases n with | zero => exact hτM | succ k => exact hvdotM k)] at hfq
        exact ⟨π, hπ, q, hqP, heq, hfq.2⟩
      · rintro ⟨π, hπ, q, hqP, rfl, hfq⟩
        have hπM := em.zfc.trans _ hdomM _ hπ
        have hqM := em.zfc.trans P hPM q hqP
        have hzprod := ZFSet.pair_mem_prod.mpr ⟨hπ, hqP⟩
        have hzM := em.zfc.trans _ hprodM _ hzprod
        refine ⟨hzprod, ?_⟩
        dsimp only [fmSep']
        rw [FmOps.sat_bex em.zfc.trans (by simp [cons, w, hdomM])]
        refine ⟨π, hπ, ?_⟩
        rw [FmOps.sat_bex em.zfc.trans (by simp [cons, w, hPM])]
        refine ⟨q, hqP, ?_, ?_⟩
        · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])]; rfl
        · rw [FmOps.sat_rename]
          rw [cons_cons_interleave_swapAdj, af.sat_forcesFm ψ hqM (fun n => by cases n with | zero => exact hπM | succ n => cases n with | zero => exact hτM | succ k => exact hvdotM k)]
          exact ⟨hqP, hfq⟩
    refine ⟨val G bdot, ⟨bdot, hbdotM, rfl⟩, fun y => ?_⟩
    rw [mem_val]
    constructor
    · rintro ⟨π, q, hqG, hmem, rfl⟩
      obtain ⟨π', hπ', q', hq'P, heq, hfq⟩ := (hbdot_iff _).mp hmem
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
      have hπM := em.zfc.trans _ hdomM _ hπ'
      have hsat := (af.truth_lemma ψ (fun n => by cases n with | zero => exact hπM | succ n => cases n with | zero => exact hτM | succ k => exact hvdotM k)).mpr ⟨q, hqG, hfq⟩
      change Sat (extModel em.M G) ψ (fun n => val G (cons π (cons τ vdot) n)) at hsat
      dsimp only [ψ] at hsat
      simp only [Sat, FmOps.sat_rename] at hsat
      have hc : (fun n => val G (cons π (cons τ vdot) n)) ∘ (fun k => match k with | 0 => 0 | n + 1 => n + 2) =
          cons (val G π) v := by
        funext n; cases n with | zero => rfl | succ k => simp [Function.comp, cons, hvdot_val]
      rw [hc] at hsat
      exact hsat
    · rintro ⟨hyτ, hsatφ⟩
      obtain ⟨π, s, hsG, hmem, rfl⟩ := mem_val.mp hyτ
      have hπdom : π ∈ dom := pair_fst_mem_sUnion_sUnion hmem
      have hπM := em.zfc.trans _ hdomM _ hπdom
      have hsatψ : Sat (extModel em.M G) ψ (fun n => val G (cons π (cons τ vdot) n)) := by
        dsimp only [ψ]
        simp only [Sat, FmOps.sat_rename]
        have hc : (fun n => val G (cons π (cons τ vdot) n)) ∘ (fun k => match k with | 0 => 0 | n + 1 => n + 2) =
            cons (val G π) v := by
          funext n; cases n with | zero => rfl | succ k => simp [Function.comp, cons, hvdot_val]
        rw [hc]
        exact ⟨hyτ, hsatφ⟩
      obtain ⟨q, hqG, hfq⟩ := (af.truth_lemma ψ (fun n => by cases n with | zero => exact hπM | succ n => cases n <;> simp [cons, hτM, hvdotM])).mp hsatψ
      exact ⟨π, q, hqG, (hbdot_iff _).mpr ⟨π, hπdom, q, hG.filter.sub hqG, rfl, hfq⟩, rfl⟩
  refine
    { trans := htrans
      pairing := ?_
      union := ?_
      power := ?_
      infinity := ⟨check one Ordinal.omega0.toZFSet, em.check_mem h1M em.zfc.infinity, val_check hG.filter.one_mem _⟩
      separation := hsep
      replacement := ?_
      choice := ?_ }
  · -- Pairing
    rintro x ⟨τ1, hτ1, rfl⟩ y ⟨τ2, hτ2, rfl⟩
    let u := ({ZFSet.pair τ1 one, ZFSet.pair τ2 one} : ZFSet.{u})
    have huM : u ∈ em.M := em.zfc.pairing _ (em.pair_mem hτ1 h1M) _ (em.pair_mem hτ2 h1M)
    refine ⟨u, huM, ?_⟩
    ext z
    rw [mem_val, ZFSet.mem_pair]
    constructor
    · rintro ⟨σ, p, _, hmem, rfl⟩
      rcases ZFSet.mem_pair.mp hmem with h1 | h2
      · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h1; exact Or.inl rfl
      · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h2; exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨τ1, one, hG.filter.one_mem, by simp [u], rfl⟩
      · exact ⟨τ2, one, hG.filter.one_mem, by simp [u], rfl⟩
  · -- Union
    rintro x ⟨τ, hτM, rfl⟩
    let dom1 : ZFSet.{u} := ⋃₀ ⋃₀ τ
    let dom2 : ZFSet.{u} := ⋃₀ ⋃₀ ⋃₀ dom1
    have hdom1M : dom1 ∈ em.M := em.zfc.union _ (em.zfc.union _ hτM)
    have hdom2M : dom2 ∈ em.M := em.zfc.union _ (em.zfc.union _ (em.zfc.union _ hdom1M))
    have hprodM : ZFSet.prod dom2 P ∈ em.M := em.prod_mem hdom2M hPM
    -- vars: 0 = z (bound), 1 = dom2, 2 = dom1, 3 = τ, 4 = P, 5 = le
    let fmU : Fm := FmOps.bex 1 (FmOps.bex 5
      (.and (FmOps.inst3 2 1 0 FmOps.fmIsOPair)
        (FmOps.bex 4 (FmOps.bex 7 (FmOps.bex 8
          (.and (FmOps.inst3 8 2 1 FmOps.fmApp)
            (.and (FmOps.inst3 2 4 0 FmOps.fmApp)
              (.and (FmOps.inst3 10 3 1 FmOps.fmApp) (FmOps.inst3 10 3 0 FmOps.fmApp)))))))))
    let vU : ℕ → ZFSet.{u} := fun k => match k with | 0 => dom2 | 1 => dom1 | 2 => τ | 3 => P | _ => le
    have hvU : ∀ n, vU n ∈ em.M := fun n => by
      cases n with | zero => exact hdom2M | succ n => cases n with | zero => exact hdom1M | succ n => cases n with | zero => exact hτM | succ n => cases n with | zero => exact hPM | succ _ => exact hleM
    obtain ⟨udot, hudotM, hudot_spec⟩ := em.zfc.separation fmU vU hvU (ZFSet.prod dom2 P) hprodM
    have hudot_iff : ∀ z, z ∈ udot ↔ ∃ ρ ∈ dom2, ∃ r ∈ P, z = ZFSet.pair ρ r ∧
        ∃ σ ∈ dom1, ∃ p ∈ P, ∃ q ∈ P, ZFSet.pair σ p ∈ τ ∧ ZFSet.pair ρ q ∈ σ ∧
          ZFSet.pair r p ∈ le ∧ ZFSet.pair r q ∈ le := by
      intro z
      rw [hudot_spec z]
      constructor
      · rintro ⟨hzp, hsat⟩
        have hzM := em.zfc.trans _ hprodM _ hzp
        dsimp only [fmU] at hsat
        rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vU, hdom2M])] at hsat
        rcases hsat with ⟨ρ, hρ, hsat⟩
        rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vU, hPM])] at hsat
        rcases hsat with ⟨r, hr, heq, hsat⟩
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])] at heq
        simp only [Function.comp, cons] at heq
        rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vU, hdom1M])] at hsat
        rcases hsat with ⟨σ, hσ, hsat⟩
        have hσM := em.zfc.trans _ hdom1M _ hσ
        rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vU, hPM])] at hsat
        rcases hsat with ⟨p, hp, hsat⟩
        rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vU, hPM])] at hsat
        rcases hsat with ⟨q, hq, h1, h2, h3, h4⟩
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vU, hτM])] at h1
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hσM])] at h2
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vU, hleM])] at h3
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vU, hleM])] at h4
        exact ⟨ρ, hρ, r, hr, heq, σ, hσ, p, hp, q, hq, h1, h2, h3, h4⟩
      · rintro ⟨ρ, hρ, r, hr, rfl, σ, hσ, p, hp, q, hq, h1, h2, h3, h4⟩
        have hzp := ZFSet.pair_mem_prod.mpr ⟨hρ, hr⟩
        have hzM := em.zfc.trans _ hprodM _ hzp
        have hσM := em.zfc.trans _ hdom1M _ hσ
        refine ⟨hzp, ?_⟩
        dsimp only [fmU]
        rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vU, hdom2M])]; refine ⟨ρ, hρ, ?_⟩
        rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vU, hPM])]; refine ⟨r, hr, ?_, ?_⟩
        · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])]; rfl
        · rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vU, hdom1M])]; refine ⟨σ, hσ, ?_⟩
          rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vU, hPM])]; refine ⟨p, hp, ?_⟩
          rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vU, hPM])]; refine ⟨q, hq, ?_, ?_, ?_, ?_⟩
          · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vU, hτM])]; exact h1
          · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hσM])]; exact h2
          · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vU, hleM])]; exact h3
          · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, vU, hleM])]; exact h4
    refine ⟨udot, hudotM, ?_⟩
    ext y
    rw [mem_val, ZFSet.mem_sUnion]
    constructor
    · rintro ⟨ρ, r, hrG, hmem, rfl⟩
      obtain ⟨ρ', _, r', _, heq, σ, _, p, hpP, q, hqP, h1, h2, h3, h4⟩ := (hudot_iff _).mp hmem
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
      have hpG := hG.filter.up r hrG p hpP h3
      have hqG := hG.filter.up r hrG q hqP h4
      exact ⟨val G σ, mem_val.mpr ⟨σ, p, hpG, h1, rfl⟩, mem_val.mpr ⟨ρ, q, hqG, h2, rfl⟩⟩
    · rintro ⟨w, hw, hyw⟩
      obtain ⟨σ, p, hpG, h1, rfl⟩ := mem_val.mp hw
      obtain ⟨ρ, q, hqG, h2, rfl⟩ := mem_val.mp hyw
      obtain ⟨r, hrG, hrp, hrq⟩ := hG.filter.compat p hpG q hqG
      have hσdom1 : σ ∈ dom1 := pair_fst_mem_sUnion_sUnion h1
      have hρdom2 : ρ ∈ dom2 := by
        have h1' := pair_fst_mem_sUnion_sUnion h2
        rw [ZFSet.mem_sUnion] at h1'
        obtain ⟨u, hu, hρu⟩ := h1'
        rw [ZFSet.mem_sUnion] at hu
        obtain ⟨v, hv, huv⟩ := hu
        exact ZFSet.mem_sUnion.mpr ⟨u, ZFSet.mem_sUnion.mpr ⟨v, ZFSet.mem_sUnion.mpr ⟨σ, hσdom1, hv⟩, huv⟩, hρu⟩
      exact ⟨ρ, r, hrG, (hudot_iff _).mpr ⟨ρ, hρdom2, r, hG.filter.sub hrG, rfl,
        σ, hσdom1, p, hG.filter.sub hpG, q, hG.filter.sub hqG, h1, h2, hrp, hrq⟩, rfl⟩
  · -- Power set
    rintro x ⟨τ, hτM, rfl⟩
    let dom : ZFSet.{u} := ⋃₀ ⋃₀ τ
    have hdomM : dom ∈ em.M := em.zfc.union _ (em.zfc.union _ hτM)
    have hprodM : ZFSet.prod dom P ∈ em.M := em.prod_mem hdomM hPM
    obtain ⟨pw, hpwM, hpw_spec⟩ := em.zfc.power (ZFSet.prod dom P) hprodM
    have hpwProdM : ZFSet.prod pw P ∈ em.M := em.prod_mem hpwM hPM
    -- `powName = { pair σ p ∈ prod pw P | af.Forces p fmSubset (cons σ (cons τ _)) }`
    let w : ℕ → ZFSet.{u} := cons pw (cons P (interleave (cons τ (fun _ => one)) af.params))
    have hwM : ∀ n, w n ∈ em.M := fun n => by
      cases n with
      | zero => exact hpwM
      | succ n => cases n with
        | zero => exact hPM
        | succ m =>
          dsimp only [w, cons, interleave]
          split_ifs
          · cases m / 2 <;> simp [cons, hτM, h1M]
          · exact af.params_mem _
    let fmPow : Fm := FmOps.bex 1 (FmOps.bex 3
      (.and (FmOps.inst3 2 1 0 FmOps.fmIsOPair)
        (FmOps.rename (fun k => match k with | 0 => 0 | 1 => 1 | m + 2 => swapAdj (m + 2) + 3) (af.forcesFm FmOps.fmSubset))))
    obtain ⟨pdot, hpdotM, hpdot_spec⟩ := em.zfc.separation fmPow w hwM (ZFSet.prod pw P) hpwProdM
    have hpdot_iff : ∀ z, z ∈ pdot ↔ ∃ σ ∈ pw, ∃ p ∈ P, z = ZFSet.pair σ p ∧
        af.Forces p FmOps.fmSubset (cons σ (cons τ (fun _ => one))) := by
      intro z
      rw [hpdot_spec z]
      constructor
      · rintro ⟨hzp, hsat⟩
        have hzM := em.zfc.trans _ hpwProdM _ hzp
        dsimp only [fmPow] at hsat
        rw [FmOps.sat_bex em.zfc.trans (by simp [cons, w, hpwM])] at hsat
        rcases hsat with ⟨σ, hσ, hsat⟩
        have hσM := em.zfc.trans _ hpwM _ hσ
        rw [FmOps.sat_bex em.zfc.trans (by simp [cons, w, hPM])] at hsat
        rcases hsat with ⟨p, hpP, heq, hfp⟩
        have hpM := em.zfc.trans P hPM p hpP
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])] at heq
        simp only [Function.comp, cons] at heq
        rw [FmOps.sat_rename] at hfp
        rw [cons_cons_interleave_swapAdj, af.sat_forcesFm FmOps.fmSubset hpM (fun n => by cases n with | zero => exact hσM | succ n => cases n with | zero => exact hτM | succ _ => exact h1M)] at hfp
        exact ⟨σ, hσ, p, hpP, heq, hfp.2⟩
      · rintro ⟨σ, hσ, p, hpP, rfl, hfp⟩
        have hσM := em.zfc.trans _ hpwM _ hσ
        have hpM := em.zfc.trans P hPM p hpP
        have hzp := ZFSet.pair_mem_prod.mpr ⟨hσ, hpP⟩
        have hzM := em.zfc.trans _ hpwProdM _ hzp
        refine ⟨hzp, ?_⟩
        dsimp only [fmPow]
        rw [FmOps.sat_bex em.zfc.trans (by simp [cons, w, hpwM])]; refine ⟨σ, hσ, ?_⟩
        rw [FmOps.sat_bex em.zfc.trans (by simp [cons, w, hPM])]; refine ⟨p, hpP, ?_, ?_⟩
        · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])]; rfl
        · rw [FmOps.sat_rename]
          rw [cons_cons_interleave_swapAdj, af.sat_forcesFm FmOps.fmSubset hpM (fun n => by cases n with | zero => exact hσM | succ n => cases n with | zero => exact hτM | succ _ => exact h1M)]
          exact ⟨hpP, hfp⟩
    refine ⟨val G pdot, ⟨pdot, hpdotM, rfl⟩, fun y => ?_⟩
    rw [mem_val]
    constructor
    · rintro ⟨σ, p, hpG, hmem, rfl⟩
      obtain ⟨σ', hσ', p', _, heq, hfp⟩ := (hpdot_iff _).mp hmem
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
      have hσM := em.zfc.trans _ hpwM _ hσ'
      have hsat := (af.truth_lemma FmOps.fmSubset (fun n => by cases n with | zero => exact hσM | succ n => cases n with | zero => exact hτM | succ _ => exact h1M)).mpr ⟨p, hpG, hfp⟩
      change Sat (extModel em.M G) FmOps.fmSubset (fun n => val G (cons σ (cons τ (fun _ => one)) n)) at hsat
      rw [FmOps.sat_fmSubset htrans ⟨σ, hσM, rfl⟩] at hsat
      exact ⟨⟨σ, hσM, rfl⟩, hsat⟩
    · rintro ⟨⟨ρ, hρM, rfl⟩, hsub⟩
      -- Nice name `σ = { pair π q ∈ prod dom P | q ⊩ π ∈ ρ ∧ q ⊩ π ∈ τ } ∈ em.M`
      let fmNice : Fm := FmOps.bex 1 (FmOps.bex 5
        (.and (FmOps.inst3 2 1 0 FmOps.fmIsOPair)
          (.and
            (FmOps.rename (fun k => match k with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 6 | _ => 7) fmForcesMemSet)
            (FmOps.rename (fun k => match k with | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 6 | _ => 7) fmForcesMemSet))))
      let vN : ℕ → ZFSet.{u} := fun k => match k with | 0 => dom | 1 => ρ | 2 => τ | 3 => P | _ => le
      have hvN : ∀ n, vN n ∈ em.M := fun n => by
        cases n with | zero => exact hdomM | succ n => cases n with | zero => exact hρM | succ n => cases n with | zero => exact hτM | succ n => cases n with | zero => exact hPM | succ _ => exact hleM
      obtain ⟨σ, hσM, hσ_spec⟩ := em.zfc.separation fmNice vN hvN (ZFSet.prod dom P) hprodM
      have hσ_iff : ∀ z, z ∈ σ ↔ ∃ π ∈ dom, ∃ q ∈ P, z = ZFSet.pair π q ∧
          forcesMemSet P le q π ρ ∧ forcesMemSet P le q π τ := by
        intro z
        rw [hσ_spec z]
        constructor
        · rintro ⟨hzp, hsat⟩
          have hzM := em.zfc.trans _ hprodM _ hzp
          dsimp only [fmNice] at hsat
          rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vN, hdomM])] at hsat
          rcases hsat with ⟨π, hπ, hsat⟩
          have hπM := em.zfc.trans _ hdomM _ hπ
          rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vN, hPM])] at hsat
          rcases hsat with ⟨q, hqP, heq, hf1, hf2⟩
          have hqM := em.zfc.trans P hPM q hqP
          rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])] at heq
          simp only [Function.comp, cons] at heq
          rw [FmOps.sat_rename] at hf1 hf2
          have hc1 : (cons q (cons π (cons z vN)) ∘ fun k => match k with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 6 | _ => 7) =
              cons q (cons π (cons ρ (fun k => match k with | 0 => P | _ => le))) := by
            funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
          have hc2 : (cons q (cons π (cons z vN)) ∘ fun k => match k with | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 6 | _ => 7) =
              cons q (cons π (cons τ (fun k => match k with | 0 => P | _ => le))) := by
            funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
          rw [hc1, em.sat_fmForcesMemSet hPM hleM hP.le_sub hqM hπM hρM] at hf1
          rw [hc2, em.sat_fmForcesMemSet hPM hleM hP.le_sub hqM hπM hτM] at hf2
          exact ⟨π, hπ, q, hqP, heq, hf1.2, hf2.2⟩
        · rintro ⟨π, hπ, q, hqP, rfl, hf1, hf2⟩
          have hπM := em.zfc.trans _ hdomM _ hπ
          have hqM := em.zfc.trans P hPM q hqP
          have hzp := ZFSet.pair_mem_prod.mpr ⟨hπ, hqP⟩
          have hzM := em.zfc.trans _ hprodM _ hzp
          refine ⟨hzp, ?_⟩
          dsimp only [fmNice]
          rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vN, hdomM])]; refine ⟨π, hπ, ?_⟩
          rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vN, hPM])]; refine ⟨q, hqP, ?_, ?_, ?_⟩
          · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])]; rfl
          · rw [FmOps.sat_rename]
            have hc1 : (cons q (cons π (cons (ZFSet.pair π q) vN)) ∘ fun k => match k with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 6 | _ => 7) =
                cons q (cons π (cons ρ (fun k => match k with | 0 => P | _ => le))) := by
              funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
            rw [hc1, em.sat_fmForcesMemSet hPM hleM hP.le_sub hqM hπM hρM]; exact ⟨hqP, hf1⟩
          · rw [FmOps.sat_rename]
            have hc2 : (cons q (cons π (cons (ZFSet.pair π q) vN)) ∘ fun k => match k with | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 6 | _ => 7) =
                cons q (cons π (cons τ (fun k => match k with | 0 => P | _ => le))) := by
              funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
            rw [hc2, em.sat_fmForcesMemSet hPM hleM hP.le_sub hqM hπM hτM]; exact ⟨hqP, hf2⟩
      have hσ_pw : σ ∈ pw := (hpw_spec σ).mpr ⟨hσM, fun z hz => ((hσ_spec z).mp hz).1⟩
      have hvalσ : val G σ = val G ρ := by
        ext z
        rw [mem_val]
        constructor
        · rintro ⟨π, q, hqG, hmem, rfl⟩
          obtain ⟨π', hπ', q', _, heq, hf1, _⟩ := (hσ_iff _).mp hmem
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
          exact (setForcing_atomic_truth em hPM hleM hP hG (π, ρ) (em.zfc.trans _ hdomM _ hπ') hρM).1.mpr ⟨q, hqG, hf1⟩
        · intro hzρ
          have hzτ := hsub hzρ
          obtain ⟨π, s, hsG, hmem, rfl⟩ := mem_val.mp hzτ
          have hπdom := pair_fst_mem_sUnion_sUnion hmem
          have hπM := em.zfc.trans _ hdomM _ hπdom
          obtain ⟨p1, hp1G, hf1⟩ := (setForcing_atomic_truth em hPM hleM hP hG (π, ρ) hπM hρM).1.mp hzρ
          obtain ⟨p2, hp2G, hf2⟩ := (setForcing_atomic_truth em hPM hleM hP hG (π, τ) hπM hτM).1.mp hzτ
          obtain ⟨q, hqG, hqp1, hqp2⟩ := hG.filter.compat p1 hp1G p2 hp2G
          have hqP := hG.filter.sub hqG
          exact ⟨π, q, hqG, (hσ_iff _).mpr ⟨π, hπdom, q, hqP, rfl,
            forcesMemSet_mono hP hqP hqp1 hf1, forcesMemSet_mono hP hqP hqp2 hf2⟩, rfl⟩
      have hsat_sub : Sat (extModel em.M G) FmOps.fmSubset (fun n => val G (cons σ (cons τ (fun _ => one)) n)) := by
        rw [FmOps.sat_fmSubset htrans (by simp [cons]; exact ⟨σ, hσM, rfl⟩)]
        simpa [cons, hvalσ] using hsub
      obtain ⟨p, hpG, hfp⟩ := (af.truth_lemma FmOps.fmSubset (fun n => by cases n with | zero => exact hσM | succ n => cases n <;> simp [cons, hτM, h1M])).mp hsat_sub
      exact ⟨σ, p, hpG, (hpdot_iff _).mpr ⟨σ, hσ_pw, p, hG.filter.sub hpG, rfl, hfp⟩, hvalσ⟩
  · -- Replacement
    intro φ v hv a ha huniq
    obtain ⟨τ, hτM, rfl⟩ := ha
    let vdot : ℕ → ZFSet.{u} := fun n => Classical.choose (hv n)
    have hvdotM : ∀ n, vdot n ∈ em.M := fun n => (Classical.choose_spec (hv n)).1
    have hvdot_val : ∀ n, val G (vdot n) = v n := fun n => (Classical.choose_spec (hv n)).2
    let dom : ZFSet.{u} := ⋃₀ ⋃₀ τ
    have hdomM : dom ∈ em.M := em.zfc.union _ (em.zfc.union _ hτM)
    -- Bounding set `B ∈ em.M` via `em.sat_of_univ`:
    -- For every `π ∈ dom` and `q ∈ P`, if `∃ σ, Sat em.M (af.forcesFm φ) (cons q (interleave (cons σ (cons π vdot)) af.params))`
    -- then there exists such a `σ ∈ B`!
    -- Build `fmBound` with free vars: `w := cons dom (cons P (interleave vdot af.params))`:
    -- `∃ B, ∀ π ∈ dom, ∀ q ∈ P, (∃ σ, force(q, σ, π, vdot, params)) → ∃ σ ∈ B, force(q, σ, π, vdot, params)`
    -- Under `cons σ (cons q (cons π (cons B w)))`:
    --   0 = σ, 1 = q, 2 = π, 3 = B, 4 = dom, 5 = P, 2*n + 6 = vdot n, 2*n + 7 = params n!
    -- We want `cons q (interleave (cons σ (cons π vdot)) af.params)`:
    --   0 -> q (1)
    --   1 -> σ (0)
    --   2 -> params 0 (7)
    --   3 -> π (2)
    --   4 -> params 1 (9)
    --   5 -> vdot 0 (6)
    --   2*(n+2) -> params (n+1) (2*n + 9)
    --   2*(n+2) + 1 -> vdot n (2*n + 6)
    let renB : ℕ → ℕ
      | 0 => 1
      | 1 => 0
      | 2 => 7
      | 3 => 2
      | m + 4 => if m % 2 = 0 then m + 9 else m + 5
    have hrenB : ∀ (σ q π B : ZFSet.{u}) (w_rest : ℕ → ZFSet.{u}),
        (cons σ (cons q (cons π (cons B (cons dom (cons P w_rest))))) ∘ renB) =
        cons q (interleave (cons σ (cons π (fun n => w_rest (2 * n)))) (fun n => w_rest (2 * n + 1))) := by
      intro σ q π B w_rest
      funext k
      cases k with
      | zero => rfl
      | succ k => cases k with
        | zero => rfl
        | succ k => cases k with
          | zero => rfl
          | succ k => cases k with
            | zero => rfl
            | succ m =>
              simp only [Function.comp, renB, cons, interleave]
              by_cases hm : m % 2 = 0
              · have h1 : (m + 3) % 2 ≠ 0 := by omega
                have h2 : (m + 3) / 2 = m / 2 + 1 := by omega
                have h4 : 2 * (m / 2 + 1) + 1 = m + 3 := by omega
                simp [hm, h1, h2, h4]
              · cases m with
                | zero => omega
                | succ m' =>
                  have h1 : (m' + 1 + 3) % 2 = 0 := by omega
                  have h2 : (m' + 1 + 3) / 2 = m' / 2 + 2 := by omega
                  have h4 : 2 * (m' / 2) = m' := by omega
                  simp [hm, h1, h2, h4]
    let Fφ : Fm := FmOps.rename renB (af.forcesFm φ)
    let qBound : Fm := FmOps.ex (FmOps.ball 1 (FmOps.ball 3
      (FmOps.imp (FmOps.ex Fφ) (FmOps.bex 2 Fφ))))
    have huniv_bound : ∀ u_v : ℕ → ZFSet.{u}, Sat Set.univ qBound u_v := by
      intro u_v
      dsimp only [qBound]
      rw [FmOps.sat_ex]
      let Pset := ZFSet.prod (u_v 0) (u_v 1)
      let pick : Pset → ZFSet.{u} := fun z =>
        open Classical in
        if h : ∃ π q σ, z.1 = ZFSet.pair π q ∧
            Sat Set.univ Fφ (cons σ (cons q (cons π (cons ∅ u_v)))) then
          Classical.choose (Classical.choose_spec (Classical.choose_spec h))
        else ∅
      -- Wait: `Fφ` does NOT depend on var 3 (`B`) at all! Check `renB`: never outputs 3!
      have hrenB_ne3 : ∀ k, renB k ≠ 3 := fun k => by
        cases k with | zero => decide | succ k => cases k with | zero => decide | succ k => cases k with | zero => decide | succ k => cases k with | zero => decide | succ m =>
          dsimp only [renB]; split_ifs <;> omega
      have hFφ_indep : ∀ σ q π B1 B2,
          Sat Set.univ Fφ (cons σ (cons q (cons π (cons B1 u_v)))) ↔
          Sat Set.univ Fφ (cons σ (cons q (cons π (cons B2 u_v)))) := by
        intro σ q π B1 B2
        dsimp only [Fφ]
        rw [FmOps.sat_rename, FmOps.sat_rename]
        have heq : cons σ (cons q (cons π (cons B1 u_v))) ∘ renB =
            cons σ (cons q (cons π (cons B2 u_v))) ∘ renB := by
          funext k
          have hne := hrenB_ne3 k
          simp only [Function.comp]
          generalize renB k = idx at hne ⊢
          cases idx with | zero => rfl | succ idx => cases idx with | zero => rfl | succ idx => cases idx with | zero => rfl | succ idx => cases idx with | zero => exact (hne rfl).elim | succ _ => rfl
        rw [heq]
      let B : ZFSet.{u} := ZFSet.range pick
      refine ⟨B, trivial, ?_⟩
      rw [FmOps.sat_ball trans_univ trivial]
      intro π hπ
      rw [FmOps.sat_ball trans_univ trivial]
      intro q hq
      rw [FmOps.sat_imp, FmOps.sat_ex, FmOps.sat_bex trans_univ trivial]
      rintro ⟨σ, _, hsat⟩
      have hsat0 := (hFφ_indep σ q π B ∅).mp hsat
      let z : Pset := ⟨ZFSet.pair π q, ZFSet.pair_mem_prod.mpr ⟨hπ, hq⟩⟩
      have hex : ∃ π' q' σ', z.1 = ZFSet.pair π' q' ∧ Sat Set.univ Fφ (cons σ' (cons q' (cons π' (cons ∅ u_v)))) :=
        ⟨π, q, σ, rfl, hsat0⟩
      refine ⟨pick z, ZFSet.mem_range_self z, ?_⟩
      have hpick : pick z = Classical.choose (Classical.choose_spec (Classical.choose_spec hex)) := by
        dsimp only [pick]; rw [dif_pos hex]
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      have heq1 := hspec.1
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp heq1
      rw [hpick]
      have hsat_p : Sat Set.univ Fφ (cons (Classical.choose (Classical.choose_spec (Classical.choose_spec hex)))
          (cons q (cons π (cons ∅ u_v)))) := by
        rw [e1, e2]; exact hspec.2
      exact (hFφ_indep _ q π B ∅).mpr hsat_p
    let wB : ℕ → ZFSet.{u} := cons dom (cons P (interleave vdot af.params))
    have hwBM : ∀ n, wB n ∈ em.M := fun n => by
      cases n with | zero => exact hdomM | succ n => cases n with | zero => exact hPM | succ m =>
        dsimp only [wB, cons, interleave]; split_ifs <;> [exact hvdotM _; exact af.params_mem _]
    have hBm := em.sat_of_univ hwBM huniv_bound
    dsimp only [qBound] at hBm
    rw [FmOps.sat_ex] at hBm
    rcases hBm with ⟨B, hBM, hBsat⟩
    -- Build `repName = { pair σ one | σ ∈ B } ∈ em.M` via `em.zfc.replacement`
    let fmPairOne : Fm := FmOps.inst3 0 1 2 FmOps.fmIsOPair
    obtain ⟨repName, hrepM, hrep_spec⟩ := em.zfc.replacement fmPairOne (fun _ => one) (fun _ => h1M) B hBM (by
      intro σ hσ
      have hσM := em.zfc.trans B hBM σ hσ
      refine ⟨ZFSet.pair σ one, ⟨em.pair_mem hσM h1M, ?_⟩, ?_⟩
      · dsimp only [fmPairOne]; rw [FmOps.inst3, FmOps.sat_rename,
          FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, em.pair_mem hσM h1M])]; rfl
      · rintro y ⟨hyM, hs⟩
        dsimp only [fmPairOne] at hs
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hyM])] at hs
        exact hs)
    -- Show every `y` in the image belongs to `val G repName`
    have hsub_rep : ∀ y ∈ extModel em.M G, (∃ x ∈ val G τ, Sat (extModel em.M G) φ (cons y (cons x v))) →
        y ∈ val G repName := by
      rintro y ⟨σ', hσ'M, rfl⟩ ⟨x, hxτ, hsat⟩
      obtain ⟨π, s, _, hmem, rfl⟩ := mem_val.mp hxτ
      have hπdom := pair_fst_mem_sUnion_sUnion hmem
      have hπM := em.zfc.trans _ hdomM _ hπdom
      have heq_v : cons (val G σ') (cons (val G π) v) = fun n => val G (cons σ' (cons π vdot) n) := by
        funext n; cases n with | zero => rfl | succ n => cases n with | zero => rfl | succ k => simp [cons, hvdot_val]
      rw [heq_v] at hsat
      obtain ⟨q, hqG, hfq⟩ := (af.truth_lemma φ (fun n => by cases n with | zero => exact hσ'M | succ n => cases n <;> simp [cons, hπM, hvdotM])).mp hsat
      have hqP := hG.filter.sub hqG
      have hqM := em.zfc.trans P hPM q hqP
      rw [FmOps.sat_ball em.zfc.trans (by simp [cons, wB, hdomM])] at hBsat
      have h1 := hBsat π hπdom
      rw [FmOps.sat_ball em.zfc.trans (by simp [cons, wB, hPM])] at h1
      have h2 := h1 q hqP
      rw [FmOps.sat_imp, FmOps.sat_ex, FmOps.sat_bex em.zfc.trans (by simp [cons, wB, hBM])] at h2
      have hw_even : (fun n => interleave vdot af.params (2 * n)) = vdot := by
        funext n; simp [interleave]
      have hw_odd : (fun n => interleave vdot af.params (2 * n + 1)) = af.params := by
        funext n; have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * n + 1) / 2 = n := by omega
        simp [interleave, h1, h2]
      have hpre : ∃ σ ∈ em.M, Sat em.M Fφ (cons σ (cons q (cons π (cons B wB)))) := by
        refine ⟨σ', hσ'M, ?_⟩
        dsimp only [Fφ, wB]
        rw [FmOps.sat_rename, hrenB, hw_even, hw_odd,
          af.sat_forcesFm φ hqM (fun n => by cases n with | zero => exact hσ'M | succ n => cases n <;> simp [cons, hπM, hvdotM])]
        exact ⟨hqP, hfq⟩
      obtain ⟨σ, hσB, hFσ⟩ := h2 hpre
      have hσM := em.zfc.trans B hBM σ hσB
      dsimp only [Fφ, wB] at hFσ
      rw [FmOps.sat_rename, hrenB, hw_even, hw_odd,
        af.sat_forcesFm φ hqM (fun n => by cases n with | zero => exact hσM | succ n => cases n <;> simp [cons, hπM, hvdotM])] at hFσ
      have hsatσ := (af.truth_lemma φ (fun n => by cases n with | zero => exact hσM | succ n => cases n <;> simp [cons, hπM, hvdotM])).mpr ⟨q, hqG, hFσ.2⟩
      change Sat (extModel em.M G) φ (fun n => val G (cons σ (cons π vdot) n)) at hsatσ
      have heq_v2 : (fun n => val G (cons σ (cons π vdot) n)) = cons (val G σ) (cons (val G π) v) := by
        funext n; cases n with | zero => rfl | succ n => cases n with | zero => rfl | succ k => simp [cons, hvdot_val]
      rw [heq_v2] at hsatσ
      have hyeq : val G σ' = val G σ := by
        obtain ⟨y0, _, hyu⟩ := huniq (val G π) hxτ
        exact (hyu (val G σ') ⟨⟨σ', hσ'M, rfl⟩, heq_v ▸ hsat⟩).trans (hyu (val G σ) ⟨⟨σ, hσM, rfl⟩, hsatσ⟩).symm
      rw [hyeq]
      refine mem_val.mpr ⟨σ, one, hG.filter.one_mem, (hrep_spec _).mpr ⟨em.pair_mem hσM h1M, σ, hσB, ?_⟩, rfl⟩
      dsimp only [fmPairOne]
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, em.pair_mem hσM h1M])]
      rfl
    -- Apply separation in `extModel em.M G` to `val G repName` with `∃ x ∈ val G τ, φ(y, x, v)`:
    let fmImg : Fm := FmOps.bex 1 (FmOps.rename (fun k => match k with | 0 => 1 | 1 => 0 | n + 2 => n + 3) φ)
    obtain ⟨b, hbM, hb_spec⟩ := hsep fmImg (cons (val G τ) v)
      (fun n => by cases n with | zero => exact ⟨τ, hτM, rfl⟩ | succ k => exact hv k)
      (val G repName) ⟨repName, hrepM, rfl⟩
    refine ⟨b, hbM, fun y => ?_⟩
    rw [hb_spec y]
    have himg : Sat (extModel em.M G) fmImg (cons y (cons (val G τ) v)) ↔
        ∃ x ∈ val G τ, Sat (extModel em.M G) φ (cons y (cons x v)) := by
      dsimp only [fmImg]
      rw [FmOps.sat_bex htrans (by simp [cons]; exact ⟨τ, hτM, rfl⟩)]
      refine exists_congr fun x => and_congr_right fun _ => ?_
      rw [FmOps.sat_rename]
      have hc : (cons x (cons y (cons (val G τ) v)) ∘ fun k => match k with | 0 => 1 | 1 => 0 | n + 2 => n + 3) =
          cons y (cons x v) := by
        funext n; cases n with | zero => rfl | succ n => cases n <;> rfl
      rw [hc]
    rw [himg]
    exact ⟨fun ⟨hyb, hex⟩ => ⟨htrans _ ⟨repName, hrepM, rfl⟩ _ hyb, hex⟩,
      fun ⟨hyM, hex⟩ => ⟨hsub_rep y hyM hex, hex⟩⟩
  · -- Choice
    rintro a ⟨τ, hτM, rfl⟩ hne hdisj
    -- Every element of `⋃₀ (val G τ)` has a name in `S := ⋃₀ ⋃₀ ⋃₀ ⋃₀ ⋃₀ τ ∈ em.M`
    let S : ZFSet.{u} := ⋃₀ ⋃₀ ⋃₀ ⋃₀ ⋃₀ τ
    have hSM : S ∈ em.M := em.zfc.union _ (em.zfc.union _ (em.zfc.union _ (em.zfc.union _ (em.zfc.union _ hτM))))
    -- By `em.sat_of_univ`, there exists an ordinal `β ∈ em.M` and a surjection `e : β → S` in `em.M`
    -- (in fact `IsFunc β S e ∧ ∀ s ∈ S, ∃ ξ ∈ β, pair ξ s ∈ e`), AND a name `fdot ∈ em.M` for `ξ ↦ val G (e ξ)`!
    -- Even simpler: build `β, e` via `em.sat_of_univ`, and build `fdot` directly via `em.zfc.replacement`!
    let fmSurj : Fm := FmOps.ex (FmOps.ex
      (.and (FmOps.inst1 1 FmOps.fmIsOrd)
        (.and (FmOps.inst3 0 1 2 FmOps.fmIsFunc)
          (FmOps.ball 2 (FmOps.bex 2 (FmOps.inst3 2 0 1 FmOps.fmApp))))))
    have huniv_surj : ∀ w : ℕ → ZFSet.{u}, Sat Set.univ fmSurj w := by
      intro w
      dsimp only [fmSurj]
      let eqS : w 0 ≃ Shrink.{u} (w 0) := equivShrink (w 0)
      let r : Shrink.{u} (w 0) → Shrink.{u} (w 0) → Prop := WellOrderingRel
      let β : Ordinal.{u} := Ordinal.type r
      let eIso := Ordinal.enum r
      let eSet : ZFSet.{u} := ZFSet.range fun ξ : β.toZFSet =>
        ZFSet.pair ξ.1 (eqS.symm (eIso ⟨ξ.1.rank, Ordinal.toZFSet_mem_toZFSet_iff.mp (by rw [(ZFSet.isOrdinal_toZFSet β |>.mem ξ.2).toZFSet_rank_eq]; exact ξ.2)⟩)).1
      rw [FmOps.sat_ex]; refine ⟨β.toZFSet, trivial, ?_⟩
      rw [FmOps.sat_ex]; refine ⟨eSet, trivial, ?_, ?_, ?_⟩
      · rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOrd trans_univ trivial]
        exact ZFSet.isOrdinal_toZFSet β
      · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsFunc trans_univ trivial trivial trivial]
        refine ⟨?_, ?_⟩
        · intro p hp
          obtain ⟨⟨ξ, hξ⟩, rfl⟩ := ZFSet.mem_range.mp hp
          exact ZFSet.pair_mem_prod.mpr ⟨hξ, (eqS.symm (eIso _)).2⟩
        · intro ξ hξ
          refine ⟨(eqS.symm (eIso ⟨ξ.rank, Ordinal.toZFSet_mem_toZFSet_iff.mp (by rw [(ZFSet.isOrdinal_toZFSet β |>.mem hξ).toZFSet_rank_eq]; exact hξ)⟩)).1, ZFSet.mem_range.mpr ⟨⟨ξ, hξ⟩, rfl⟩, fun y hy => ?_⟩
          obtain ⟨⟨ξ', hξ'⟩, he⟩ := ZFSet.mem_range.mp hy
          obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
          subst e1; exact e2.symm
      · rw [FmOps.sat_ball trans_univ trivial]
        intro s hs
        rw [FmOps.sat_bex trans_univ trivial]
        obtain ⟨⟨a, ha⟩, hea⟩ := eIso.surjective (eqS ⟨s, hs⟩)
        refine ⟨a.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr ha, ?_⟩
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp trans_univ trivial]
        refine ZFSet.mem_range.mpr ⟨⟨a.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr ha⟩, ?_⟩
        have h1 : (eqS.symm (eIso ⟨a.toZFSet.rank, by rw [Ordinal.rank_toZFSet]; exact ha⟩)).1 = s := by
          have : (⟨a.toZFSet.rank, by rw [Ordinal.rank_toZFSet]; exact ha⟩ : Set.Iio β) = ⟨a, ha⟩ := by
            ext; exact Ordinal.rank_toZFSet a
          rw [this, hea, eqS.symm_apply_apply]
        rw [h1]; rfl
    have hsm := em.sat_of_univ (v := fun _ => S) (fun _ => hSM) huniv_surj
    dsimp only [fmSurj] at hsm
    rw [FmOps.sat_ex] at hsm; rcases hsm with ⟨β, hβM, hsm⟩
    rw [FmOps.sat_ex] at hsm; rcases hsm with ⟨e, heM, hβord, hefunc, hesurj⟩
    rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOrd em.zfc.trans (by simp [Function.comp, cons, hβM])] at hβord
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsFunc em.zfc.trans (by simp [Function.comp, cons, heM])
      (by simp [Function.comp, cons, hβM]) (by simp [Function.comp, cons, hSM])] at hefunc
    rw [FmOps.sat_ball em.zfc.trans (by simp [cons, hSM])] at hesurj
    -- Build the name `fdot ∈ em.M` for `ξ ↦ val G (e ξ)`:
    -- For each `p = pair ξ ρ ∈ e`, build `opairName one (check one ξ) ρ`!
    -- `opairName one a b := { pair ({ pair a one }) one, pair ({ pair a one, pair b one }) one }`
    -- Check `val G (opairName one a b) = ZFSet.pair (val G a) (val G b)`!
    let opairName (a b : ZFSet.{u}) : ZFSet.{u} :=
      ({ZFSet.pair ({ZFSet.pair a one} : ZFSet.{u}) one,
        ZFSet.pair ({ZFSet.pair a one, ZFSet.pair b one} : ZFSet.{u}) one} : ZFSet.{u})
    have hval_opair : ∀ a b, val G (opairName a b) = ZFSet.pair (val G a) (val G b) := by
      intro a b
      have hsing : val G ({ZFSet.pair a one} : ZFSet.{u}) = ({val G a} : ZFSet.{u}) := by
        ext z; rw [mem_val, ZFSet.mem_singleton]
        constructor
        · rintro ⟨σ, p, _, h, rfl⟩; rw [ZFSet.mem_singleton] at h; obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h; rfl
        · rintro rfl; exact ⟨a, one, hG.filter.one_mem, by simp, rfl⟩
      have hpair : val G ({ZFSet.pair a one, ZFSet.pair b one} : ZFSet.{u}) = ({val G a, val G b} : ZFSet.{u}) := by
        ext z; rw [mem_val, ZFSet.mem_pair]
        constructor
        · rintro ⟨σ, p, _, h, rfl⟩
          rcases ZFSet.mem_pair.mp h with h1 | h2
          · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h1; exact Or.inl rfl
          · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h2; exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨a, one, hG.filter.one_mem, by simp, rfl⟩
          · exact ⟨b, one, hG.filter.one_mem, by simp, rfl⟩
      ext z; rw [mem_val, ZFSet.pair, ZFSet.mem_pair]
      constructor
      · rintro ⟨σ, p, _, h, rfl⟩
        rcases ZFSet.mem_pair.mp h with h1 | h2
        · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h1; exact Or.inl hsing
        · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h2; exact Or.inr hpair
      · rintro (rfl | rfl)
        · exact ⟨{ZFSet.pair a one}, one, hG.filter.one_mem, by simp [opairName], hsing⟩
        · exact ⟨{ZFSet.pair a one, ZFSet.pair b one}, one, hG.filter.one_mem, by simp [opairName], hpair⟩
    -- Build `fdot ∈ em.M` via `em.zfc.replacement` on `e ∈ em.M`:
    -- map `pair ξ ρ ∈ e` to `pair (opairName (check one ξ) ρ) one`!
    -- Even better: via `em.sat_of_univ`, `∃ fdot, ∀ w, w ∈ fdot ↔ ∃ ξ ∈ β, ∃ ρ ∈ S, pair ξ ρ ∈ e ∧ ∃ c, ...`
    -- Actually `em.sat_of_univ` on `e, β, S, one` gives `fdot` in 15 lines using `fmCheckTable`!
    let fmIsCheck : Fm := FmOps.ex (FmOps.ex (.and (.mem 3 0)
      (.and (FmOps.inst3 1 0 4 fmCheckTable) (FmOps.inst3 1 3 2 FmOps.fmApp))))
    -- vars of `fmIsCheck`: 0 = c, 1 = x, 2 = one
    have hsat_isCheck : ∀ {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M),
        (∀ x ∈ M, ∀ o ∈ M, ∃ F ∈ M, ∃ T ∈ M, x ∈ T ∧
          Sat M fmCheckTable (fun k => match k with | 0 => F | 1 => T | _ => o)) →
        ∀ c ∈ M, ∀ x ∈ M, ∀ o ∈ M,
          Sat M fmIsCheck (fun k => match k with | 0 => c | 1 => x | _ => o) ↔ c = check o x := by
      intro M hT hEx c hcM x hxM o hoM
      dsimp only [fmIsCheck]
      rw [FmOps.sat_ex]
      constructor
      · rintro ⟨F, hFM, h1⟩
        rw [FmOps.sat_ex] at h1; rcases h1 with ⟨T, hTM, hxT, htab, happ⟩
        rw [FmOps.inst3, FmOps.sat_rename] at htab
        have hc : (cons T (cons F fun k => match k with | 0 => c | 1 => x | _ => o) ∘
            fun k => match k with | 0 => 1 | 1 => 0 | _ => 4) =
            (fun k => match k with | 0 => F | 1 => T | _ => o) := by
          funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
        rw [hc, sat_fmCheckTable hT hFM hTM] at htab
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFM])] at happ
        exact checkTable_unique hT hFM hTM htab x hxT c happ
      · rintro rfl
        obtain ⟨F, hFM, T, hTM, hxT, htab⟩ := hEx x hxM o hoM
        refine ⟨F, hFM, ?_⟩
        rw [FmOps.sat_ex]; refine ⟨T, hTM, hxT, ?_, ?_⟩
        · rw [FmOps.inst3, FmOps.sat_rename]
          have hc : (cons T (cons F fun k => match k with | 0 => check o x | 1 => x | _ => o) ∘
              fun k => match k with | 0 => 1 | 1 => 0 | _ => 4) =
              (fun k => match k with | 0 => F | 1 => T | _ => o) := by
            funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
          rwa [hc]
        · rw [sat_fmCheckTable hT hFM hTM] at htab
          obtain ⟨c', hc', _⟩ := htab.2.1.2 x hxT
          have hc'eq := checkTable_unique hT hFM hTM htab x hxT c' hc'
          rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFM])]
          exact hc'eq ▸ hc'
    -- `fmOpairName`: vars 0 = u, 1 = a, 2 = b, 3 = one
    let fmOpairName : Fm :=
      FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex
        (.and (FmOps.inst3 5 7 9 FmOps.fmIsOPair) -- v5 = pair a one
          (.and (FmOps.inst3 4 8 9 FmOps.fmIsOPair) -- v4 = pair b one
            (.and (FmOps.inst2 3 5 FmOps.fmIsSingleton) -- v3 = {v5}
              (.and (FmOps.inst3 2 5 4 FmOps.fmIsPair) -- v2 = {v5, v4}
                (.and (FmOps.inst3 1 3 9 FmOps.fmIsOPair) -- v1 = pair v3 one
                  (.and (FmOps.inst3 0 2 9 FmOps.fmIsOPair) -- v0 = pair v2 one
                    (FmOps.inst3 6 1 0 FmOps.fmIsPair)))))))))))) -- u = {v1, v0}
    -- Build `fdot` using `em.zfc.replacement` on `e ∈ em.M`!
    let fmGraphElem : Fm := FmOps.bex 2 (FmOps.bex 4
      (.and (FmOps.inst3 3 1 0 FmOps.fmIsOPair)
        (FmOps.ex (FmOps.ex (FmOps.ex
          (.and (FmOps.inst3 2 4 9 fmIsCheck) -- v2 = check one ξ
            (.and (FmOps.inst4 1 2 3 9 fmOpairName) -- v1 = opairName v2 ρ
              (FmOps.inst3 5 1 9 FmOps.fmIsOPair)))))))) -- y = pair v1 one
    -- Wait: let's check indices for `fmGraphElem` with `cons y (cons p (fun k => match k with | 0 => β | 1 => S | _ => one))`!
    -- Better: pass `(e, β, S, one)` to `em.sat_of_univ`? Wait: `em.zfc.replacement` needs `p` on `e`, and `y` is var 0, `p` is var 1, `β` is var 2, `S` is var 3, `one` is var 4!
    -- Under `bex 2` (0=ξ∈β, 1=y, 2=p, 3=β, 4=S, 5=one):
    -- Under `bex 4` (0=ρ∈S, 1=ξ, 2=y, 3=p, 4=β, 5=S, 6=one):
    -- `inst3 3 1 0 fmIsOPair`: `p = pair ξ ρ` ✓
    -- Under 3 `ex`s (0=u2, 1=u1, 2=c, 3=ρ, 4=ξ, 5=y, 6=p, 7=β, 8=S, 9=one):
    -- Actually we only need 2 `ex`s (0=u1, 1=c, 2=ρ, 3=ξ, 4=y, 5=p, 6=β, 7=S, 8=one):
    --   `inst3 1 3 8 fmIsCheck`: `c = check one ξ`
    --   `inst4 0 1 2 8 fmOpairName`: `u1 = opairName c ρ`
    --   `inst3 4 0 8 FmOps.fmIsOPair`: `y = pair u1 one`!
    -- Check `fmOpairName` in `em.M`!
    have hsat_opairName : ∀ u a b, u ∈ em.M → a ∈ em.M → b ∈ em.M →
        (Sat em.M fmOpairName (fun k => match k with | 0 => u | 1 => a | 2 => b | _ => one) ↔
          u = opairName a b) := by
      intro u a b huM haM hbM
      dsimp only [fmOpairName]
      simp only [FmOps.sat_ex]
      constructor
      · rintro ⟨v5, hv5, v4, hv4, v3, hv3, v2, hv2, v1, hv1, v0, hv0, h5, h4, h3, h2, h1, h0, hu⟩
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hv5])] at h5
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hv4])] at h4
        rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsSingleton em.zfc.trans (by simp [Function.comp, cons, hv3])] at h3
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsPair em.zfc.trans (by simp [Function.comp, cons, hv2])] at h2
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hv1])] at h1
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hv0])] at h0
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsPair em.zfc.trans (by simp [Function.comp, cons, huM])] at hu
        simp only [Function.comp, cons] at h5 h4 h3 h2 h1 h0 hu
        rw [hu, h1, h0, h3, h2, h5, h4]
      · rintro rfl
        have h5M := em.pair_mem haM h1M
        have h4M := em.pair_mem hbM h1M
        have h3M : ({ZFSet.pair a one} : ZFSet.{u}) ∈ em.M := by rw [← ZFSet.pair_eq_singleton]; exact em.zfc.pairing _ h5M _ h5M
        have h2M : ({ZFSet.pair a one, ZFSet.pair b one} : ZFSet.{u}) ∈ em.M := em.zfc.pairing _ h5M _ h4M
        have h1M' := em.pair_mem h3M h1M
        have h0M' := em.pair_mem h2M h1M
        refine ⟨_, h5M, _, h4M, _, h3M, _, h2M, _, h1M', _, h0M', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, h5M])]; rfl
        · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, h4M])]; rfl
        · rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsSingleton em.zfc.trans (by simp [Function.comp, cons, h3M])]; rfl
        · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsPair em.zfc.trans (by simp [Function.comp, cons, h2M])]; rfl
        · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, h1M'])]; rfl
        · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, h0M'])]; rfl
        · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsPair em.zfc.trans (by simp [Function.comp, cons, huM])]; rfl
    have hExCheck_em : ∀ x ∈ em.M, ∀ o ∈ em.M, ∃ F ∈ em.M, ∃ T ∈ em.M, x ∈ T ∧
        Sat em.M fmCheckTable (fun k => match k with | 0 => F | 1 => T | _ => o) := by
      intro x hxM o hoM
      let qC : Fm := FmOps.ex (FmOps.ex (.and (.mem 2 0) (FmOps.inst3 1 0 3 fmCheckTable)))
      have hunivC : ∀ w : ℕ → ZFSet.{u}, Sat Set.univ qC w := by
        intro w; dsimp only [qC]
        let T := ZFSet.vonNeumann (Order.succ (w 0).rank)
        let F := ZFSet.range fun y : T => ZFSet.pair y.1 (check (w 1) y.1)
        rw [FmOps.sat_ex]; refine ⟨F, trivial, ?_⟩
        rw [FmOps.sat_ex]; refine ⟨T, trivial, ZFSet.mem_vonNeumann_succ _, ?_⟩
        rw [FmOps.inst3, FmOps.sat_rename]
        have hc : (cons T (cons F w) ∘ fun k => match k with | 0 => 1 | 1 => 0 | _ => 3) =
            (fun k => match k with | 0 => F | 1 => T | _ => w 1) := by funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
        rw [hc, sat_fmCheckTable trans_univ trivial trivial]
        refine ⟨fun a ha b hb => by rw [ZFSet.mem_vonNeumann] at ha ⊢; exact (ZFSet.rank_lt_of_mem hb).trans ha,
          ⟨fun p hp => by obtain ⟨⟨y, hy⟩, rfl⟩ := ZFSet.mem_range.mp hp; exact ⟨y, hy, check (w 1) y, rfl⟩,
           fun y hy => ⟨check (w 1) y, ZFSet.mem_range.mpr ⟨⟨y, hy⟩, rfl⟩, fun c hc => by
             obtain ⟨⟨y', _⟩, he⟩ := ZFSet.mem_range.mp hc; obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he; subst e1; exact e2.symm⟩⟩,
          fun y hy c _ hyc => by
            obtain ⟨⟨y', _⟩, he⟩ := ZFSet.mem_range.mp hyc; obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he; subst e1; subst e2
            refine ⟨fun u hu => ?_, fun z hzy cz _ hzcz => ?_⟩
            · obtain ⟨z, hzy, rfl⟩ := mem_check.mp hu
              have hzT : z ∈ T := by rw [ZFSet.mem_vonNeumann] at hy ⊢; exact (ZFSet.rank_lt_of_mem hzy).trans hy
              exact ⟨z, hzy, check (w 1) z, trivial, ZFSet.mem_range.mpr ⟨⟨z, hzT⟩, rfl⟩, rfl⟩
            · obtain ⟨⟨z', _⟩, he'⟩ := ZFSet.mem_range.mp hzcz; obtain ⟨e1', e2'⟩ := ZFSet.pair_inj.mp he'; subst e1'; subst e2'
              exact mem_check.mpr ⟨z', hzy, rfl⟩⟩
      have hmC := em.sat_of_univ (v := fun k => match k with | 0 => x | _ => o) (fun k => by cases k <;> simp [hxM, hoM]) hunivC
      dsimp only [qC] at hmC
      rw [FmOps.sat_ex] at hmC; rcases hmC with ⟨F, hFM, hmC⟩
      rw [FmOps.sat_ex] at hmC; rcases hmC with ⟨T, hTM, hxT, htab⟩
      rw [FmOps.inst3, FmOps.sat_rename] at htab
      have hc : (cons T (cons F fun k => match k with | 0 => x | _ => o) ∘ fun k => match k with | 0 => 1 | 1 => 0 | _ => 3) =
          (fun k => match k with | 0 => F | 1 => T | _ => o) := by funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
      rw [hc] at htab
      exact ⟨F, hFM, T, hTM, hxT, htab⟩
    let fmG : Fm := FmOps.bex 2 (FmOps.bex 4
      (.and (FmOps.inst3 3 1 0 FmOps.fmIsOPair)
        (FmOps.ex (FmOps.ex
          (.and (FmOps.inst3 1 3 8 fmIsCheck)
            (.and (FmOps.inst4 0 1 2 8 fmOpairName)
              (FmOps.inst3 4 0 8 FmOps.fmIsOPair)))))))
    let vG : ℕ → ZFSet.{u} := fun k => match k with | 0 => β | 1 => S | _ => one
    have hvGM : ∀ n, vG n ∈ em.M := fun n => by
      cases n with | zero => exact hβM | succ n => cases n with | zero => exact hSM | succ _ => exact h1M
    have hG_iff : ∀ p ∈ e, ∀ y ∈ em.M,
        Sat em.M fmG (cons y (cons p vG)) ↔
        ∃ ξ ∈ β, ∃ ρ ∈ S, p = ZFSet.pair ξ ρ ∧ y = ZFSet.pair (opairName (check one ξ) ρ) one := by
      intro p hp y hyM
      have hpM := em.zfc.trans e heM p hp
      dsimp only [fmG]
      rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vG, hβM])]
      refine exists_congr fun ξ => and_congr_right fun hξ => ?_
      have hξM := em.zfc.trans β hβM ξ hξ
      rw [FmOps.sat_bex em.zfc.trans (by simp [cons, vG, hSM])]
      refine exists_congr fun ρ => and_congr_right fun hρ => ?_
      have hρM := em.zfc.trans S hSM ρ hρ
      simp only [Sat]
      refine and_congr ?_ ?_
      · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpM])]
        rfl
      · simp only [FmOps.sat_ex]
        constructor
        · rintro ⟨c, hcM, u1, hu1M, hc_eq, hu1_eq, hy_eq⟩
          rw [FmOps.inst3, FmOps.sat_rename] at hc_eq
          have hc1 : (cons u1 (cons c (cons ρ (cons ξ (cons y (cons p vG))))) ∘
              fun k => match k with | 0 => 1 | 1 => 3 | _ => 8) =
              (fun k => match k with | 0 => c | 1 => ξ | _ => one) := by
            funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
          rw [hc1, hsat_isCheck em.zfc.trans hExCheck_em c hcM ξ hξM one h1M] at hc_eq
          rw [FmOps.inst4, FmOps.sat_rename] at hu1_eq
          have hc2 : (cons u1 (cons c (cons ρ (cons ξ (cons y (cons p vG))))) ∘
              fun k => match k with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 8) =
              (fun k => match k with | 0 => u1 | 1 => c | 2 => ρ | _ => one) := by
            funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
          rw [hc2, hsat_opairName u1 c ρ hu1M hcM hρM] at hu1_eq
          rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hyM])] at hy_eq
          simp only [Function.comp, cons] at hy_eq
          rw [hy_eq, hu1_eq, hc_eq]
          rfl
        · rintro rfl
          have hcM := em.check_mem h1M hξM
          have hu1M : opairName (check one ξ) ρ ∈ em.M := by
            have h5M := em.pair_mem hcM h1M
            have h4M := em.pair_mem hρM h1M
            have h3M : ({ZFSet.pair (check one ξ) one} : ZFSet.{u}) ∈ em.M := by rw [← ZFSet.pair_eq_singleton]; exact em.zfc.pairing _ h5M _ h5M
            have h2M : ({ZFSet.pair (check one ξ) one, ZFSet.pair ρ one} : ZFSet.{u}) ∈ em.M := em.zfc.pairing _ h5M _ h4M
            exact em.zfc.pairing _ (em.pair_mem h3M h1M) _ (em.pair_mem h2M h1M)
          refine ⟨check one ξ, hcM, opairName (check one ξ) ρ, hu1M, ?_, ?_, ?_⟩
          · rw [FmOps.inst3, FmOps.sat_rename]
            have hc1 : (cons (opairName (check one ξ) ρ) (cons (check one ξ) (cons ρ (cons ξ (cons (ZFSet.pair (opairName (check one ξ) ρ) one) (cons p vG))))) ∘
                fun k => match k with | 0 => 1 | 1 => 3 | _ => 8) =
                (fun k => match k with | 0 => check one ξ | 1 => ξ | _ => one) := by
              funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
            rw [hc1, hsat_isCheck em.zfc.trans hExCheck_em _ hcM ξ hξM one h1M]
          · rw [FmOps.inst4, FmOps.sat_rename]
            have hc2 : (cons (opairName (check one ξ) ρ) (cons (check one ξ) (cons ρ (cons ξ (cons (ZFSet.pair (opairName (check one ξ) ρ) one) (cons p vG))))) ∘
                fun k => match k with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 8) =
                (fun k => match k with | 0 => opairName (check one ξ) ρ | 1 => check one ξ | 2 => ρ | _ => one) := by
              funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
            rw [hc2, hsat_opairName _ _ ρ hu1M hcM hρM]
          · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, em.pair_mem hu1M h1M])]
            rfl
    obtain ⟨fdot, hfdotM, hfdot_spec⟩ := em.zfc.replacement fmG vG hvGM e heM (by
      intro p hp
      obtain ⟨ξ, hξ, ρ, hρ, rfl⟩ := ZFSet.mem_prod.mp (hefunc.1 hp)
      have hξM := em.zfc.trans β hβM ξ hξ
      have hρM := em.zfc.trans S hSM ρ hρ
      have hcM := em.check_mem h1M hξM
      have hu1M : opairName (check one ξ) ρ ∈ em.M := by
        have h5M := em.pair_mem hcM h1M
        have h4M := em.pair_mem hρM h1M
        have h3M : ({ZFSet.pair (check one ξ) one} : ZFSet.{u}) ∈ em.M := by rw [← ZFSet.pair_eq_singleton]; exact em.zfc.pairing _ h5M _ h5M
        have h2M : ({ZFSet.pair (check one ξ) one, ZFSet.pair ρ one} : ZFSet.{u}) ∈ em.M := em.zfc.pairing _ h5M _ h4M
        exact em.zfc.pairing _ (em.pair_mem h3M h1M) _ (em.pair_mem h2M h1M)
      refine ⟨ZFSet.pair (opairName (check one ξ) ρ) one,
        ⟨em.pair_mem hu1M h1M, (hG_iff _ hp _ (em.pair_mem hu1M h1M)).mpr ⟨ξ, hξ, ρ, hρ, rfl, rfl⟩⟩, ?_⟩
      rintro y ⟨hyM, hs⟩
      obtain ⟨ξ', _, ρ', _, heq, rfl⟩ := (hG_iff _ hp y hyM).mp hs
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
      rfl)
    let f : ZFSet.{u} := val G fdot
    have hf_ext : f ∈ extModel em.M G := ⟨fdot, hfdotM, rfl⟩
    have hf_iff : ∀ ξ z, ZFSet.pair ξ z ∈ f ↔ ∃ ρ ∈ S, ZFSet.pair ξ ρ ∈ e ∧ val G ρ = z := by
      intro ξ z
      dsimp only [f]
      rw [mem_val]
      constructor
      · rintro ⟨u, q, _, hmem, heq⟩
        obtain ⟨_, p, hp, hs⟩ := (hfdot_spec _).mp hmem
        obtain ⟨ξ', hξ', ρ, hρ, rfl, heq2⟩ := (hG_iff p hp _ (em.zfc.trans _ hfdotM _ hmem)).mp hs
        obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp heq2
        rw [hval_opair, val_check hG.filter.one_mem] at heq
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
        exact ⟨ρ, hρ, hp, rfl⟩
      · rintro ⟨ρ, hρ, hp, rfl⟩
        have hξ : ξ ∈ β := (ZFSet.pair_mem_prod.mp (hefunc.1 hp)).1
        have hξM := em.zfc.trans β hβM ξ hξ
        have hρM := em.zfc.trans S hSM ρ hρ
        have hcM := em.check_mem h1M hξM
        have hu1M : opairName (check one ξ) ρ ∈ em.M := by
          have h5M := em.pair_mem hcM h1M
          have h4M := em.pair_mem hρM h1M
          have h3M : ({ZFSet.pair (check one ξ) one} : ZFSet.{u}) ∈ em.M := by rw [← ZFSet.pair_eq_singleton]; exact em.zfc.pairing _ h5M _ h5M
          have h2M : ({ZFSet.pair (check one ξ) one, ZFSet.pair ρ one} : ZFSet.{u}) ∈ em.M := em.zfc.pairing _ h5M _ h4M
          exact em.zfc.pairing _ (em.pair_mem h3M h1M) _ (em.pair_mem h2M h1M)
        refine ⟨opairName (check one ξ) ρ, one, hG.filter.one_mem,
          (hfdot_spec _).mpr ⟨em.pair_mem hu1M h1M, _, hp, (hG_iff _ hp _ (em.pair_mem hu1M h1M)).mpr ⟨ξ, hξ, ρ, hρ, rfl, rfl⟩⟩, ?_⟩
        rw [hval_opair, val_check hG.filter.one_mem]
    -- Show `⋃₀ (val G τ) ∈ extModel em.M G` (already proved in `union`, wait: we haven't fixed `dom2` yet — let's use `hunion` helper or wait!)
    -- Actually, we can apply `hsep` to `⋃₀ (val G τ)` once we know `⋃₀ (val G τ) ∈ extModel em.M G`!
    -- Even better, let's get `U := val G { pair ρ one | ρ ∈ S } ∈ extModel em.M G` (SUPER EASY! Just 5 lines, no need for `⋃₀ (val G τ)`!):
    let fmPairOneS : Fm := FmOps.inst3 0 1 2 FmOps.fmIsOPair
    obtain ⟨Udot, hUdotM, hUdot_spec⟩ := em.zfc.replacement fmPairOneS (fun _ => one) (fun _ => h1M) S hSM (by
      intro ρ hρ
      have hρM := em.zfc.trans S hSM ρ hρ
      refine ⟨ZFSet.pair ρ one, ⟨em.pair_mem hρM h1M, ?_⟩, fun y ⟨hyM, hs⟩ => ?_⟩
      · dsimp only [fmPairOneS]; rw [FmOps.inst3, FmOps.sat_rename,
          FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, em.pair_mem hρM h1M])]; rfl
      · dsimp only [fmPairOneS] at hs; rw [FmOps.inst3, FmOps.sat_rename,
          FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hyM])] at hs; exact hs)
    have hU_cov : ∀ x ∈ val G τ, ∀ z ∈ x, z ∈ val G Udot := by
      intro x hx z hz
      obtain ⟨σ, p, _, h1, rfl⟩ := mem_val.mp hx
      obtain ⟨ρ, q, _, h2, rfl⟩ := mem_val.mp hz
      have hσ_mem : σ ∈ ⋃₀ ⋃₀ τ := pair_fst_mem_sUnion_sUnion h1
      have hρ_mem : ρ ∈ S := by
        have h1' := pair_fst_mem_sUnion_sUnion h2
        rw [ZFSet.mem_sUnion] at h1'
        obtain ⟨u, hu, hρu⟩ := h1'
        rw [ZFSet.mem_sUnion] at hu
        obtain ⟨v, hv, huv⟩ := hu
        exact ZFSet.mem_sUnion.mpr ⟨u, ZFSet.mem_sUnion.mpr ⟨v, ZFSet.mem_sUnion.mpr ⟨σ, hσ_mem, hv⟩, huv⟩, hρu⟩
      have hρM := em.zfc.trans S hSM ρ hρ_mem
      refine mem_val.mpr ⟨ρ, one, hG.filter.one_mem, (hUdot_spec _).mpr ⟨em.pair_mem hρM h1M, ρ, hρ_mem, ?_⟩, rfl⟩
      dsimp only [fmPairOneS]
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, em.pair_mem hρM h1M])]
      rfl
    -- Now separate `c ⊆ val G Udot` with formula:
    -- vars: 0 = z, 1 = val G τ (a), 2 = β, 3 = f
    -- `∃ x ∈ a, z ∈ x ∧ ∃ ξ ∈ β, pair ξ z ∈ f ∧ ∀ η ∈ ξ, ∀ w ∈ x, ¬ (pair η w ∈ f)`
    let fmCh : Fm := FmOps.bex 1
      (.and (.mem 1 0)
        (FmOps.bex 3
          (.and (FmOps.inst3 5 0 2 FmOps.fmApp)
            (FmOps.ball 0 (FmOps.ball 2 (.neg (FmOps.inst3 7 1 0 FmOps.fmApp)))))))
    have hβ_ext : β ∈ extModel em.M G := ⟨check one β, em.check_mem h1M hβM, val_check hG.filter.one_mem β⟩
    obtain ⟨c, hc_ext, hc_spec⟩ := hsep fmCh (fun k => match k with | 0 => val G τ | 1 => β | _ => f)
      (fun k => by cases k with | zero => exact ⟨τ, hτM, rfl⟩ | succ k => cases k <;> simp [hβ_ext, hf_ext])
      (val G Udot) ⟨Udot, hUdotM, rfl⟩
    have hc_iff : ∀ z, z ∈ c ↔ z ∈ val G Udot ∧
        ∃ x ∈ val G τ, z ∈ x ∧ ∃ ξ ∈ β, ZFSet.pair ξ z ∈ f ∧
          ∀ η ∈ ξ, ∀ w ∈ x, ZFSet.pair η w ∉ f := by
      intro z
      rw [hc_spec z]
      refine and_congr_right fun hzU => ?_
      dsimp only [fmCh]
      rw [FmOps.sat_bex htrans (by simp [cons]; exact ⟨τ, hτM, rfl⟩)]
      refine exists_congr fun x => and_congr_right fun hx => ?_
      have hx_ext := htrans _ ⟨τ, hτM, rfl⟩ x hx
      simp only [Sat, cons]
      refine and_congr Iff.rfl ?_
      rw [FmOps.sat_bex htrans (by simp [cons, hβ_ext])]
      refine exists_congr fun ξ => and_congr_right fun hξ => ?_
      have hξ_ext := htrans _ hβ_ext ξ hξ
      simp only [Sat, FmOps.inst3, FmOps.sat_rename]
      rw [FmOps.sat_fmApp htrans (by simp [Function.comp, cons, hf_ext])]
      refine and_congr Iff.rfl ?_
      rw [FmOps.sat_ball htrans (by simp [cons, hξ_ext])]
      refine forall₂_congr fun η hη => ?_
      rw [FmOps.sat_ball htrans (by simp [cons, hx_ext])]
      refine forall₂_congr fun w hw => ?_
      simp only [Sat, FmOps.inst3, FmOps.sat_rename]
      rw [FmOps.sat_fmApp htrans (by simp [Function.comp, cons, hf_ext])]
      rfl
    refine ⟨c, hc_ext, fun x hx => ?_⟩
    -- Nonempty set `{ ξ ∈ β | ∃ w ∈ x, pair ξ w ∈ f }` has a `∈`-minimal element `ξ0`!
    let Aset : Set ZFSet.{u} := { ξ | ξ ∈ β ∧ ∃ w ∈ x, ZFSet.pair ξ w ∈ f }
    have hAne : Aset.Nonempty := by
      obtain ⟨z, hzx⟩ := hne x hx
      obtain ⟨σ, p, _, h1, rfl⟩ := mem_val.mp hx
      obtain ⟨ρ, q, _, h2, rfl⟩ := mem_val.mp hzx
      have hσ_mem : σ ∈ ⋃₀ ⋃₀ τ := pair_fst_mem_sUnion_sUnion h1
      have hρS : ρ ∈ S := by
        have h1' := pair_fst_mem_sUnion_sUnion h2
        rw [ZFSet.mem_sUnion] at h1'
        obtain ⟨u, hu, hρu⟩ := h1'
        rw [ZFSet.mem_sUnion] at hu
        obtain ⟨v, hv, huv⟩ := hu
        exact ZFSet.mem_sUnion.mpr ⟨u, ZFSet.mem_sUnion.mpr ⟨v, ZFSet.mem_sUnion.mpr ⟨σ, hσ_mem, hv⟩, huv⟩, hρu⟩
      have hsur := hesurj ρ hρS
      rw [FmOps.sat_bex em.zfc.trans (by simp [cons, hβM])] at hsur
      rcases hsur with ⟨ξ, hξβ, hξρ⟩
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, heM])] at hξρ
      exact ⟨ξ, hξβ, val G ρ, hzx, (hf_iff ξ (val G ρ)).mpr ⟨ρ, hρS, hξρ, rfl⟩⟩
    obtain ⟨ξ0, ⟨hξ0β, z0, hz0x, hξ0z0⟩, hmin⟩ := ZFSet.mem_wf.has_min Aset hAne
    refine ⟨z0, ⟨hz0x, (hc_iff z0).mpr ⟨hU_cov x hx z0 hz0x, x, hx, hz0x, ξ0, hξ0β, hξ0z0,
      fun η hη w hwx hηw => hmin η ⟨hβord.mem_trans hη hξ0β, w, hwx, hηw⟩ hη⟩⟩, ?_⟩
    rintro z' ⟨hz'x, hz'c⟩
    obtain ⟨_, x', hx', hz'x', ξ', hξ'β, hξ'z', hmin'⟩ := (hc_iff z').mp hz'c
    have hxx' : x = x' := hdisj x hx x' hx' z' hz'x hz'x'
    subst hxx'
    have hξeq : ξ' = ξ0 := by
      rcases (hβord.mem hξ'β).mem_trichotomous (hβord.mem hξ0β) with hlt | heq | hgt
      · exact (hmin ξ' ⟨hξ'β, z', hz'x, hξ'z'⟩ hlt).elim
      · exact heq
      · exact (hmin' ξ0 hgt z0 hz0x hξ0z0).elim
    subst hξeq
    obtain ⟨ρ1, _, h1e, rfl⟩ := (hf_iff ξ' z').mp hξ'z'
    obtain ⟨ρ0, _, h0e, rfl⟩ := (hf_iff ξ' z0).mp hξ0z0
    obtain ⟨ρu, _, hρuniq⟩ := hefunc.2 ξ' hξ'β
    have : ρ1 = ρ0 := (hρuniq ρ1 h1e).trans (hρuniq ρ0 h0e).symm
    rw [this]

/-! ## Section 4: Class Forcing `E` over `em0 : ElemTransModel` and `IsTransModelZFC (extModel em0.M G)` -/

noncomputable def omegaZF : ZFSet.{u} := Ordinal.omega0.toZFSet
noncomputable def twoZF : ZFSet.{u} := (2 : Ordinal.{u}).toZFSet

theorem mem_twoZF {z : ZFSet.{u}} : z ∈ twoZF ↔ z = ∅ ∨ z = ({∅} : ZFSet.{u}) := by
  dsimp only [twoZF]
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have ha2 : a < (2 : ℕ) := by simpa using ha
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (ha.trans (by exact_mod_cast Ordinal.natCast_lt_omega0 2))
    have hn : n < 2 := by exact_mod_cast ha2
    interval_cases n
    · left; exact Ordinal.toZFSet_zero
    · right
      have : ((1 : ℕ) : Ordinal.{u}) = 0 + 1 := by simp
      rw [this, Ordinal.toZFSet_add_one, Ordinal.toZFSet_zero]
      ext w; simp
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, Ordinal.toZFSet_zero⟩
    · refine ⟨1, by norm_num, ?_⟩
      have : (1 : Ordinal.{u}) = 0 + 1 := by simp
      rw [this, Ordinal.toZFSet_add_one, Ordinal.toZFSet_zero]
      ext w; simp

theorem twoZF_mem (em : ElemTransModel.{u}) : twoZF ∈ em.M := by
  have h0 : (∅ : ZFSet.{u}) ∈ em.M := em.empty_mem
  have h1 : ({∅} : ZFSet.{u}) ∈ em.M := by rw [← ZFSet.pair_eq_singleton]; exact em.zfc.pairing _ h0 _ h0
  have h2 : ({∅, {∅}} : ZFSet.{u}) ∈ em.M := em.zfc.pairing _ h0 _ h1
  have heq : ({∅, {∅}} : ZFSet.{u}) = twoZF := by ext z; simp [mem_twoZF]
  exact heq ▸ h2

/-! ### Stage recursion in `Set.univ` -/

private theorem exists_type_eq (o : Ordinal.{u}) :
    ∃ (α : Type u) (r : α → α → Prop), ∃ _ : IsWellOrder α r, o = Ordinal.type r :=
  Ordinal.inductionOn o fun α r _ => ⟨α, r, inferInstance, rfl⟩

theorem exists_injFunc_iff_card_le (o : Ordinal.{u}) (Y : ZFSet.{u}) :
    (∃ f : ZFSet.{u}, ZFSet.IsFunc o.toZFSet Y f ∧
      ∀ a1 ∈ o.toZFSet, ∀ a2 ∈ o.toZFSet, ∀ b ∈ Y,
        ZFSet.pair a1 b ∈ f → ZFSet.pair a2 b ∈ f → a1 = a2) ↔
    o.card ≤ Cardinal.mk (Shrink.{u} Y) := by
  have hmk_o : Cardinal.mk (Shrink.{u} o.toZFSet) = o.card := by
    obtain ⟨α, r, _, rfl⟩ := exists_type_eq o
    let e1 : (Ordinal.type r).toZFSet ≃ Set.Iio (Ordinal.type r) :=
      { toFun := fun x => ⟨x.1.rank, Ordinal.toZFSet_mem_toZFSet_iff.mp
          (by rw [(ZFSet.isOrdinal_toZFSet (Ordinal.type r) |>.mem x.2).toZFSet_rank_eq]; exact x.2)⟩
        invFun := fun a => ⟨a.1.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr a.2⟩
        left_inv := fun x => Subtype.ext ((ZFSet.isOrdinal_toZFSet (Ordinal.type r) |>.mem x.2).toZFSet_rank_eq)
        right_inv := fun a => Subtype.ext (Ordinal.rank_toZFSet a.1) }
    rw [Cardinal.mk_congr ((equivShrink (Ordinal.type r).toZFSet).symm.trans (e1.trans (Ordinal.enum r).toEquiv)),
      Ordinal.card_type r]
  rw [← hmk_o, Cardinal.le_def]
  constructor
  · rintro ⟨f, hfunc, hinj⟩
    have hfun : ∀ x : o.toZFSet, ∃ y : Y, ZFSet.pair x.1 y.1 ∈ f := fun x => by
      obtain ⟨b, hb, _⟩ := hfunc.2 x.1 x.2
      exact ⟨⟨b, (ZFSet.pair_mem_prod.mp (hfunc.1 hb)).2⟩, hb⟩
    let g : Shrink.{u} o.toZFSet → Shrink.{u} Y := fun x =>
      equivShrink Y (Classical.choose (hfun ((equivShrink o.toZFSet).symm x)))
    refine ⟨⟨g, fun x1 x2 hg => ?_⟩⟩
    have heq := (equivShrink Y).injective hg
    have h1 := Classical.choose_spec (hfun ((equivShrink o.toZFSet).symm x1))
    have h2 := Classical.choose_spec (hfun ((equivShrink o.toZFSet).symm x2))
    rw [heq] at h1
    have hsub := hinj _ ((equivShrink o.toZFSet).symm x1).2 _ ((equivShrink o.toZFSet).symm x2).2
      _ (Classical.choose (hfun ((equivShrink o.toZFSet).symm x2))).2 h1 h2
    exact (equivShrink o.toZFSet).symm.injective (Subtype.ext hsub)
  · rintro ⟨emb⟩
    let g : o.toZFSet → Y := fun x => (equivShrink Y).symm (emb (equivShrink o.toZFSet x))
    let f : ZFSet.{u} := ZFSet.range fun x : o.toZFSet => ZFSet.pair x.1 (g x).1
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hp
      exact ZFSet.pair_mem_prod.mpr ⟨x.2, (g x).2⟩
    · intro a ha
      refine ⟨(g ⟨a, ha⟩).1, ZFSet.mem_range.mpr ⟨⟨a, ha⟩, rfl⟩, fun b hb => ?_⟩
      obtain ⟨x, hx⟩ := ZFSet.mem_range.mp hb
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp hx
      have : x = ⟨a, ha⟩ := Subtype.ext e1
      subst this; exact e2.symm
    · intro a1 ha1 a2 ha2 b _ h1 h2
      obtain ⟨x1, hx1⟩ := ZFSet.mem_range.mp h1
      obtain ⟨x2, hx2⟩ := ZFSet.mem_range.mp h2
      obtain ⟨e1, eb1⟩ := ZFSet.pair_inj.mp hx1
      obtain ⟨e2, eb2⟩ := ZFSet.pair_inj.mp hx2
      have hgx : g x1 = g x2 := Subtype.ext (eb1.trans eb2.symm)
      have hx : x1 = x2 := (equivShrink o.toZFSet).injective (emb.injective ((equivShrink Y).symm.injective hgx))
      rw [← e1, ← e2, hx]

/-- `stageUniv o = (V_o, E_≤o, L_o, A_o)` in `Set.univ`. -/
noncomputable def stageUniv : Ordinal.{u} → (ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) :=
  WellFounded.fix (wellFounded_lt (α := Ordinal.{u})) fun o rec =>
    let Vo : ZFSet.{u} := ZFSet.vonNeumann o
    let recA : o.toZFSet → ZFSet.{u} := fun ξ =>
      (rec ξ.1.rank (Ordinal.toZFSet_mem_toZFSet_iff.mp
        (by rw [(ZFSet.isOrdinal_toZFSet o |>.mem ξ.2).toZFSet_rank_eq]; exact ξ.2))).2.2.2
    let bigA : ZFSet.{u} := ZFSet.iUnion recA
    let Eo : ZFSet.{u} := (ZFSet.powerset (ZFSet.prod o.toZFSet bigA)).sep fun p =>
      ∃ δ : ZFSet.{u}, (δ ∈ o.toZFSet ∨ δ = o.toZFSet) ∧ FmOps.IsFuncOn δ p ∧
        ∀ ξ ∈ δ, ∀ a, ZFSet.pair ξ a ∈ p →
          ∃ hξ : ξ ∈ o.toZFSet, a ∈ recA ⟨ξ, hξ⟩
    let Yo : ZFSet.{u} := omegaZF ∪ Eo ∪ Vo
    let Lo : ZFSet.{u} := (Order.succ (Cardinal.mk (Shrink.{u} Yo))).ord.toZFSet
    let Ao : ZFSet.{u} := (ZFSet.powerset (ZFSet.prod Lo twoZF)).sep fun f =>
      ∃ δ ∈ Lo, ZFSet.IsFunc δ twoZF f
    (Vo, Eo, Lo, Ao)

noncomputable def stageV_u (o : Ordinal.{u}) : ZFSet.{u} := (stageUniv o).1
noncomputable def stageE_u (o : Ordinal.{u}) : ZFSet.{u} := (stageUniv o).2.1
noncomputable def stageL_u (o : Ordinal.{u}) : ZFSet.{u} := (stageUniv o).2.2.1
noncomputable def stageA_u (o : Ordinal.{u}) : ZFSet.{u} := (stageUniv o).2.2.2

theorem stageV_u_eq (o : Ordinal.{u}) : stageV_u o = ZFSet.vonNeumann o := by
  dsimp only [stageV_u, stageUniv]; rw [WellFounded.fix_eq]

theorem stageL_u_eq (o : Ordinal.{u}) :
    stageL_u o = (Order.succ (Cardinal.mk (Shrink.{u} ((omegaZF ∪ stageE_u o ∪ stageV_u o : ZFSet.{u}))))).ord.toZFSet := by
  change (stageUniv o).2.2.1 =
    (Order.succ (Cardinal.mk (Shrink.{u} ((omegaZF ∪ (stageUniv o).2.1 ∪ (stageUniv o).1 : ZFSet.{u}))))).ord.toZFSet
  set t := stageUniv o with ht
  rw [stageUniv, WellFounded.fix_eq] at ht
  rw [ht]

theorem mem_stageA_u {o f : ZFSet.{u}} (ho : o.IsOrdinal) :
    f ∈ stageA_u o.rank ↔ ∃ δ ∈ stageL_u o.rank, ZFSet.IsFunc δ twoZF f := by
  dsimp only [stageA_u, stageL_u, stageUniv]
  rw [WellFounded.fix_eq, ZFSet.mem_sep]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨δ, hδ, hfunc⟩
    refine ⟨ZFSet.mem_powerset.mpr ?_, δ, hδ, hfunc⟩
    intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hfunc.1 hp)
    exact ZFSet.pair_mem_prod.mpr ⟨(ZFSet.isOrdinal_toZFSet _).mem_trans ha hδ, hb⟩

theorem mem_stageE_u {o : Ordinal.{u}} {p : ZFSet.{u}} :
    p ∈ stageE_u o ↔
      ∃ δ : ZFSet.{u}, (δ ∈ o.toZFSet ∨ δ = o.toZFSet) ∧ FmOps.IsFuncOn δ p ∧
        ∀ ξ ∈ δ, ∀ a, ZFSet.pair ξ a ∈ p → a ∈ stageA_u ξ.rank := by
  have hrecA : ∀ ξ : o.toZFSet,
      (stageUniv ξ.1.rank).2.2.2 = stageA_u ξ.1.rank := fun _ => rfl
  dsimp only [stageE_u, stageUniv]
  rw [WellFounded.fix_eq, ZFSet.mem_sep]
  constructor
  · rintro ⟨_, δ, hδ, hfunc, hval⟩
    refine ⟨δ, hδ, hfunc, fun ξ hξ a hξa => ?_⟩
    obtain ⟨hξo, ha⟩ := hval ξ hξ a hξa
    exact ha
  · rintro ⟨δ, hδ, hfunc, hval⟩
    have hδsub : δ ⊆ o.toZFSet := by
      rcases hδ with h | rfl
      · exact (ZFSet.isOrdinal_toZFSet o).subset_of_mem h
      · exact subset_rfl
    refine ⟨ZFSet.mem_powerset.mpr ?_, δ, hδ, hfunc, fun ξ hξ a hξa => ⟨hδsub hξ, hval ξ hξ a hξa⟩⟩
    intro z hz
    obtain ⟨ξ, hξ, a, rfl⟩ := hfunc.1 z hz
    refine ZFSet.pair_mem_prod.mpr ⟨hδsub hξ, ZFSet.mem_iUnion.mpr ⟨⟨ξ, hδsub hξ⟩, hval ξ hξ a hz⟩⟩

theorem stageE_u_mono {o1 o2 : Ordinal.{u}} (h : o1 ≤ o2) : stageE_u o1 ⊆ stageE_u o2 := by
  intro p hp
  obtain ⟨δ, hδ, hfunc, hval⟩ := mem_stageE_u.mp hp
  refine mem_stageE_u.mpr ⟨δ, ?_, hfunc, hval⟩
  rcases hδ with h1 | rfl
  · exact Or.inl (Ordinal.toZFSet_monotone h h1)
  · rcases lt_or_eq_of_le h with hlt | rfl
    · exact Or.inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
    · exact Or.inr rfl

theorem stageV_u_mono {o1 o2 : Ordinal.{u}} (h : o1 ≤ o2) : stageV_u o1 ⊆ stageV_u o2 := by
  intro z hz
  rw [stageV_u_eq, ZFSet.mem_vonNeumann] at hz ⊢
  exact lt_of_lt_of_le hz h

theorem stageL_u_card_regular (o : Ordinal.{u}) :
    (Order.succ (Cardinal.mk (Shrink.{u} ((omegaZF ∪ stageE_u o ∪ stageV_u o : ZFSet.{u}))))).IsRegular := by
  apply Cardinal.isRegular_succ
  let Yo : ZFSet.{u} := omegaZF ∪ stageE_u o ∪ stageV_u o
  have hle : Cardinal.mk (Shrink.{u} omegaZF) ≤ Cardinal.mk (Shrink.{u} Yo) := by
    refine Cardinal.mk_le_of_injective (f := fun x => equivShrink Yo ⟨((equivShrink omegaZF).symm x).1, by
      simp [Yo, ((equivShrink omegaZF).symm x).2]⟩) ?_
    intro a b hab
    have h1 : ((equivShrink omegaZF).symm a).1 = ((equivShrink omegaZF).symm b).1 :=
      congrArg (Subtype.val : Yo → ZFSet.{u}) ((equivShrink Yo).injective hab)
    exact (equivShrink omegaZF).symm.injective (Subtype.ext h1)
  have hinf : Infinite (Shrink.{u} omegaZF) :=
    Infinite.of_injective (fun n : ℕ => equivShrink omegaZF
      ⟨(n : Ordinal.{u}).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)⟩) fun m n hmn => by
        have := congrArg Subtype.val ((equivShrink omegaZF).injective hmn)
        exact_mod_cast Ordinal.toZFSet_injective this
  exact (Cardinal.aleph0_le_mk (Shrink.{u} omegaZF)).trans hle

theorem stageL_u_mono {o1 o2 : Ordinal.{u}} (h : o1 ≤ o2) : stageL_u o1 ⊆ stageL_u o2 := by
  rw [stageL_u_eq, stageL_u_eq, Ordinal.toZFSet_subset_toZFSet_iff]
  apply Cardinal.ord_le_ord.mpr
  apply Order.succ_le_succ
  refine Cardinal.mk_le_of_injective (f := fun x => equivShrink _ ⟨((equivShrink _).symm x).1, ?_⟩) ?_
  · have hx := ((equivShrink _).symm x).2
    simp only [ZFSet.mem_union] at hx ⊢
    rcases hx with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (stageE_u_mono h h2))
    · exact Or.inr (stageV_u_mono h h3)
  · intro a b hab
    have h1 : ((equivShrink ((omegaZF ∪ stageE_u o1 ∪ stageV_u o1 : ZFSet.{u}))).symm a).1 =
        ((equivShrink ((omegaZF ∪ stageE_u o1 ∪ stageV_u o1 : ZFSet.{u}))).symm b).1 :=
      congrArg (Subtype.val : ((omegaZF ∪ stageE_u o2 ∪ stageV_u o2 : ZFSet.{u})) → ZFSet.{u}) ((equivShrink _).injective hab)
    exact (equivShrink _).symm.injective (Subtype.ext h1)

theorem empty_mem_stageA_u (o : Ordinal.{u}) : (∅ : ZFSet.{u}) ∈ stageA_u o := by
  have h0 : (∅ : ZFSet.{u}) ∈ stageL_u o := by
    rw [stageL_u_eq, ← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]
    exact (stageL_u_card_regular o).ord_pos
  have ho : o.toZFSet.IsOrdinal := ZFSet.isOrdinal_toZFSet o
  have := (mem_stageA_u ho (f := ∅)).mpr ⟨∅, by rwa [Ordinal.rank_toZFSet],
    ⟨fun z hz => (ZFSet.notMem_empty z hz).elim, fun z hz => (ZFSet.notMem_empty z hz).elim⟩⟩
  rwa [Ordinal.rank_toZFSet] at this

/-! ### First-order formula `fmStageSeq` and uniqueness across transitive models -/

/-- `fmIsHartogs`: vars 0 = L, 1 = Y.
`L` is an ordinal and `∀ γ, γ ∈ L ↔ IsOrd γ ∧ ∃ f, IsInjFunc f γ Y`. -/
def fmIsHartogs : Fm :=
  .and (FmOps.inst1 0 FmOps.fmIsOrd)
    (.all (FmOps.iff (.mem 0 1)
      (.and (FmOps.inst1 0 FmOps.fmIsOrd)
        (FmOps.ex (FmOps.inst3 0 1 3 FmOps.fmIsInjFunc)))))

theorem sat_fmIsHartogs {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
    {L Y : ZFSet.{u}} (hLM : L ∈ M) (hYM : Y ∈ M) :
    Sat M fmIsHartogs (fun k => match k with | 0 => L | _ => Y) ↔
      L.IsOrdinal ∧ ∀ γ ∈ M, γ ∈ L ↔
        γ.IsOrdinal ∧ ∃ f ∈ M, ZFSet.IsFunc γ Y f ∧
          ∀ a1 ∈ γ, ∀ a2 ∈ γ, ∀ b ∈ Y, ZFSet.pair a1 b ∈ f → ZFSet.pair a2 b ∈ f → a1 = a2 := by
  dsimp only [fmIsHartogs]
  simp only [Sat, FmOps.inst1, FmOps.sat_rename]
  rw [FmOps.sat_fmIsOrd hT (by simpa [Function.comp] using hLM)]
  refine and_congr Iff.rfl (forall₂_congr fun γ hγM => ?_)
  rw [FmOps.sat_iff]
  refine iff_congr Iff.rfl ?_
  simp only [Sat, FmOps.inst1, FmOps.sat_rename]
  rw [FmOps.sat_fmIsOrd hT (by simpa [Function.comp, cons] using hγM)]
  refine and_congr Iff.rfl ?_
  rw [FmOps.sat_ex]
  refine exists_congr fun f => and_congr_right fun hfM => ?_
  rw [FmOps.inst3, FmOps.sat_rename,
    FmOps.sat_fmIsInjFunc hT (by simp [Function.comp, cons, hfM])
      (by simp [Function.comp, cons, hγM]) (by simp [Function.comp, cons, hYM])]
  rfl

/-- `fmStageSeq`: vars 0 = FV, 1 = FE, 2 = FL, 3 = FA, 4 = o, 5 = ω, 6 = two. -/
def fmStageSeq : Fm :=
  -- Inside `ball 4` (0 = ξ, 1 = FV, 2 = FE, 3 = FL, 4 = FA, 5 = o, 6 = ω, 7 = two):
  let fmVRule : Fm :=
    .all (FmOps.imp (FmOps.inst3 2 1 0 FmOps.fmApp)
      (.all (FmOps.iff (.mem 0 1)
        (FmOps.bex 2 (FmOps.ex (.and (FmOps.inst3 5 1 0 FmOps.fmApp) (FmOps.inst2 2 0 FmOps.fmSubset)))))))
  let fmERule : Fm :=
    .all (FmOps.imp (FmOps.inst3 3 1 0 FmOps.fmApp)
      (.all (FmOps.iff (.mem 0 1)
        (FmOps.ex (.and (FmOps.or (.mem 0 3) (.eq 0 3))
          (.and (FmOps.inst2 1 0 FmOps.fmIsFuncOn)
            (FmOps.ball 0 (.all (FmOps.imp (FmOps.inst3 3 1 0 FmOps.fmApp)
              (FmOps.ex (.and (FmOps.inst3 10 2 0 FmOps.fmApp) (.mem 1 0))))))))))))
  let fmLRule : Fm :=
    .all (.all (.all (FmOps.imp
      (.and (FmOps.inst3 5 3 2 FmOps.fmApp) (.and (FmOps.inst3 4 3 1 FmOps.fmApp) (FmOps.inst3 6 3 0 FmOps.fmApp)))
      (FmOps.ex (.and
        (.all (FmOps.iff (.mem 0 1) (FmOps.or (.mem 0 11) (FmOps.or (.mem 0 4) (.mem 0 3)))))
        (FmOps.inst2 1 0 fmIsHartogs))))))
  let fmARule : Fm :=
    .all (.all (FmOps.imp
      (.and (FmOps.inst3 5 2 1 FmOps.fmApp) (FmOps.inst3 6 2 0 FmOps.fmApp))
      (.all (FmOps.iff (.mem 0 1)
        (FmOps.bex 2 (FmOps.inst3 1 0 11 FmOps.fmIsFunc))))))
  .and (FmOps.inst1 4 FmOps.fmIsOrd)
    (.and (FmOps.inst2 0 4 FmOps.fmIsFuncOn)
      (.and (FmOps.inst2 1 4 FmOps.fmIsFuncOn)
        (.and (FmOps.inst2 2 4 FmOps.fmIsFuncOn)
          (.and (FmOps.inst2 3 4 FmOps.fmIsFuncOn)
            (FmOps.ball 4 (.and fmVRule (.and fmERule (.and fmLRule fmARule))))))))

/-- Semantic predicate corresponding to `fmStageSeq` in a transitive model `M`. -/
def IsStageSeq (M : Set ZFSet.{u}) (FV FE FL FA o : ZFSet.{u}) : Prop :=
  o.IsOrdinal ∧
  FmOps.IsFuncOn o FV ∧ FmOps.IsFuncOn o FE ∧ FmOps.IsFuncOn o FL ∧ FmOps.IsFuncOn o FA ∧
  ∀ ξ ∈ o,
    (∀ v ∈ M, ZFSet.pair ξ v ∈ FV →
      ∀ z ∈ M, z ∈ v ↔ ∃ η ∈ ξ, ∃ u ∈ M, ZFSet.pair η u ∈ FV ∧ z ⊆ u) ∧
    (∀ E ∈ M, ZFSet.pair ξ E ∈ FE →
      ∀ p ∈ M, p ∈ E ↔ ∃ δ ∈ M, (δ ∈ ξ ∨ δ = ξ) ∧ FmOps.IsFuncOn δ p ∧
        ∀ η ∈ δ, ∀ a ∈ M, ZFSet.pair η a ∈ p → ∃ A ∈ M, ZFSet.pair η A ∈ FA ∧ a ∈ A) ∧
    (∀ E ∈ M, ∀ V ∈ M, ∀ L ∈ M,
      ZFSet.pair ξ E ∈ FE → ZFSet.pair ξ V ∈ FV → ZFSet.pair ξ L ∈ FL →
      ∃ Y ∈ M, (∀ z ∈ M, z ∈ Y ↔ z ∈ omegaZF ∨ z ∈ E ∨ z ∈ V) ∧
        L.IsOrdinal ∧ ∀ γ ∈ M, γ ∈ L ↔
          γ.IsOrdinal ∧ ∃ f ∈ M, ZFSet.IsFunc γ Y f ∧
            ∀ a1 ∈ γ, ∀ a2 ∈ γ, ∀ b ∈ Y, ZFSet.pair a1 b ∈ f → ZFSet.pair a2 b ∈ f → a1 = a2) ∧
    (∀ L ∈ M, ∀ A ∈ M, ZFSet.pair ξ L ∈ FL → ZFSet.pair ξ A ∈ FA →
      ∀ f ∈ M, f ∈ A ↔ ∃ δ ∈ L, ZFSet.IsFunc δ twoZF f)

theorem sat_fmStageSeq {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
    {FV FE FL FA o : ZFSet.{u}}
    (hFV : FV ∈ M) (hFE : FE ∈ M) (hFL : FL ∈ M) (hFA : FA ∈ M) (ho : o ∈ M) (htwo : twoZF ∈ M) :
    Sat M fmStageSeq (fun k => match k with | 0 => FV | 1 => FE | 2 => FL | 3 => FA | 4 => o | 5 => omegaZF | _ => twoZF) ↔
      IsStageSeq M FV FE FL FA o := by
  dsimp only [fmStageSeq, IsStageSeq]
  simp only [Sat, FmOps.inst1, FmOps.inst2, FmOps.sat_rename]
  rw [FmOps.sat_fmIsOrd hT (by simpa [Function.comp] using ho),
    FmOps.sat_fmIsFuncOn hT (by simpa [Function.comp] using hFV) (by simpa [Function.comp] using ho),
    FmOps.sat_fmIsFuncOn hT (by simpa [Function.comp] using hFE) (by simpa [Function.comp] using ho),
    FmOps.sat_fmIsFuncOn hT (by simpa [Function.comp] using hFL) (by simpa [Function.comp] using ho),
    FmOps.sat_fmIsFuncOn hT (by simpa [Function.comp] using hFA) (by simpa [Function.comp] using ho)]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))))
  rw [FmOps.sat_ball hT ho]
  refine forall₂_congr fun ξ hξ => ?_
  have hξM := hT o ho ξ hξ
  simp only [Sat]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · -- VRule
    refine forall₂_congr fun v hvM => ?_
    rw [FmOps.sat_imp, FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFV])]
    refine imp_congr Iff.rfl (forall₂_congr fun z hzM => ?_)
    rw [FmOps.sat_iff]
    refine iff_congr Iff.rfl ?_
    rw [FmOps.sat_bex hT (by simpa [cons] using hξM)]
    refine exists_congr fun η => and_congr_right fun hη => ?_
    rw [FmOps.sat_ex]
    refine exists_congr fun u => and_congr_right fun huM => ?_
    simp only [Sat, FmOps.inst3, FmOps.inst2, FmOps.sat_rename]
    rw [FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFV]),
      FmOps.sat_fmSubset hT (by simp [Function.comp, cons, hzM])]
    rfl
  · -- ERule
    refine forall₂_congr fun E hEM => ?_
    rw [FmOps.sat_imp, FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFE])]
    refine imp_congr Iff.rfl (forall₂_congr fun p hpM => ?_)
    rw [FmOps.sat_iff]
    refine iff_congr Iff.rfl ?_
    rw [FmOps.sat_ex]
    refine exists_congr fun δ => and_congr_right fun hδM => ?_
    simp only [Sat, FmOps.sat_or, FmOps.inst2, FmOps.sat_rename]
    rw [FmOps.sat_fmIsFuncOn hT (by simp [Function.comp, cons, hpM]) (by simp [Function.comp, cons, hδM])]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [FmOps.sat_ball hT (by simpa [cons] using hδM)]
    refine forall₂_congr fun η hη => forall₂_congr fun a haM => ?_
    rw [FmOps.sat_imp, FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hpM])]
    refine imp_congr Iff.rfl ?_
    rw [FmOps.sat_ex]
    refine exists_congr fun A => and_congr_right fun hAM => ?_
    simp only [Sat, FmOps.inst3, FmOps.sat_rename]
    rw [FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFA])]
    rfl
  · -- LRule
    refine forall₂_congr fun E hEM => forall₂_congr fun V hVM => forall₂_congr fun L hLM => ?_
    rw [FmOps.sat_imp]
    have hpre : Sat M
        ((FmOps.inst3 5 3 2 FmOps.fmApp).and ((FmOps.inst3 4 3 1 FmOps.fmApp).and (FmOps.inst3 6 3 0 FmOps.fmApp)))
        (cons L (cons V (cons E (cons ξ fun k => match k with | 0 => FV | 1 => FE | 2 => FL | 3 => FA | 4 => o | 5 => omegaZF | _ => twoZF)))) ↔
        ZFSet.pair ξ E ∈ FE ∧ ZFSet.pair ξ V ∈ FV ∧ ZFSet.pair ξ L ∈ FL := by
      simp only [Sat, FmOps.inst3, FmOps.sat_rename]
      rw [FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFE]),
        FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFV]),
        FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFL])]
      rfl
    rw [hpre, and_imp, and_imp]
    refine imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr Iff.rfl ?_))
    rw [FmOps.sat_ex]
    refine exists_congr fun Y => and_congr_right fun hYM => ?_
    simp only [Sat]
    refine and_congr (forall₂_congr fun z hzM => by simp [FmOps.sat_iff, FmOps.sat_or, Sat, cons]) ?_
    rw [FmOps.sat_rename]
    have hc : (cons Y (cons L (cons V (cons E (cons ξ fun k => match k with | 0 => FV | 1 => FE | 2 => FL | 3 => FA | 4 => o | 5 => omegaZF | _ => twoZF)))) ∘
        fun k => match k with | 0 => 1 | _ => 0) = (fun k => match k with | 0 => L | _ => Y) := by
      funext k; cases k <;> rfl
    rw [hc, sat_fmIsHartogs hT hLM hYM]
  · -- ARule
    refine forall₂_congr fun L hLM => forall₂_congr fun A hAM => ?_
    rw [FmOps.sat_imp]
    have hpre : Sat M
        ((FmOps.inst3 5 2 1 FmOps.fmApp).and (FmOps.inst3 6 2 0 FmOps.fmApp))
        (cons A (cons L (cons ξ fun k => match k with | 0 => FV | 1 => FE | 2 => FL | 3 => FA | 4 => o | 5 => omegaZF | _ => twoZF))) ↔
        ZFSet.pair ξ L ∈ FL ∧ ZFSet.pair ξ A ∈ FA := by
      simp only [Sat, FmOps.inst3, FmOps.sat_rename]
      rw [FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFL]),
        FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFA])]
      rfl
    rw [hpre, and_imp]
    refine imp_congr Iff.rfl (imp_congr Iff.rfl (forall₂_congr fun f hfM => ?_))
    rw [FmOps.sat_iff]
    refine iff_congr Iff.rfl ?_
    rw [FmOps.sat_bex hT (by simpa [cons] using hLM)]
    refine exists_congr fun δ => and_congr_right fun hδ => ?_
    rw [FmOps.inst3, FmOps.sat_rename,
      FmOps.sat_fmIsFunc hT (by simp [Function.comp, cons, hfM])
        (by simp [Function.comp, cons, hT L hLM δ hδ]) (by simp [Function.comp, cons, htwo])]
    rfl

theorem isStageSeq_unique {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
    {FV1 FE1 FL1 FA1 o1 FV2 FE2 FL2 FA2 o2 : ZFSet.{u}}
    (hFV1 : FV1 ∈ M) (hFE1 : FE1 ∈ M) (hFL1 : FL1 ∈ M) (hFA1 : FA1 ∈ M)
    (hFV2 : FV2 ∈ M) (hFE2 : FE2 ∈ M) (hFL2 : FL2 ∈ M) (hFA2 : FA2 ∈ M)
    (h1 : IsStageSeq M FV1 FE1 FL1 FA1 o1) (h2 : IsStageSeq M FV2 FE2 FL2 FA2 o2) :
    ∀ ξ, ξ ∈ o1 → ξ ∈ o2 →
      (∀ v1 v2, ZFSet.pair ξ v1 ∈ FV1 → ZFSet.pair ξ v2 ∈ FV2 → v1 = v2) ∧
      (∀ e1 e2, ZFSet.pair ξ e1 ∈ FE1 → ZFSet.pair ξ e2 ∈ FE2 → e1 = e2) ∧
      (∀ l1 l2, ZFSet.pair ξ l1 ∈ FL1 → ZFSet.pair ξ l2 ∈ FL2 → l1 = l2) ∧
      (∀ a1 a2, ZFSet.pair ξ a1 ∈ FA1 → ZFSet.pair ξ a2 ∈ FA2 → a1 = a2) := by
  have hsnd_M : ∀ {F a b}, F ∈ M → ZFSet.pair a b ∈ F → b ∈ M := fun {F a b} hF hab =>
    hT _ (hT _ (hT F hF _ hab) ({a, b} : ZFSet.{u}) (by simp [ZFSet.pair])) b (by simp)
  intro ξ
  induction ξ using ZFSet.mem_wf.induction with
  | h ξ ih =>
    intro hξ1 hξ2
    have hVeq : ∀ v1 v2, ZFSet.pair ξ v1 ∈ FV1 → ZFSet.pair ξ v2 ∈ FV2 → v1 = v2 := by
      intro v1 v2 hv1 hv2
      have hv1M := hsnd_M hFV1 hv1; have hv2M := hsnd_M hFV2 hv2
      ext z
      constructor
      · intro hz
        have hzM := hT v1 hv1M z hz
        obtain ⟨η, hηξ, u1, _, hηu1, hzu1⟩ := (h1.2.2.2.2.2 ξ hξ1).1 v1 hv1M hv1 z hzM |>.mp hz
        have hη1 := h1.1.mem_trans hηξ hξ1; have hη2 := h2.1.mem_trans hηξ hξ2
        obtain ⟨u2, hηu2, _⟩ := h2.2.1.2 η hη2
        have hueq := (ih η hηξ hη1 hη2).1 u1 u2 hηu1 hηu2
        exact (h2.2.2.2.2.2 ξ hξ2).1 v2 hv2M hv2 z hzM |>.mpr ⟨η, hηξ, u2, hsnd_M hFV2 hηu2, hηu2, hueq ▸ hzu1⟩
      · intro hz
        have hzM := hT v2 hv2M z hz
        obtain ⟨η, hηξ, u2, _, hηu2, hzu2⟩ := (h2.2.2.2.2.2 ξ hξ2).1 v2 hv2M hv2 z hzM |>.mp hz
        have hη1 := h1.1.mem_trans hηξ hξ1; have hη2 := h2.1.mem_trans hηξ hξ2
        obtain ⟨u1, hηu1, _⟩ := h1.2.1.2 η hη1
        have hueq := (ih η hηξ hη1 hη2).1 u1 u2 hηu1 hηu2
        exact (h1.2.2.2.2.2 ξ hξ1).1 v1 hv1M hv1 z hzM |>.mpr ⟨η, hηξ, u1, hsnd_M hFV1 hηu1, hηu1, hueq.symm ▸ hzu2⟩
    have hEeq : ∀ e1 e2, ZFSet.pair ξ e1 ∈ FE1 → ZFSet.pair ξ e2 ∈ FE2 → e1 = e2 := by
      intro e1 e2 he1 he2
      have he1M := hsnd_M hFE1 he1; have he2M := hsnd_M hFE2 he2
      ext p
      constructor
      · intro hp
        have hpM := hT e1 he1M p hp
        obtain ⟨δ, hδM, hδ, hfunc, hval⟩ := (h1.2.2.2.2.2 ξ hξ1).2.1 e1 he1M he1 p hpM |>.mp hp
        refine (h2.2.2.2.2.2 ξ hξ2).2.1 e2 he2M he2 p hpM |>.mpr ⟨δ, hδM, hδ, hfunc, fun η hη a haM hηa => ?_⟩
        obtain ⟨A1, _, hηA1, haA1⟩ := hval η hη a haM hηa
        have hηξ : η ∈ ξ := by rcases hδ with h | rfl; exact (h1.1.mem hξ1).mem_trans hη h; exact hη
        have hη1 := h1.1.mem_trans hηξ hξ1; have hη2 := h2.1.mem_trans hηξ hξ2
        obtain ⟨A2, hηA2, _⟩ := h2.2.2.2.2.1.2 η hη2
        have hAeq := (ih η hηξ hη1 hη2).2.2.2 A1 A2 hηA1 hηA2
        exact ⟨A2, hsnd_M hFA2 hηA2, hηA2, hAeq ▸ haA1⟩
      · intro hp
        have hpM := hT e2 he2M p hp
        obtain ⟨δ, hδM, hδ, hfunc, hval⟩ := (h2.2.2.2.2.2 ξ hξ2).2.1 e2 he2M he2 p hpM |>.mp hp
        refine (h1.2.2.2.2.2 ξ hξ1).2.1 e1 he1M he1 p hpM |>.mpr ⟨δ, hδM, hδ, hfunc, fun η hη a haM hηa => ?_⟩
        obtain ⟨A2, _, hηA2, haA2⟩ := hval η hη a haM hηa
        have hηξ : η ∈ ξ := by rcases hδ with h | rfl; exact (h2.1.mem hξ2).mem_trans hη h; exact hη
        have hη1 := h1.1.mem_trans hηξ hξ1; have hη2 := h2.1.mem_trans hηξ hξ2
        obtain ⟨A1, hηA1, _⟩ := h1.2.2.2.2.1.2 η hη1
        have hAeq := (ih η hηξ hη1 hη2).2.2.2 A1 A2 hηA1 hηA2
        exact ⟨A1, hsnd_M hFA1 hηA1, hηA1, hAeq.symm ▸ haA2⟩
    have hLeq : ∀ l1 l2, ZFSet.pair ξ l1 ∈ FL1 → ZFSet.pair ξ l2 ∈ FL2 → l1 = l2 := by
      intro l1 l2 hl1 hl2
      have hl1M := hsnd_M hFL1 hl1; have hl2M := hsnd_M hFL2 hl2
      obtain ⟨e1, he1, _⟩ := h1.2.2.1.2 ξ hξ1
      obtain ⟨v1, hv1, _⟩ := h1.2.1.2 ξ hξ1
      obtain ⟨e2, he2, _⟩ := h2.2.2.1.2 ξ hξ2
      obtain ⟨v2, hv2, _⟩ := h2.2.1.2 ξ hξ2
      have heeq := hEeq e1 e2 he1 he2
      have hveq := hVeq v1 v2 hv1 hv2
      obtain ⟨Y1, hY1M, hY1, _, hL1⟩ := (h1.2.2.2.2.2 ξ hξ1).2.2.1 e1 (hsnd_M hFE1 he1) v1 (hsnd_M hFV1 hv1) l1 hl1M he1 hv1 hl1
      obtain ⟨Y2, hY2M, hY2, _, hL2⟩ := (h2.2.2.2.2.2 ξ hξ2).2.2.1 e2 (hsnd_M hFE2 he2) v2 (hsnd_M hFV2 hv2) l2 hl2M he2 hv2 hl2
      have hYeq : Y1 = Y2 := by
        ext z
        by_cases hzM : z ∈ M
        · rw [hY1 z hzM, hY2 z hzM, heeq, hveq]
        · exact iff_of_false (fun h => hzM (hT Y1 hY1M z h)) (fun h => hzM (hT Y2 hY2M z h))
      subst hYeq
      ext γ
      by_cases hγM : γ ∈ M
      · rw [hL1 γ hγM, hL2 γ hγM]
      · exact iff_of_false (fun h => hγM (hT l1 hl1M γ h)) (fun h => hγM (hT l2 hl2M γ h))
    have hAeq : ∀ a1 a2, ZFSet.pair ξ a1 ∈ FA1 → ZFSet.pair ξ a2 ∈ FA2 → a1 = a2 := by
      intro a1 a2 ha1 ha2
      have ha1M := hsnd_M hFA1 ha1; have ha2M := hsnd_M hFA2 ha2
      obtain ⟨l1, hl1, _⟩ := h1.2.2.2.1.2 ξ hξ1
      obtain ⟨l2, hl2, _⟩ := h2.2.2.2.1.2 ξ hξ2
      have hleq := hLeq l1 l2 hl1 hl2
      ext f
      by_cases hfM : f ∈ M
      · rw [(h1.2.2.2.2.2 ξ hξ1).2.2.2 l1 (hsnd_M hFL1 hl1) a1 ha1M hl1 ha1 f hfM,
          (h2.2.2.2.2.2 ξ hξ2).2.2.2 l2 (hsnd_M hFL2 hl2) a2 ha2M hl2 ha2 f hfM, hleq]
      · exact iff_of_false (fun h => hfM (hT a1 ha1M f h)) (fun h => hfM (hT a2 ha2M f h))
    exact ⟨hVeq, hEeq, hLeq, hAeq⟩

theorem ord_rank_lt_iff_mem {a b : ZFSet.{u}} (ha : a.IsOrdinal) (hb : b.IsOrdinal) :
    a.rank < b.rank ↔ a ∈ b := by
  rw [← Ordinal.toZFSet_mem_toZFSet_iff, ha.toZFSet_rank_eq, hb.toZFSet_rank_eq]

theorem ord_rank_le_iff_subset {a b : ZFSet.{u}} (ha : a.IsOrdinal) (hb : b.IsOrdinal) :
    a.rank ≤ b.rank ↔ a ⊆ b := by
  rw [← Ordinal.toZFSet_subset_toZFSet_iff, ha.toZFSet_rank_eq, hb.toZFSet_rank_eq]

def ordMax (a b : ZFSet.{u}) : ZFSet.{u} := a ∪ b

theorem ordMax_mem (em : ElemTransModel.{u}) {a b : ZFSet.{u}} (ha : a ∈ em.M) (hb : b ∈ em.M) :
    ordMax a b ∈ em.M := em.union2_mem ha hb

theorem ordMax_eq_left_or_right {a b : ZFSet.{u}} (ha : a.IsOrdinal) (hb : b.IsOrdinal) :
    ordMax a b = a ∨ ordMax a b = b := by
  rcases ha.subset_total hb with h | h
  · right; ext z; simp only [ordMax, ZFSet.mem_union]; exact ⟨fun h1 => h1.elim (fun hz => h hz) id, Or.inr⟩
  · left; ext z; simp only [ordMax, ZFSet.mem_union]; exact ⟨fun h1 => h1.elim id (fun hz => h hz), Or.inl⟩

theorem ordMax_isOrdinal {a b : ZFSet.{u}} (ha : a.IsOrdinal) (hb : b.IsOrdinal) :
    (ordMax a b).IsOrdinal := by
  rcases ordMax_eq_left_or_right ha hb with h | h <;> rw [h] <;> assumption

theorem subset_ordMax_left (a b : ZFSet.{u}) : a ⊆ ordMax a b :=
  fun _ h => ZFSet.mem_union.mpr (Or.inl h)

theorem subset_ordMax_right (a b : ZFSet.{u}) : b ⊆ ordMax a b :=
  fun _ h => ZFSet.mem_union.mpr (Or.inr h)

private theorem mem_succ_self (o : ZFSet.{u}) : o ∈ insert o o :=
  ZFSet.mem_insert_iff.mpr (Or.inl rfl)

theorem isStageSeq_univ (o : Ordinal.{u}) :
    let FV := ZFSet.range fun ξ : o.toZFSet => ZFSet.pair ξ.1 (stageV_u ξ.1.rank)
    let FE := ZFSet.range fun ξ : o.toZFSet => ZFSet.pair ξ.1 (stageE_u ξ.1.rank)
    let FL := ZFSet.range fun ξ : o.toZFSet => ZFSet.pair ξ.1 (stageL_u ξ.1.rank)
    let FA := ZFSet.range fun ξ : o.toZFSet => ZFSet.pair ξ.1 (stageA_u ξ.1.rank)
    IsStageSeq Set.univ FV FE FL FA o.toZFSet := by
  intro FV FE FL FA
  have hfunc : ∀ (g : Ordinal.{u} → ZFSet.{u}),
      FmOps.IsFuncOn o.toZFSet (ZFSet.range fun ξ : o.toZFSet => ZFSet.pair ξ.1 (g ξ.1.rank)) := fun g =>
    ⟨fun p hp => by obtain ⟨⟨ξ, hξ⟩, rfl⟩ := ZFSet.mem_range.mp hp; exact ⟨ξ, hξ, g ξ.rank, rfl⟩,
     fun ξ hξ => ⟨g ξ.rank, ZFSet.mem_range.mpr ⟨⟨ξ, hξ⟩, rfl⟩, fun b hb => by
       obtain ⟨⟨ξ', _⟩, he⟩ := ZFSet.mem_range.mp hb
       obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he; subst e1; exact e2.symm⟩⟩
  have hget : ∀ (g : Ordinal.{u} → ZFSet.{u}) (ξ v : ZFSet.{u}),
      ZFSet.pair ξ v ∈ (ZFSet.range fun x : o.toZFSet => ZFSet.pair x.1 (g x.1.rank)) →
      v = g ξ.rank := fun g ξ v h => by
    obtain ⟨⟨x, _⟩, he⟩ := ZFSet.mem_range.mp h
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he; subst e1; exact e2.symm
  refine ⟨ZFSet.isOrdinal_toZFSet o, hfunc stageV_u, hfunc stageE_u, hfunc stageL_u, hfunc stageA_u, fun ξ hξ => ?_⟩
  have hξord : ξ.IsOrdinal := (ZFSet.isOrdinal_toZFSet o).mem hξ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v _ hv z _
    rw [hget stageV_u ξ v hv, stageV_u_eq, ZFSet.mem_vonNeumann]
    constructor
    · intro hz
      refine ⟨z.rank.toZFSet, by rw [← hξord.toZFSet_rank_eq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hz,
        stageV_u z.rank, trivial, ?_, ?_⟩
      · have hz_o : z.rank.toZFSet ∈ o.toZFSet :=
          (ZFSet.isOrdinal_toZFSet o).mem_trans (by rw [← hξord.toZFSet_rank_eq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hz) hξ
        exact ZFSet.mem_range.mpr ⟨⟨z.rank.toZFSet, hz_o⟩, by rw [Ordinal.rank_toZFSet]⟩
      · rw [stageV_u_eq]; exact ZFSet.subset_vonNeumann_self z
    · rintro ⟨η, hηξ, u, _, hηu, hzu⟩
      rw [hget stageV_u η u hηu, stageV_u_eq] at hzu
      have hηlt : η.rank < ξ.rank := (ord_rank_lt_iff_mem (hξord.mem hηξ) hξord).mpr hηξ
      exact lt_of_le_of_lt (ZFSet.subset_vonNeumann.mp hzu) hηlt
  · intro E _ hE p _
    rw [hget stageE_u ξ E hE, mem_stageE_u, hξord.toZFSet_rank_eq]
    constructor
    · rintro ⟨δ, hδ, hf, hval⟩
      refine ⟨δ, trivial, hδ, hf, fun η hη a _ hηa => ?_⟩
      have hηξ : η ∈ ξ := by rcases hδ with h | rfl; exact hξord.mem_trans hη h; exact hη
      have hηo : η ∈ o.toZFSet := (ZFSet.isOrdinal_toZFSet o).mem_trans hηξ hξ
      exact ⟨stageA_u η.rank, trivial, ZFSet.mem_range.mpr ⟨⟨η, hηo⟩, rfl⟩, hval η hη a hηa⟩
    · rintro ⟨δ, _, hδ, hf, hval⟩
      refine ⟨δ, hδ, hf, fun η hη a hηa => ?_⟩
      obtain ⟨A, _, hηA, haA⟩ := hval η hη a trivial hηa
      exact (hget stageA_u η A hηA) ▸ haA
  · intro E _ V _ L _ hE hV hL
    rw [hget stageE_u ξ E hE, hget stageV_u ξ V hV, hget stageL_u ξ L hL]
    let Y := omegaZF ∪ stageE_u ξ.rank ∪ stageV_u ξ.rank
    refine ⟨Y, trivial, fun z _ => by simp [Y, or_assoc], ?_, fun γ _ => ?_⟩
    · rw [stageL_u_eq]; exact ZFSet.isOrdinal_toZFSet _
    · rw [stageL_u_eq]
      constructor
      · intro hγ
        obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hγ
        rw [Cardinal.lt_ord, Order.lt_succ_iff] at ha
        refine ⟨ZFSet.isOrdinal_toZFSet a, ?_⟩
        obtain ⟨f, h1, h2⟩ := (exists_injFunc_iff_card_le a Y).mpr ha
        exact ⟨f, trivial, h1, h2⟩
      · rintro ⟨hγord, f, _, h1, h2⟩
        rw [← hγord.toZFSet_rank_eq] at h1 h2 ⊢
        rw [Ordinal.toZFSet_mem_toZFSet_iff, Cardinal.lt_ord, Order.lt_succ_iff]
        exact (exists_injFunc_iff_card_le γ.rank Y).mp ⟨f, h1, h2⟩
  · intro L _ A _ hL hA f _
    rw [hget stageL_u ξ L hL, hget stageA_u ξ A hA, mem_stageA_u hξord]

/-! ### Clean parameter-free existence of `stageSeq` in `em : ElemTransModel` -/

def fmIsTwo : Fm :=
  FmOps.ex (FmOps.ex (.and (FmOps.inst1 1 FmOps.fmIsEmpty)
    (.and (FmOps.inst2 0 1 FmOps.fmIsSingleton) (FmOps.inst3 2 1 0 FmOps.fmIsPair))))

theorem sat_fmIsTwo {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
    (h0M : (∅ : ZFSet.{u}) ∈ M) (h1M : ({∅} : ZFSet.{u}) ∈ M)
    {v : ℕ → ZFSet.{u}} (hv0 : v 0 ∈ M) :
    Sat M fmIsTwo v ↔ v 0 = twoZF := by
  dsimp only [fmIsTwo]
  rw [FmOps.sat_ex]
  constructor
  · rintro ⟨e0, he0M, h⟩
    rw [FmOps.sat_ex] at h; rcases h with ⟨e1, he1M, h0, h1, h2⟩
    rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsEmpty hT (by simpa [Function.comp, cons] using he0M)] at h0
    rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsSingleton hT (by simpa [Function.comp, cons] using he1M)] at h1
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsPair hT (by simpa [Function.comp, cons] using hv0)] at h2
    simp only [Function.comp, cons] at h0 h1 h2
    rw [h2, h1, h0]
    ext w; simp [mem_twoZF]
  · intro hv0_eq
    refine ⟨∅, h0M, ?_⟩
    rw [FmOps.sat_ex]
    refine ⟨{∅}, h1M, ?_, ?_, ?_⟩
    · rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsEmpty hT (by simpa [Function.comp, cons] using h0M)]; rfl
    · rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsSingleton hT (by simpa [Function.comp, cons] using h1M)]; rfl
    · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsPair hT (by simpa [Function.comp, cons] using hv0)]
      simp only [Function.comp, cons, hv0_eq]
      ext w; simp [mem_twoZF]

theorem ElemTransModel.exists_stageSeq' (em : ElemTransModel.{u}) {o : ZFSet.{u}}
    (hoM : o ∈ em.M) (ho : o.IsOrdinal) :
    ∃ FV ∈ em.M, ∃ FE ∈ em.M, ∃ FL ∈ em.M, ∃ FA ∈ em.M,
      IsStageSeq em.M FV FE FL FA o := by
  let q : Fm := FmOps.imp
    (.and (FmOps.inst1 0 FmOps.fmIsOrd)
      (.and (FmOps.inst1 1 FmOps.fmIsOmega) (FmOps.inst1 2 fmIsTwo)))
    (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex
      (FmOps.rename (fun k => match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | 5 => 5 | _ => 6) fmStageSeq)))))
  have huniv : ∀ w : ℕ → ZFSet.{u}, Sat Set.univ q w := by
    intro w
    dsimp only [q]
    rw [FmOps.sat_imp]
    rintro ⟨hord, hω, htwo⟩
    rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOrd trans_univ trivial] at hord
    rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOmega trans_univ trivial] at hω
    rw [FmOps.inst1, FmOps.sat_rename, sat_fmIsTwo trans_univ trivial trivial trivial] at htwo
    simp only [Function.comp] at hord hω htwo
    rw [FmOps.sat_ex]; refine ⟨ZFSet.range fun ξ : (w 0).rank.toZFSet => ZFSet.pair ξ.1 (stageV_u ξ.1.rank), trivial, ?_⟩
    rw [FmOps.sat_ex]; refine ⟨ZFSet.range fun ξ : (w 0).rank.toZFSet => ZFSet.pair ξ.1 (stageE_u ξ.1.rank), trivial, ?_⟩
    rw [FmOps.sat_ex]; refine ⟨ZFSet.range fun ξ : (w 0).rank.toZFSet => ZFSet.pair ξ.1 (stageL_u ξ.1.rank), trivial, ?_⟩
    rw [FmOps.sat_ex]; refine ⟨ZFSet.range fun ξ : (w 0).rank.toZFSet => ZFSet.pair ξ.1 (stageA_u ξ.1.rank), trivial, ?_⟩
    rw [FmOps.sat_rename]
    have hc : (cons (ZFSet.range fun ξ : (w 0).rank.toZFSet => ZFSet.pair ξ.1 (stageA_u ξ.1.rank))
        (cons (ZFSet.range fun ξ : (w 0).rank.toZFSet => ZFSet.pair ξ.1 (stageL_u ξ.1.rank))
          (cons (ZFSet.range fun ξ : (w 0).rank.toZFSet => ZFSet.pair ξ.1 (stageE_u ξ.1.rank))
            (cons (ZFSet.range fun ξ : (w 0).rank.toZFSet => ZFSet.pair ξ.1 (stageV_u ξ.1.rank)) w))) ∘
        fun k => match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | 5 => 5 | _ => 6) =
        (fun k => match k with
          | 0 => ZFSet.range fun ξ : (w 0).rank.toZFSet => ZFSet.pair ξ.1 (stageV_u ξ.1.rank)
          | 1 => ZFSet.range fun ξ : (w 0).rank.toZFSet => ZFSet.pair ξ.1 (stageE_u ξ.1.rank)
          | 2 => ZFSet.range fun ξ : (w 0).rank.toZFSet => ZFSet.pair ξ.1 (stageL_u ξ.1.rank)
          | 3 => ZFSet.range fun ξ : (w 0).rank.toZFSet => ZFSet.pair ξ.1 (stageA_u ξ.1.rank)
          | 4 => (w 0).rank.toZFSet
          | 5 => omegaZF
          | _ => twoZF) := by
      funext k
      cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => exact hord.toZFSet_rank_eq.symm | succ k => cases k with | zero => exact hω | succ _ => exact htwo
    rw [hc, sat_fmStageSeq trans_univ trivial trivial trivial trivial trivial trivial]
    exact isStageSeq_univ (w 0).rank
  have h1M : ({∅} : ZFSet.{u}) ∈ em.M := by rw [← ZFSet.pair_eq_singleton]; exact em.zfc.pairing _ em.empty_mem _ em.empty_mem
  have hm := em.sat_of_univ (v := fun k => match k with | 0 => o | 1 => omegaZF | _ => twoZF)
    (fun k => by cases k with | zero => exact hoM | succ k => cases k with | zero => exact em.zfc.infinity | succ _ => exact twoZF_mem em) huniv
  dsimp only [q] at hm
  rw [FmOps.sat_imp] at hm
  have hpre : Sat em.M ((FmOps.inst1 0 FmOps.fmIsOrd).and ((FmOps.inst1 1 FmOps.fmIsOmega).and (FmOps.inst1 2 fmIsTwo)))
      (fun k => match k with | 0 => o | 1 => omegaZF | _ => twoZF) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOrd em.zfc.trans (by simp [Function.comp, hoM])]; exact ho
    · rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOmega em.zfc.trans (by dsimp only [Function.comp]; exact em.zfc.infinity)]; rfl
    · rw [FmOps.inst1, FmOps.sat_rename, sat_fmIsTwo em.zfc.trans em.empty_mem h1M (by simp [Function.comp, twoZF_mem em])]; rfl
  have hex := hm hpre
  rw [FmOps.sat_ex] at hex; rcases hex with ⟨FV, hFV, hex⟩
  rw [FmOps.sat_ex] at hex; rcases hex with ⟨FE, hFE, hex⟩
  rw [FmOps.sat_ex] at hex; rcases hex with ⟨FL, hFL, hex⟩
  rw [FmOps.sat_ex] at hex; rcases hex with ⟨FA, hFA, hsat⟩
  rw [FmOps.sat_rename] at hsat
  have hc : (cons FA (cons FL (cons FE (cons FV fun k => match k with | 0 => o | 1 => omegaZF | _ => twoZF))) ∘
      fun k => match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | 5 => 5 | _ => 6) =
      (fun k => match k with | 0 => FV | 1 => FE | 2 => FL | 3 => FA | 4 => o | 5 => omegaZF | _ => twoZF) := by
    funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
  rw [hc, sat_fmStageSeq em.zfc.trans hFV hFE hFL hFA hoM (twoZF_mem em)] at hsat
  exact ⟨FV, hFV, FE, hFE, FL, hFL, FA, hFA, hsat⟩

/-! ### Semantic stage getters on `em : ElemTransModel` and the class poset `classE em` -/

theorem ElemTransModel.succ_mem (em : ElemTransModel.{u}) {a : ZFSet.{u}} (ha : a ∈ em.M) :
    insert a a ∈ em.M := by
  have h1 : ({a} : ZFSet.{u}) ∈ em.M := by rw [← ZFSet.pair_eq_singleton]; exact em.zfc.pairing a ha a ha
  have hu := em.zfc.union _ (em.zfc.pairing a ha {a} h1)
  have heq : ⋃₀ ({a, {a}} : ZFSet.{u}) = insert a a := by ext z; simp [ZFSet.mem_insert_iff, or_comm]
  exact heq ▸ hu

open Classical in
noncomputable def stageData (em : ElemTransModel.{u}) (o : ZFSet.{u}) :
    ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} :=
  if h : o ∈ em.M ∧ o.IsOrdinal then
    let hs := em.exists_stageSeq' (em.succ_mem h.1) (ZFSet.isOrdinal_succ h.2)
    let FV := Classical.choose hs
    let h1 := Classical.choose_spec hs
    let FE := Classical.choose h1.2
    let h2 := Classical.choose_spec h1.2
    let FL := Classical.choose h2.2
    let h3 := Classical.choose_spec h2.2
    let FA := Classical.choose h3.2
    let h4 := Classical.choose_spec h3.2
    have ho : o ∈ insert o o := mem_succ_self o
    (Classical.choose (h4.2.2.1.2 o ho),
     Classical.choose (h4.2.2.2.1.2 o ho),
     Classical.choose (h4.2.2.2.2.1.2 o ho),
     Classical.choose (h4.2.2.2.2.2.1.2 o ho))
  else (∅, ∅, ∅, ∅)

noncomputable def stageV (em : ElemTransModel.{u}) (o : ZFSet.{u}) : ZFSet.{u} := (stageData em o).1
noncomputable def stageE (em : ElemTransModel.{u}) (o : ZFSet.{u}) : ZFSet.{u} := (stageData em o).2.1
noncomputable def stageL (em : ElemTransModel.{u}) (o : ZFSet.{u}) : ZFSet.{u} := (stageData em o).2.2.1
noncomputable def stageA (em : ElemTransModel.{u}) (o : ZFSet.{u}) : ZFSet.{u} := (stageData em o).2.2.2

theorem stageData_spec (em : ElemTransModel.{u}) {o : ZFSet.{u}} (hoM : o ∈ em.M) (ho : o.IsOrdinal) :
    ∀ {FV FE FL FA o' : ZFSet.{u}},
      FV ∈ em.M → FE ∈ em.M → FL ∈ em.M → FA ∈ em.M →
      IsStageSeq em.M FV FE FL FA o' → o ∈ o' →
      ZFSet.pair o (stageV em o) ∈ FV ∧
      ZFSet.pair o (stageE em o) ∈ FE ∧
      ZFSet.pair o (stageL em o) ∈ FL ∧
      ZFSet.pair o (stageA em o) ∈ FA := by
  intro FV FE FL FA o' hFV hFE hFL hFA hseq hoo'
  have hcond : o ∈ em.M ∧ o.IsOrdinal := ⟨hoM, ho⟩
  let hs := em.exists_stageSeq' (em.succ_mem hoM) (ZFSet.isOrdinal_succ ho)
  let FV0 := Classical.choose hs
  let h1 := Classical.choose_spec hs
  let FE0 := Classical.choose h1.2
  let h2 := Classical.choose_spec h1.2
  let FL0 := Classical.choose h2.2
  let h3 := Classical.choose_spec h2.2
  let FA0 := Classical.choose h3.2
  let h4 := Classical.choose_spec h3.2
  have ho_in : o ∈ insert o o := mem_succ_self o
  have hV0 : ZFSet.pair o (stageV em o) ∈ FV0 := by
    dsimp only [stageV, stageData]; rw [dif_pos hcond]; exact (Classical.choose_spec (h4.2.2.1.2 o ho_in)).1
  have hE0 : ZFSet.pair o (stageE em o) ∈ FE0 := by
    dsimp only [stageE, stageData]; rw [dif_pos hcond]; exact (Classical.choose_spec (h4.2.2.2.1.2 o ho_in)).1
  have hL0 : ZFSet.pair o (stageL em o) ∈ FL0 := by
    dsimp only [stageL, stageData]; rw [dif_pos hcond]; exact (Classical.choose_spec (h4.2.2.2.2.1.2 o ho_in)).1
  have hA0 : ZFSet.pair o (stageA em o) ∈ FA0 := by
    dsimp only [stageA, stageData]; rw [dif_pos hcond]; exact (Classical.choose_spec (h4.2.2.2.2.2.1.2 o ho_in)).1
  obtain ⟨uV, huV, _⟩ := hseq.2.1.2 o hoo'
  obtain ⟨uE, huE, _⟩ := hseq.2.2.1.2 o hoo'
  obtain ⟨uL, huL, _⟩ := hseq.2.2.2.1.2 o hoo'
  obtain ⟨uA, huA, _⟩ := hseq.2.2.2.2.1.2 o hoo'
  obtain ⟨eV, eE, eL, eA⟩ := isStageSeq_unique em.zfc.trans h1.1 h2.1 h3.1 h4.1 hFV hFE hFL hFA h4.2 hseq o ho_in hoo'
  exact ⟨(eV _ _ hV0 huV).symm ▸ huV, (eE _ _ hE0 huE).symm ▸ huE,
    (eL _ _ hL0 huL).symm ▸ huL, (eA _ _ hA0 huA).symm ▸ huA⟩

theorem stage_mem (em : ElemTransModel.{u}) {o : ZFSet.{u}} (hoM : o ∈ em.M) (ho : o.IsOrdinal) :
    stageV em o ∈ em.M ∧ stageE em o ∈ em.M ∧ stageL em o ∈ em.M ∧ stageA em o ∈ em.M := by
  obtain ⟨FV, hFV, FE, hFE, FL, hFL, FA, hFA, hseq⟩ := em.exists_stageSeq' (em.succ_mem hoM) (ZFSet.isOrdinal_succ ho)
  obtain ⟨hV, hE, hL, hA⟩ := stageData_spec em hoM ho hFV hFE hFL hFA hseq (mem_succ_self o)
  have hsnd : ∀ {F a b}, F ∈ em.M → ZFSet.pair a b ∈ F → b ∈ em.M := fun {F a b} hF hab =>
    em.zfc.trans _ (em.zfc.trans _ (em.zfc.trans F hF _ hab) ({a, b} : ZFSet.{u}) (by simp [ZFSet.pair])) b (by simp)
  exact ⟨hsnd hFV hV, hsnd hFE hE, hsnd hFL hL, hsnd hFA hA⟩

theorem mem_stageV_iff (em : ElemTransModel.{u}) {o : ZFSet.{u}} (hoM : o ∈ em.M) (ho : o.IsOrdinal) (z : ZFSet.{u}) :
    z ∈ stageV em o ↔ z ∈ em.M ∧ z.rank < o.rank := by
  induction o using ZFSet.mem_wf.induction generalizing z with
  | h o ih =>
    obtain ⟨FV, hFV, FE, hFE, FL, hFL, FA, hFA, hseq⟩ := em.exists_stageSeq' (em.succ_mem hoM) (ZFSet.isOrdinal_succ ho)
    obtain ⟨hV, _, _, _⟩ := stageData_spec em hoM ho hFV hFE hFL hFA hseq (mem_succ_self o)
    have hVM := (stage_mem em hoM ho).1
    constructor
    · intro hz
      have hzM := em.zfc.trans _ hVM z hz
      obtain ⟨η, hηo, u, _, hηu, hzu⟩ := (hseq.2.2.2.2.2 o (mem_succ_self o)).1 _ hVM hV z hzM |>.mp hz
      have hηM := em.zfc.trans o hoM η hηo
      have hηord := ho.mem hηo
      have hη_in : η ∈ insert o o := ZFSet.mem_insert_iff.mpr (Or.inr hηo)
      have huV := (stageData_spec em hηM hηord hFV hFE hFL hFA hseq hη_in).1
      obtain ⟨u0, _, hu0⟩ := hseq.2.1.2 η hη_in
      have hueq : u = stageV em η := (hu0 u hηu).trans (hu0 _ huV).symm
      rw [hueq] at hzu
      refine ⟨hzM, lt_of_le_of_lt (ZFSet.rank_le_iff.mpr fun w hw => ((ih η hηo hηM hηord w).mp (hzu hw)).2)
        ((ord_rank_lt_iff_mem hηord ho).mpr hηo)⟩
    · rintro ⟨hzM, hzlt⟩
      let η : ZFSet.{u} := z.rank.toZFSet
      have hηo : η ∈ o := by rw [← ho.toZFSet_rank_eq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hzlt
      have hηM := em.zfc.trans o hoM η hηo
      have hηord := ho.mem hηo
      have hη_in : η ∈ insert o o := ZFSet.mem_insert_iff.mpr (Or.inr hηo)
      have hVη := (stageData_spec em hηM hηord hFV hFE hFL hFA hseq hη_in).1
      refine (hseq.2.2.2.2.2 o (mem_succ_self o)).1 _ hVM hV z hzM |>.mpr
        ⟨η, hηo, stageV em η, (stage_mem em hηM hηord).1, hVη, fun w hw => ?_⟩
      exact (ih η hηo hηM hηord w).mpr ⟨em.zfc.trans z hzM w hw, by rw [Ordinal.rank_toZFSet]; exact ZFSet.rank_lt_of_mem hw⟩

theorem mem_stageE_iff (em : ElemTransModel.{u}) {o : ZFSet.{u}} (hoM : o ∈ em.M) (ho : o.IsOrdinal) (p : ZFSet.{u}) :
    p ∈ stageE em o ↔ p ∈ em.M ∧ ∃ δ : ZFSet.{u}, (δ ∈ o ∨ δ = o) ∧ FmOps.IsFuncOn δ p ∧
      ∀ ξ ∈ δ, ∀ a, ZFSet.pair ξ a ∈ p → a ∈ stageA em ξ := by
  obtain ⟨FV, hFV, FE, hFE, FL, hFL, FA, hFA, hseq⟩ := em.exists_stageSeq' (em.succ_mem hoM) (ZFSet.isOrdinal_succ ho)
  obtain ⟨_, hE, _, _⟩ := stageData_spec em hoM ho hFV hFE hFL hFA hseq (mem_succ_self o)
  have hEM := (stage_mem em hoM ho).2.1
  constructor
  · intro hp
    have hpM := em.zfc.trans _ hEM p hp
    obtain ⟨δ, _, hδ, hfunc, hval⟩ := (hseq.2.2.2.2.2 o (mem_succ_self o)).2.1 _ hEM hE p hpM |>.mp hp
    refine ⟨hpM, δ, hδ, hfunc, fun ξ hξ a hξa => ?_⟩
    have haM : a ∈ em.M := em.zfc.trans _ (em.zfc.trans _ (em.zfc.trans p hpM _ hξa) ({ξ, a} : ZFSet.{u}) (by simp [ZFSet.pair])) a (by simp)
    obtain ⟨A, _, hξA, haA⟩ := hval ξ hξ a haM hξa
    have hξo : ξ ∈ o := by rcases hδ with h | rfl; exact ho.mem_trans hξ h; exact hξ
    have hξM := em.zfc.trans o hoM ξ hξo
    have hξord := ho.mem hξo
    have hξ_in : ξ ∈ insert o o := ZFSet.mem_insert_iff.mpr (Or.inr hξo)
    have hAξ := (stageData_spec em hξM hξord hFV hFE hFL hFA hseq hξ_in).2.2.2
    obtain ⟨A0, _, hA0⟩ := hseq.2.2.2.2.1.2 ξ hξ_in
    have hAeq : A = stageA em ξ := (hA0 A hξA).trans (hA0 _ hAξ).symm
    exact hAeq ▸ haA
  · rintro ⟨hpM, δ, hδ, hfunc, hval⟩
    have hδM : δ ∈ em.M := by rcases hδ with h | rfl; exact em.zfc.trans o hoM δ h; exact hoM
    refine (hseq.2.2.2.2.2 o (mem_succ_self o)).2.1 _ hEM hE p hpM |>.mpr
      ⟨δ, hδM, hδ, hfunc, fun ξ hξ a _ hξa => ?_⟩
    have hξo : ξ ∈ o := by rcases hδ with h | rfl; exact ho.mem_trans hξ h; exact hξ
    have hξM := em.zfc.trans o hoM ξ hξo
    have hξord := ho.mem hξo
    have hξ_in : ξ ∈ insert o o := ZFSet.mem_insert_iff.mpr (Or.inr hξo)
    have hAξ := (stageData_spec em hξM hξord hFV hFE hFL hFA hseq hξ_in).2.2.2
    exact ⟨stageA em ξ, (stage_mem em hξM hξord).2.2.2, hAξ, hval ξ hξ a hξa⟩

theorem mem_stageA_iff (em : ElemTransModel.{u}) {o : ZFSet.{u}} (hoM : o ∈ em.M) (ho : o.IsOrdinal) (f : ZFSet.{u}) :
    f ∈ stageA em o ↔ f ∈ em.M ∧ ∃ δ ∈ stageL em o, ZFSet.IsFunc δ twoZF f := by
  obtain ⟨FV, hFV, FE, hFE, FL, hFL, FA, hFA, hseq⟩ := em.exists_stageSeq' (em.succ_mem hoM) (ZFSet.isOrdinal_succ ho)
  obtain ⟨_, _, hL, hA⟩ := stageData_spec em hoM ho hFV hFE hFL hFA hseq (mem_succ_self o)
  have hLM := (stage_mem em hoM ho).2.2.1
  have hAM := (stage_mem em hoM ho).2.2.2
  constructor
  · intro hf
    have hfM := em.zfc.trans _ hAM f hf
    exact ⟨hfM, (hseq.2.2.2.2.2 o (mem_succ_self o)).2.2.2 _ hLM _ hAM hL hA f hfM |>.mp hf⟩
  · rintro ⟨hfM, h⟩
    exact (hseq.2.2.2.2.2 o (mem_succ_self o)).2.2.2 _ hLM _ hAM hL hA f hfM |>.mpr h

theorem stageE_mono (em : ElemTransModel.{u}) {o1 o2 : ZFSet.{u}}
    (h1M : o1 ∈ em.M) (h1 : o1.IsOrdinal) (h2M : o2 ∈ em.M) (h2 : o2.IsOrdinal) (hle : o1 ⊆ o2) :
    stageE em o1 ⊆ stageE em o2 := by
  intro p hp
  obtain ⟨hpM, δ, hδ, hfunc, hval⟩ := (mem_stageE_iff em h1M h1 p).mp hp
  refine (mem_stageE_iff em h2M h2 p).mpr ⟨hpM, δ, ?_, hfunc, hval⟩
  rcases hδ with h | rfl
  · exact Or.inl (hle h)
  · exact (h1.subset_iff_eq_or_mem h2).mp hle |>.symm

theorem empty_mem_stageA (em : ElemTransModel.{u}) {o : ZFSet.{u}} (hoM : o ∈ em.M) (ho : o.IsOrdinal) :
    (∅ : ZFSet.{u}) ∈ stageA em o := by
  obtain ⟨FV, hFV, FE, hFE, FL, hFL, FA, hFA, hseq⟩ := em.exists_stageSeq' (em.succ_mem hoM) (ZFSet.isOrdinal_succ ho)
  obtain ⟨hV, hE, hL, hA⟩ := stageData_spec em hoM ho hFV hFE hFL hFA hseq (mem_succ_self o)
  obtain ⟨Y, _, _, _, hLspec⟩ := (hseq.2.2.2.2.2 o (mem_succ_self o)).2.2.1 _ (stage_mem em hoM ho).2.1 _ (stage_mem em hoM ho).1 _ (stage_mem em hoM ho).2.2.1 hE hV hL
  have h0L : (∅ : ZFSet.{u}) ∈ stageL em o := (hLspec ∅ em.empty_mem).mpr
    ⟨ZFSet.isOrdinal_empty, ∅, em.empty_mem, ⟨fun z hz => (ZFSet.notMem_empty z hz).elim, fun z hz => (ZFSet.notMem_empty z hz).elim⟩,
      fun a ha => (ZFSet.notMem_empty a ha).elim⟩
  exact (mem_stageA_iff em hoM ho ∅).mpr ⟨em.empty_mem, ∅, h0L,
    fun z hz => (ZFSet.notMem_empty z hz).elim, fun z hz => (ZFSet.notMem_empty z hz).elim⟩

theorem empty_mem_stageE (em : ElemTransModel.{u}) {o : ZFSet.{u}} (hoM : o ∈ em.M) (ho : o.IsOrdinal) :
    (∅ : ZFSet.{u}) ∈ stageE em o := by
  refine (mem_stageE_iff em hoM ho ∅).mpr ⟨em.empty_mem, ∅, ?_,
    ⟨fun z hz => (ZFSet.notMem_empty z hz).elim, fun z hz => (ZFSet.notMem_empty z hz).elim⟩,
    fun ξ hξ => (ZFSet.notMem_empty ξ hξ).elim⟩
  rcases (ZFSet.isOrdinal_empty.subset_iff_eq_or_mem ho).mp (fun z hz => (ZFSet.notMem_empty z hz).elim) with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- The class forcing poset `classE em` and its ordering `leE`. -/
def classE (em : ElemTransModel.{u}) : Set ZFSet.{u} :=
  { p | ∃ o ∈ em.M, o.IsOrdinal ∧ p ∈ stageE em o }

def leE (q p : ZFSet.{u}) : Prop :=
  ∀ ξ a, ZFSet.pair ξ a ∈ p → a ≠ ∅ → ∃ b, ZFSet.pair ξ b ∈ q ∧ a ⊆ b

theorem leE_refl (p : ZFSet.{u}) : leE p p :=
  fun _ a h _ => ⟨a, h, subset_rfl⟩

theorem leE_trans {r q p : ZFSet.{u}} (hrq : leE r q) (hqp : leE q p) : leE r p := by
  intro ξ a hpa ha
  obtain ⟨b, hqb, hab⟩ := hqp ξ a hpa ha
  have hb : b ≠ ∅ := by
    intro h0; subst h0
    apply ha; ext z; exact ⟨fun hz => (ZFSet.notMem_empty z (hab hz)).elim, fun hz => (ZFSet.notMem_empty z hz).elim⟩
  obtain ⟨c, hrc, hbc⟩ := hrq ξ b hqb hb
  exact ⟨c, hrc, hab.trans hbc⟩

theorem leE_empty (p : ZFSet.{u}) : leE p ∅ :=
  fun _ _ h => (ZFSet.notMem_empty _ h).elim

def fmLeERaw : Fm :=
  -- vars 0 = q, 1 = p
  .all (.all (FmOps.imp (.and (FmOps.inst3 3 1 0 FmOps.fmApp) (.neg (FmOps.inst1 0 FmOps.fmIsEmpty)))
    (FmOps.ex (.and (FmOps.inst3 3 2 0 FmOps.fmApp) (FmOps.inst2 1 0 FmOps.fmSubset)))))

theorem sat_fmLeERaw {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
    {q p : ZFSet.{u}} (hqM : q ∈ M) (hpM : p ∈ M) :
    Sat M fmLeERaw (fun k => match k with | 0 => q | _ => p) ↔ leE q p := by
  dsimp only [fmLeERaw, leE]
  have hf : ∀ {S x y}, S ∈ M → ZFSet.pair x y ∈ S → x ∈ M ∧ y ∈ M := fun {S x y} hS hxy =>
    ⟨hT _ (hT _ (hT S hS _ hxy) ({x} : ZFSet.{u}) (by simp [ZFSet.pair])) x (by simp),
     hT _ (hT _ (hT S hS _ hxy) ({x, y} : ZFSet.{u}) (by simp [ZFSet.pair])) y (by simp)⟩
  constructor
  · intro h ξ a hpa ha
    obtain ⟨hξM, haM⟩ := hf hpM hpa
    have h1 := h ξ hξM a haM
    rw [FmOps.sat_imp] at h1
    have hpre : Sat M ((FmOps.inst3 3 1 0 FmOps.fmApp).and (FmOps.inst1 0 FmOps.fmIsEmpty).neg)
        (cons a (cons ξ fun k => match k with | 0 => q | _ => p)) := by
      refine ⟨?_, ?_⟩
      · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hpM])]; exact hpa
      · change ¬ Sat M (FmOps.inst1 0 FmOps.fmIsEmpty) _
        rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsEmpty hT (by simp [Function.comp, cons, haM])]; exact ha
    have h2 := h1 hpre
    rw [FmOps.sat_ex] at h2
    rcases h2 with ⟨b, _, hqb, hab⟩
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hqM])] at hqb
    rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmSubset hT (by simp [Function.comp, cons, haM])] at hab
    exact ⟨b, hqb, hab⟩
  · intro h ξ hξM a haM
    rw [FmOps.sat_imp]
    rintro ⟨hpa, ha⟩
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hpM])] at hpa
    change ¬ Sat M (FmOps.inst1 0 FmOps.fmIsEmpty) _ at ha
    rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsEmpty hT (by simp [Function.comp, cons, haM])] at ha
    obtain ⟨b, hqb, hab⟩ := h ξ a hpa ha
    rw [FmOps.sat_ex]
    refine ⟨b, (hf hqM hqb).2, ?_, ?_⟩
    · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hqM])]; exact hqb
    · rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmSubset hT (by simp [Function.comp, cons, haM])]; exact hab

/-- Ordering set `leE_set E` on a stage `E ∈ em.M`. -/
noncomputable def leE_set (E : ZFSet.{u}) : ZFSet.{u} :=
  (ZFSet.prod E E).sep fun z => ∃ q ∈ E, ∃ p ∈ E, z = ZFSet.pair q p ∧ leE q p

theorem pair_mem_leE_set {E q p : ZFSet.{u}} :
    ZFSet.pair q p ∈ leE_set E ↔ q ∈ E ∧ p ∈ E ∧ leE q p := by
  dsimp only [leE_set]; rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, q', hq', p', hp', heq, hle⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨hq', hp', hle⟩
  · rintro ⟨hq, hp, hle⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hq, hp⟩, q, hq, p, hp, rfl, hle⟩

theorem leE_set_mem (em : ElemTransModel.{u}) {E : ZFSet.{u}} (hEM : E ∈ em.M) :
    leE_set E ∈ em.M := by
  have hprodM := em.prod_mem hEM hEM
  let fm : Fm := FmOps.bex 1 (FmOps.bex 2 (.and (FmOps.inst3 2 1 0 FmOps.fmIsOPair) (FmOps.inst2 1 0 fmLeERaw)))
  obtain ⟨L, hLM, hLspec⟩ := em.zfc.separation fm (fun _ => E) (fun _ => hEM) (ZFSet.prod E E) hprodM
  have heq : L = leE_set E := by
    ext z
    rw [hLspec z, leE_set, ZFSet.mem_sep]
    refine and_congr_right fun hzprod => ?_
    have hzM := em.zfc.trans _ hprodM z hzprod
    dsimp only [fm]
    rw [FmOps.sat_bex em.zfc.trans (by simp [cons, hEM])]
    refine exists_congr fun q => and_congr_right fun hq => ?_
    have hqM := em.zfc.trans E hEM q hq
    rw [FmOps.sat_bex em.zfc.trans (by simp [cons, hEM])]
    refine exists_congr fun p => and_congr_right fun hp => ?_
    have hpM := em.zfc.trans E hEM p hp
    simp only [Sat]
    refine and_congr ?_ ?_
    · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])]; rfl
    · rw [FmOps.inst2, FmOps.sat_rename]
      have hc : (cons p (cons q (cons z fun _ => E)) ∘ fun k => match k with | 0 => 1 | _ => 0) =
          (fun k => match k with | 0 => q | _ => p) := by funext k; cases k <;> rfl
      rw [hc, sat_fmLeERaw em.zfc.trans hqM hpM]
  exact heq ▸ hLM

theorem isPreorder_stageE (em : ElemTransModel.{u}) {o : ZFSet.{u}} (hoM : o ∈ em.M) (ho : o.IsOrdinal) :
    IsPreorder (stageE em o) (leE_set (stageE em o)) ∅ where
  le_sub := ZFSet.sep_subset
  one_mem := empty_mem_stageE em hoM ho
  refl := fun p hp => pair_mem_leE_set.mpr ⟨hp, hp, leE_refl p⟩
  trans := fun p hp q hq r hr hpq hqr =>
    pair_mem_leE_set.mpr ⟨hp, hr, leE_trans (pair_mem_leE_set.mp hpq).2.2 (pair_mem_leE_set.mp hqr).2.2⟩
  le_one := fun p hp => pair_mem_leE_set.mpr ⟨hp, empty_mem_stageE em hoM ho, leE_empty p⟩

/-! ### Truncation, combination, and stage invariance of `forcesAtom` -/

noncomputable def truncE (o q : ZFSet.{u}) : ZFSet.{u} :=
  q.sep fun z => ∃ ξ ∈ o, ∃ a, z = ZFSet.pair ξ a

theorem mem_truncE {o q z : ZFSet.{u}} :
    z ∈ truncE o q ↔ z ∈ q ∧ ∃ ξ ∈ o, ∃ a, z = ZFSet.pair ξ a :=
  ZFSet.mem_sep

theorem pair_mem_truncE {o q ξ a : ZFSet.{u}} :
    ZFSet.pair ξ a ∈ truncE o q ↔ ZFSet.pair ξ a ∈ q ∧ ξ ∈ o := by
  rw [mem_truncE]
  constructor
  · rintro ⟨hq, ξ', hξ', a', heq⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨hq, hξ'⟩
  · rintro ⟨hq, hξ⟩
    exact ⟨hq, ξ, hξ, a, rfl⟩

theorem truncE_mem_stageE (em : ElemTransModel.{u}) {o1 o2 q : ZFSet.{u}}
    (h1M : o1 ∈ em.M) (h1 : o1.IsOrdinal) (h2M : o2 ∈ em.M) (h2 : o2.IsOrdinal)
    (hq : q ∈ stageE em o2) :
    truncE o1 q ∈ stageE em o1 := by
  obtain ⟨hqM, δ, hδ, hfunc, hval⟩ := (mem_stageE_iff em h2M h2 q).mp hq
  -- `truncE o1 q ∈ em.M` by separation on `q ∈ em.M`
  let fmTr : Fm := FmOps.bex 1 (FmOps.ex (FmOps.inst3 2 1 0 FmOps.fmIsOPair))
  obtain ⟨tr, htrM, htr_spec⟩ := em.zfc.separation fmTr (fun _ => o1) (fun _ => h1M) q hqM
  have htreq : tr = truncE o1 q := by
    ext z
    rw [htr_spec z, mem_truncE]
    refine and_congr_right fun hzq => ?_
    have hzM := em.zfc.trans q hqM z hzq
    dsimp only [fmTr]
    rw [FmOps.sat_bex em.zfc.trans (by simp [cons, h1M])]
    refine exists_congr fun ξ => and_congr_right fun hξ => ?_
    rw [FmOps.sat_ex]
    constructor
    · rintro ⟨a, _, ha⟩
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])] at ha
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      have haM := em.zfc.trans _ (em.zfc.trans _ hzM ({ξ, a} : ZFSet.{u}) (by simp [ZFSet.pair])) a (by simp)
      refine ⟨a, haM, ?_⟩
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])]; rfl
  have htr_em : truncE o1 q ∈ em.M := htreq ▸ htrM
  have hδord : δ.IsOrdinal := by rcases hδ with h | rfl; exact h2.mem h; exact h2
  -- Domain of `truncE o1 q` is `min δ o1` (`δ` if `δ ⊆ o1`, else `o1`)
  by_cases hle : δ ⊆ o1
  · refine (mem_stageE_iff em h1M h1 _).mpr ⟨htr_em, δ, (hδord.subset_iff_eq_or_mem h1).mp hle |>.symm, ?_, ?_⟩
    · refine ⟨fun p hp => ?_, fun ξ hξ => ?_⟩
      · obtain ⟨hpq, ξ, hξ, a, rfl⟩ := mem_truncE.mp hp
        obtain ⟨ξ', hξ'δ, a', he⟩ := hfunc.1 _ hpq
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
        exact ⟨ξ, hξ'δ, a, rfl⟩
      · obtain ⟨a, ha, hu⟩ := hfunc.2 ξ hξ
        exact ⟨a, pair_mem_truncE.mpr ⟨ha, hle hξ⟩, fun b hb => hu b (pair_mem_truncE.mp hb).1⟩
    · intro ξ hξ a hξa
      exact hval ξ hξ a (pair_mem_truncE.mp hξa).1
  · have ho1δ : o1 ∈ δ := (hδord.not_subset_iff_mem h1).mp hle
    refine (mem_stageE_iff em h1M h1 _).mpr ⟨htr_em, o1, Or.inr rfl, ?_, ?_⟩
    · refine ⟨fun p hp => ?_, fun ξ hξ => ?_⟩
      · obtain ⟨_, ξ, hξ, a, rfl⟩ := mem_truncE.mp hp
        exact ⟨ξ, hξ, a, rfl⟩
      · have hξδ := hδord.mem_trans hξ ho1δ
        obtain ⟨a, ha, hu⟩ := hfunc.2 ξ hξδ
        exact ⟨a, pair_mem_truncE.mpr ⟨ha, hξ⟩, fun b hb => hu b (pair_mem_truncE.mp hb).1⟩
    · intro ξ hξ a hξa
      exact hval ξ (hδord.mem_trans hξ ho1δ) a (pair_mem_truncE.mp hξa).1

theorem leE_truncE_self (o q : ZFSet.{u}) : leE q (truncE o q) := by
  intro ξ a h _
  exact ⟨a, (pair_mem_truncE.mp h).1, subset_rfl⟩

theorem leE_truncE_iff {o p q : ZFSet.{u}}
    (hp_dom : ∀ ξ a, ZFSet.pair ξ a ∈ p → ξ ∈ o) :
    leE q p ↔ leE (truncE o q) p := by
  constructor
  · intro h ξ a hpa ha
    obtain ⟨b, hqb, hab⟩ := h ξ a hpa ha
    exact ⟨b, pair_mem_truncE.mpr ⟨hqb, hp_dom ξ a hpa⟩, hab⟩
  · intro h
    exact leE_trans (leE_truncE_self o q) h

/-- Combine `u ∈ stageE em o1` and `q ∈ stageE em o2` (`o1 ⊆ o2`) by keeping `u` below `o1`,
padding with `∅` up to `o1 ∩ dom q`, and keeping `q` from `o1` upward. -/
noncomputable def combineE (o1 u q : ZFSet.{u}) : ZFSet.{u} :=
  u ∪ (q.sep fun z => ∃ ξ, ξ ∉ o1 ∧ ∃ a, z = ZFSet.pair ξ a) ∪
    (ZFSet.range fun ξ : (o1.sep fun ξ => (∀ a, ZFSet.pair ξ a ∉ u) ∧ ∃ a, ZFSet.pair ξ a ∈ q) => ZFSet.pair ξ.1 ∅)

theorem pair_mem_combineE {o1 u q ξ a : ZFSet.{u}}
    (hu_dom : ∀ η b, ZFSet.pair η b ∈ u → η ∈ o1) :
    ZFSet.pair ξ a ∈ combineE o1 u q ↔
      (ξ ∈ o1 ∧ ZFSet.pair ξ a ∈ u) ∨
      (ξ ∈ o1 ∧ (∀ b, ZFSet.pair ξ b ∉ u) ∧ (∃ b, ZFSet.pair ξ b ∈ q) ∧ a = ∅) ∨
      (ξ ∉ o1 ∧ ZFSet.pair ξ a ∈ q) := by
  dsimp only [combineE]
  simp only [ZFSet.mem_union, ZFSet.mem_sep, ZFSet.mem_range]
  constructor
  · rintro ((h1 | ⟨h2, ξ', hξ', a', heq⟩) | ⟨⟨ξ', hξ'_mem⟩, heq⟩)
    · exact Or.inl ⟨hu_dom ξ a h1, h1⟩
    · obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
      exact Or.inr (Or.inr ⟨hξ', h2⟩)
    · obtain ⟨hξ', hnu, hq⟩ := ZFSet.mem_sep.mp hξ'_mem
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
      exact Or.inr (Or.inl ⟨hξ', hnu, hq, rfl⟩)
  · rintro (⟨_, h1⟩ | ⟨hξ, hnu, hq, rfl⟩ | ⟨hξ, h2⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inr ⟨⟨ξ, ZFSet.mem_sep.mpr ⟨hξ, hnu, hq⟩⟩, rfl⟩
    · exact Or.inl (Or.inr ⟨h2, ξ, hξ, a, rfl⟩)

theorem combineE_mem_stageE (em : ElemTransModel.{u}) {o1 o2 u q : ZFSet.{u}}
    (h1M : o1 ∈ em.M) (h1 : o1.IsOrdinal) (h2M : o2 ∈ em.M) (h2 : o2.IsOrdinal) (hle : o1 ⊆ o2)
    (hu : u ∈ stageE em o1) (hq : q ∈ stageE em o2) :
    combineE o1 u q ∈ stageE em o2 := by
  obtain ⟨huM, δu, hδu, hfu, hvu⟩ := (mem_stageE_iff em h1M h1 u).mp hu
  obtain ⟨hqM, δq, hδq, hfq, hvq⟩ := (mem_stageE_iff em h2M h2 q).mp hq
  have hu_dom : ∀ η b, ZFSet.pair η b ∈ u → η ∈ o1 := fun η b h => by
    obtain ⟨η', hη', b', he⟩ := hfu.1 _ h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    rcases hδu with h' | rfl; exact h1.mem_trans hη' h'; exact hη'
  -- Show each of the 3 pieces of `combineE o1 u q` is in `em.M`!
  let fmHi : Fm := FmOps.ex (FmOps.ex (.and (.neg (.mem 1 3)) (FmOps.inst3 2 1 0 FmOps.fmIsOPair)))
  obtain ⟨qHi, hqHiM, hqHi_spec⟩ := em.zfc.separation fmHi (fun _ => o1) (fun _ => h1M) q hqM
  have hqHi_eq : qHi = q.sep (fun z => ∃ ξ, ξ ∉ o1 ∧ ∃ a, z = ZFSet.pair ξ a) := by
    ext z; rw [hqHi_spec z, ZFSet.mem_sep]
    refine and_congr_right fun hzq => ?_
    have hzM := em.zfc.trans q hqM z hzq
    dsimp only [fmHi]; simp only [FmOps.sat_ex]
    constructor
    · rintro ⟨ξ, _, a, _, hnot, heq⟩
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])] at heq
      exact ⟨ξ, hnot, a, heq⟩
    · rintro ⟨ξ, hnot, a, rfl⟩
      have hξM := em.zfc.trans _ (em.zfc.trans _ hzM ({ξ} : ZFSet.{u}) (by simp [ZFSet.pair])) ξ (by simp)
      have haM := em.zfc.trans _ (em.zfc.trans _ hzM ({ξ, a} : ZFSet.{u}) (by simp [ZFSet.pair])) a (by simp)
      refine ⟨ξ, hξM, a, haM, hnot, ?_⟩
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])]; rfl
  let fmGap : Fm := .and (.all (.neg (FmOps.inst3 2 1 0 FmOps.fmApp))) (FmOps.ex (FmOps.inst3 3 1 0 FmOps.fmApp))
  obtain ⟨gap, hgapM, hgap_spec⟩ := em.zfc.separation fmGap (fun k => match k with | 0 => u | _ => q)
    (fun k => by cases k with | zero => exact huM | succ _ => exact hqM) o1 h1M
  have hgap_eq : gap = o1.sep (fun ξ => (∀ a, ZFSet.pair ξ a ∉ u) ∧ ∃ a, ZFSet.pair ξ a ∈ q) := by
    ext ξ; rw [hgap_spec ξ, ZFSet.mem_sep]
    refine and_congr_right fun hξ => ?_
    dsimp only [fmGap]; simp only [Sat, FmOps.sat_ex]
    refine and_congr ?_ ?_
    · constructor
      · intro h a ha
        have haM := em.zfc.trans _ (em.zfc.trans _ (em.zfc.trans u huM _ ha) ({ξ, a} : ZFSet.{u}) (by simp [ZFSet.pair])) a (by simp)
        have h1 := h a haM
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, huM])] at h1
        exact h1 ha
      · intro h a _ ha
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, huM])] at ha
        exact h a ha
    · constructor
      · rintro ⟨a, _, ha⟩
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hqM])] at ha
        exact ⟨a, ha⟩
      · rintro ⟨a, ha⟩
        have haM := em.zfc.trans _ (em.zfc.trans _ (em.zfc.trans q hqM _ ha) ({ξ, a} : ZFSet.{u}) (by simp [ZFSet.pair])) a (by simp)
        refine ⟨a, haM, ?_⟩
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hqM])]; exact ha
  let fmPad0 : Fm := FmOps.inst3 0 1 2 FmOps.fmIsOPair
  obtain ⟨padSet, hpadM, hpad_spec⟩ := em.zfc.replacement fmPad0 (fun _ => ∅) (fun _ => em.empty_mem) gap hgapM (by
    intro ξ hξ
    have hξM := em.zfc.trans gap hgapM ξ hξ
    refine ⟨ZFSet.pair ξ ∅, ⟨em.pair_mem hξM em.empty_mem, ?_⟩, fun y ⟨hyM, hs⟩ => ?_⟩
    · dsimp only [fmPad0]; rw [FmOps.inst3, FmOps.sat_rename,
        FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, em.pair_mem hξM em.empty_mem])]; rfl
    · dsimp only [fmPad0] at hs; rw [FmOps.inst3, FmOps.sat_rename,
        FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hyM])] at hs; exact hs)
  have hpad_eq : padSet = ZFSet.range fun ξ : (o1.sep fun ξ => (∀ a, ZFSet.pair ξ a ∉ u) ∧ ∃ a, ZFSet.pair ξ a ∈ q) => ZFSet.pair ξ.1 ∅ := by
    ext z; rw [hpad_spec z, ZFSet.mem_range]
    constructor
    · rintro ⟨hzM, ξ, hξ, hs⟩
      dsimp only [fmPad0] at hs
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])] at hs
      exact ⟨⟨ξ, hgap_eq ▸ hξ⟩, hs.symm⟩
    · rintro ⟨⟨ξ, hξ⟩, rfl⟩
      have hξg : ξ ∈ gap := hgap_eq.symm ▸ hξ
      have hξM := em.zfc.trans gap hgapM ξ hξg
      refine ⟨em.pair_mem hξM em.empty_mem, ξ, hξg, ?_⟩
      dsimp only [fmPad0]; rw [FmOps.inst3, FmOps.sat_rename,
        FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, em.pair_mem hξM em.empty_mem])]; rfl
  have hcombM : combineE o1 u q ∈ em.M := by
    have h12 := em.union2_mem huM (hqHi_eq ▸ hqHiM)
    exact em.union2_mem h12 (hpad_eq ▸ hpadM)
  -- Domain of `combineE o1 u q` is `ordMax δu δq`!
  have hδu_ord : δu.IsOrdinal := by rcases hδu with h | rfl; exact h1.mem h; exact h1
  have hδq_ord : δq.IsOrdinal := by rcases hδq with h | rfl; exact h2.mem h; exact h2
  have hδu_sub : δu ⊆ o1 := by rcases hδu with h | rfl; exact h1.subset_of_mem h; exact subset_rfl
  let δ : ZFSet.{u} := ordMax δu δq
  have hδ_spec : δ ∈ o2 ∨ δ = o2 := by
    rcases ordMax_eq_left_or_right hδu_ord hδq_ord with h | h
    · rw [show δ = δu from h]
      rcases hδu with h' | rfl
      · exact Or.inl (hle h')
      · exact (h1.subset_iff_eq_or_mem h2).mp hle |>.symm
    · rw [show δ = δq from h]; exact hδq
  have hδu_le : δu ⊆ δ := subset_ordMax_left δu δq
  have hδq_le : δq ⊆ δ := subset_ordMax_right δu δq
  refine (mem_stageE_iff em h2M h2 _).mpr ⟨hcombM, δ, hδ_spec, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    dsimp only [combineE] at hp
    simp only [ZFSet.mem_union, ZFSet.mem_sep, ZFSet.mem_range] at hp
    rcases hp with (h | ⟨hq', ξ, _, a, rfl⟩) | ⟨⟨ξ, hξ_mem⟩, rfl⟩
    · obtain ⟨ξ, hξ, a, rfl⟩ := hfu.1 p h
      exact ⟨ξ, hδu_le hξ, a, rfl⟩
    · obtain ⟨ξ', hξ', a', he⟩ := hfq.1 _ hq'
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      exact ⟨ξ, hδq_le hξ', a, rfl⟩
    · obtain ⟨_, _, a, hqa⟩ := ZFSet.mem_sep.mp hξ_mem
      obtain ⟨ξ', hξ', a', he⟩ := hfq.1 _ hqa
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      exact ⟨ξ, hδq_le hξ', ∅, rfl⟩
  · intro ξ hξ
    by_cases hξo1 : ξ ∈ o1
    · by_cases hξu : ξ ∈ δu
      · obtain ⟨a, hau, huq⟩ := hfu.2 ξ hξu
        refine ⟨a, (pair_mem_combineE hu_dom).mpr (Or.inl ⟨hξo1, hau⟩), fun b hb => ?_⟩
        rcases (pair_mem_combineE hu_dom).mp hb with ⟨_, hbu⟩ | ⟨_, hnu, _, _⟩ | ⟨hno, _⟩
        · exact huq b hbu
        · exact (hnu a hau).elim
        · exact (hno hξo1).elim
      · have hξq : ξ ∈ δq := (ZFSet.mem_union.mp hξ).resolve_left hξu
        obtain ⟨aq, haq, _⟩ := hfq.2 ξ hξq
        have hnu : ∀ b, ZFSet.pair ξ b ∉ u := fun b hbu => by
          obtain ⟨ξ', hξ', b', he⟩ := hfu.1 _ hbu
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
          exact hξu hξ'
        refine ⟨∅, (pair_mem_combineE hu_dom).mpr (Or.inr (Or.inl ⟨hξo1, hnu, ⟨aq, haq⟩, rfl⟩)), fun b hb => ?_⟩
        rcases (pair_mem_combineE hu_dom).mp hb with ⟨_, hbu⟩ | ⟨_, _, _, rfl⟩ | ⟨hno, _⟩
        · exact (hnu b hbu).elim
        · rfl
        · exact (hno hξo1).elim
    · have hξq : ξ ∈ δq := (ZFSet.mem_union.mp hξ).resolve_left (fun h => hξo1 (hδu_sub h))
      obtain ⟨a, haq, hqu⟩ := hfq.2 ξ hξq
      refine ⟨a, (pair_mem_combineE hu_dom).mpr (Or.inr (Or.inr ⟨hξo1, haq⟩)), fun b hb => ?_⟩
      rcases (pair_mem_combineE hu_dom).mp hb with ⟨ho1, _⟩ | ⟨ho1, _, _, _⟩ | ⟨_, hbq⟩
      · exact (hξo1 ho1).elim
      · exact (hξo1 ho1).elim
      · exact hqu b hbq
  · intro ξ hξ a hξa
    have hξo2 : ξ ∈ o2 := by rcases hδ_spec with h | rfl; exact h2.mem_trans hξ h; exact hξ
    have hξM := em.zfc.trans o2 h2M ξ hξo2
    have hξord := h2.mem hξo2
    rcases (pair_mem_combineE hu_dom).mp hξa with ⟨_, hau⟩ | ⟨_, _, _, rfl⟩ | ⟨_, haq⟩
    · obtain ⟨ξ', hξ', a', he⟩ := hfu.1 _ hau
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      exact hvu ξ hξ' a hau
    · exact empty_mem_stageA em hξM hξord
    · obtain ⟨ξ', hξ', a', he⟩ := hfq.1 _ haq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      exact hvq ξ hξ' a haq

theorem combineE_le_right {o1 u q : ZFSet.{u}}
    (hu_dom : ∀ η b, ZFSet.pair η b ∈ u → η ∈ o1) (hle : leE u (truncE o1 q)) :
    leE (combineE o1 u q) q := by
  intro ξ a hqa ha
  by_cases hξ : ξ ∈ o1
  · obtain ⟨b, hbu, hab⟩ := hle ξ a (pair_mem_truncE.mpr ⟨hqa, hξ⟩) ha
    exact ⟨b, (pair_mem_combineE hu_dom).mpr (Or.inl ⟨hξ, hbu⟩), hab⟩
  · exact ⟨a, (pair_mem_combineE hu_dom).mpr (Or.inr (Or.inr ⟨hξ, hqa⟩)), subset_rfl⟩

theorem combineE_le_left {o1 u q : ZFSet.{u}}
    (hu_dom : ∀ η b, ZFSet.pair η b ∈ u → η ∈ o1) :
    leE (combineE o1 u q) u := by
  intro ξ a hua _
  exact ⟨a, (pair_mem_combineE hu_dom).mpr (Or.inl ⟨hu_dom ξ a hua, hua⟩), subset_rfl⟩

theorem left_le_truncE_combineE {o1 u q : ZFSet.{u}}
    (hu_dom : ∀ η b, ZFSet.pair η b ∈ u → η ∈ o1) :
    leE u (truncE o1 (combineE o1 u q)) := by
  intro ξ a h ha
  obtain ⟨hc, hξ⟩ := pair_mem_truncE.mp h
  rcases (pair_mem_combineE hu_dom).mp hc with ⟨_, hua⟩ | ⟨_, _, _, rfl⟩ | ⟨hno, _⟩
  · exact ⟨a, hua, subset_rfl⟩
  · exact (ha rfl).elim
  · exact (hno hξ).elim

theorem stageE_dom_subset (em : ElemTransModel.{u}) {o p : ZFSet.{u}}
    (hoM : o ∈ em.M) (ho : o.IsOrdinal) (hp : p ∈ stageE em o) :
    ∀ ξ a, ZFSet.pair ξ a ∈ p → ξ ∈ o := by
  obtain ⟨_, δ, hδ, hfunc, _⟩ := (mem_stageE_iff em hoM ho p).mp hp
  intro ξ a h
  obtain ⟨ξ', hξ', a', he⟩ := hfunc.1 _ h
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
  rcases hδ with h1 | rfl; exact ho.mem_trans hξ' h1; exact hξ'

theorem mem_stageE_of_rank_le (em : ElemTransModel.{u}) {o1 o2 s : ZFSet.{u}}
    (h1M : o1 ∈ em.M) (h1 : o1.IsOrdinal) (h2M : o2 ∈ em.M) (h2 : o2.IsOrdinal)
    (hs : s ∈ stageE em o2) (hrank : s.rank ≤ o1.rank) :
    s ∈ stageE em o1 := by
  obtain ⟨hsM, δ, hδ, hfunc, hval⟩ := (mem_stageE_iff em h2M h2 s).mp hs
  have hδord : δ.IsOrdinal := by rcases hδ with h | rfl; exact h2.mem h; exact h2
  have hδle : δ.rank ≤ o1.rank := by
    refine le_trans ?_ hrank
    rw [ZFSet.rank_le_iff]
    intro ξ hξ
    obtain ⟨a, hξa, _⟩ := hfunc.2 ξ hξ
    exact pair_fst_rank_lt hξa
  have hδsub : δ ⊆ o1 := (ord_rank_le_iff_subset hδord h1).mp hδle
  exact (mem_stageE_iff em h1M h1 s).mpr ⟨hsM, δ, (hδord.subset_iff_eq_or_mem h1).mp hδsub |>.symm, hfunc, hval⟩

/-- Stage invariance of `forcesMemSet` and `forcesEqSet` across `stageE em o1 ⊆ stageE em o2`! -/
theorem forcesAtom_stageE_invar (em : ElemTransModel.{u}) {o1 o2 : ZFSet.{u}}
    (h1M : o1 ∈ em.M) (h1 : o1.IsOrdinal) (h2M : o2 ∈ em.M) (h2 : o2.IsOrdinal) (hle : o1 ⊆ o2) :
    ∀ x : ZFSet.{u} × ZFSet.{u}, x.1.rank ≤ o1.rank → x.2.rank ≤ o1.rank →
      ∀ q ∈ stageE em o2,
        (forcesMemSet (stageE em o2) (leE_set (stageE em o2)) q x.1 x.2 ↔
          forcesMemSet (stageE em o1) (leE_set (stageE em o1)) (truncE o1 q) x.1 x.2) ∧
        (forcesEqSet (stageE em o2) (leE_set (stageE em o2)) q x.1 x.2 ↔
          forcesEqSet (stageE em o1) (leE_set (stageE em o1)) (truncE o1 q) x.1 x.2) := by
  let E1 := stageE em o1
  let E2 := stageE em o2
  let le1 := leE_set E1
  let le2 := leE_set E2
  have hP1 := isPreorder_stageE em h1M h1
  have hP2 := isPreorder_stageE em h2M h2
  have hsubE : E1 ⊆ E2 := stageE_mono em h1M h1 h2M h2 hle
  intro x
  induction x using wf_rankPair.induction with
  | h x ih =>
    rcases x with ⟨τ, σ⟩
    intro hτr hσr q hq2
    have htr1 : truncE o1 q ∈ E1 := truncE_mem_stageE em h1M h1 h2M h2 hq2
    constructor
    · rw [forcesMemSet_iff, forcesMemSet_iff]
      have hq2' : q ∈ stageE em o2 := hq2
      have htr1' : truncE o1 q ∈ stageE em o1 := htr1
      simp only [hq2', htr1', true_and]
      constructor
      · intro H u hu1 huq
        have huq' := (pair_mem_leE_set.mp huq).2.2
        have hu_dom := stageE_dom_subset em h1M h1 hu1
        let q' := combineE o1 u q
        have hq'2 : q' ∈ E2 := combineE_mem_stageE em h1M h1 h2M h2 hle hu1 hq2
        have hq'q : leE q' q := combineE_le_right hu_dom huq'
        obtain ⟨r, hr2, hrq', π, s, hmem, hrs, hfe⟩ := H q' hq'2 (pair_mem_leE_set.mpr ⟨hq'2, hq2, hq'q⟩)
        have hs1 : s ∈ E1 := mem_stageE_of_rank_le em h1M h1 h2M h2 (pair_mem_leE_set.mp hrs).2.1
          (le_of_lt ((ZFSet.rank_lt_of_mem (by
            rw [ZFSet.mem_sUnion]; exact ⟨{π, s}, ZFSet.mem_sUnion.mpr ⟨ZFSet.pair π s, hmem, by simp [ZFSet.pair]⟩, by simp⟩
            : s ∈ ⋃₀ ⋃₀ σ)).trans_le ((ZFSet.rank_sUnion_le _).trans (ZFSet.rank_sUnion_le σ)) |>.trans_le hσr))
        have htr_r1 : truncE o1 r ∈ E1 := truncE_mem_stageE em h1M h1 h2M h2 hr2
        have htr_u : leE (truncE o1 r) u :=
          (leE_truncE_iff hu_dom).mp (leE_trans (pair_mem_leE_set.mp hrq').2.2 (combineE_le_left hu_dom))
        have htr_s : leE (truncE o1 r) s :=
          (leE_truncE_iff (stageE_dom_subset em h1M h1 hs1)).mp (pair_mem_leE_set.mp hrs).2.2
        have hπr : π.rank ≤ o1.rank := le_of_lt ((pair_fst_rank_lt hmem).trans_le hσr)
        have hfe1 := (ih (τ, π) (rankPair_lt_right (pair_fst_rank_lt hmem)) hτr hπr r hr2).2.mp hfe
        exact ⟨truncE o1 r, htr_r1, pair_mem_leE_set.mpr ⟨htr_r1, hu1, htr_u⟩, π, s, hmem, pair_mem_leE_set.mpr ⟨htr_r1, hs1, htr_s⟩, hfe1⟩
      · intro H u hu2 huq
        have htr_u1 : truncE o1 u ∈ E1 := truncE_mem_stageE em h1M h1 h2M h2 hu2
        have htr_uq : leE (truncE o1 u) (truncE o1 q) :=
          (leE_truncE_iff (stageE_dom_subset em h1M h1 htr1)).mp (leE_trans (pair_mem_leE_set.mp huq).2.2 (leE_truncE_self o1 q))
        obtain ⟨w, hw1, hwu, π, s, hmem, hws, hfe1⟩ := H (truncE o1 u) htr_u1 (pair_mem_leE_set.mpr ⟨htr_u1, htr1, htr_uq⟩)
        have hw_dom := stageE_dom_subset em h1M h1 hw1
        let r := combineE o1 w u
        have hr2 : r ∈ E2 := combineE_mem_stageE em h1M h1 h2M h2 hle hw1 hu2
        have hru : leE r u := combineE_le_right hw_dom (pair_mem_leE_set.mp hwu).2.2
        have hrs : leE r s := leE_trans (combineE_le_left hw_dom) (pair_mem_leE_set.mp hws).2.2
        have htr_r1 : truncE o1 r ∈ E1 := truncE_mem_stageE em h1M h1 h2M h2 hr2
        have htr_rw : leE (truncE o1 r) w := (leE_truncE_iff hw_dom).mp (combineE_le_left hw_dom)
        have hfe1' : forcesEqSet E1 le1 (truncE o1 r) τ π :=
          forcesEqSet_mono hP1 htr_r1 (pair_mem_leE_set.mpr ⟨htr_r1, hw1, htr_rw⟩) hfe1
        have hπr : π.rank ≤ o1.rank := le_of_lt ((pair_fst_rank_lt hmem).trans_le hσr)
        have hfe2 := (ih (τ, π) (rankPair_lt_right (pair_fst_rank_lt hmem)) hτr hπr r hr2).2.mpr hfe1'
        exact ⟨r, hr2, pair_mem_leE_set.mpr ⟨hr2, hu2, hru⟩, π, s, hmem, pair_mem_leE_set.mpr ⟨hr2, hsubE (pair_mem_leE_set.mp hws).2.1, hrs⟩, hfe2⟩
    · rw [forcesEqSet_iff, forcesEqSet_iff]
      have hq2' : q ∈ stageE em o2 := hq2
      have htr1' : truncE o1 q ∈ stageE em o1 := htr1
      simp only [hq2', htr1', true_and]
      have hdir : ∀ (a b : ZFSet.{u}), a.rank ≤ o1.rank → b.rank ≤ o1.rank →
          (∀ π s, ZFSet.pair π s ∈ a → ∀ r ∈ E2,
            forcesMemSet E2 le2 r π b ↔ forcesMemSet E1 le1 (truncE o1 r) π b) →
          ((∀ π s, ZFSet.pair π s ∈ a → ∀ u ∈ E2, ZFSet.pair u q ∈ le2 → ZFSet.pair u s ∈ le2 →
              ∃ r ∈ E2, ZFSet.pair r u ∈ le2 ∧ forcesMemSet E2 le2 r π b) ↔
           (∀ π s, ZFSet.pair π s ∈ a → ∀ u ∈ E1, ZFSet.pair u (truncE o1 q) ∈ le1 → ZFSet.pair u s ∈ le1 →
              ∃ r ∈ E1, ZFSet.pair r u ∈ le1 ∧ forcesMemSet E1 le1 r π b)) := by
        intro a b har _ hih
        constructor
        · intro H π s hmem u hu1 huq hus
          have hu_dom := stageE_dom_subset em h1M h1 hu1
          let q' := combineE o1 u q
          have hq'2 : q' ∈ E2 := combineE_mem_stageE em h1M h1 h2M h2 hle hu1 hq2
          have hq'q : leE q' q := combineE_le_right hu_dom (pair_mem_leE_set.mp huq).2.2
          have hq's : leE q' s := leE_trans (combineE_le_left hu_dom) (pair_mem_leE_set.mp hus).2.2
          obtain ⟨r, hr2, hrq', hfm2⟩ := H π s hmem q' hq'2 (pair_mem_leE_set.mpr ⟨hq'2, hq2, hq'q⟩) (pair_mem_leE_set.mpr ⟨hq'2, hsubE (pair_mem_leE_set.mp hus).2.1, hq's⟩)
          have htr_r1 : truncE o1 r ∈ E1 := truncE_mem_stageE em h1M h1 h2M h2 hr2
          have htr_u : leE (truncE o1 r) u := (leE_truncE_iff hu_dom).mp (leE_trans (pair_mem_leE_set.mp hrq').2.2 (combineE_le_left hu_dom))
          exact ⟨truncE o1 r, htr_r1, pair_mem_leE_set.mpr ⟨htr_r1, hu1, htr_u⟩, (hih π s hmem r hr2).mp hfm2⟩
        · intro H π s hmem u hu2 huq hus
          have hs1 : s ∈ E1 := mem_stageE_of_rank_le em h1M h1 h2M h2 (pair_mem_leE_set.mp hus).2.1
            (le_of_lt ((ZFSet.rank_lt_of_mem (by
              rw [ZFSet.mem_sUnion]; exact ⟨{π, s}, ZFSet.mem_sUnion.mpr ⟨ZFSet.pair π s, hmem, by simp [ZFSet.pair]⟩, by simp⟩
              : s ∈ ⋃₀ ⋃₀ a)).trans_le ((ZFSet.rank_sUnion_le _).trans (ZFSet.rank_sUnion_le a)) |>.trans_le har))
          have htr_u1 : truncE o1 u ∈ E1 := truncE_mem_stageE em h1M h1 h2M h2 hu2
          have htr_uq : leE (truncE o1 u) (truncE o1 q) :=
            (leE_truncE_iff (stageE_dom_subset em h1M h1 htr1)).mp (leE_trans (pair_mem_leE_set.mp huq).2.2 (leE_truncE_self o1 q))
          have htr_us : leE (truncE o1 u) s :=
            (leE_truncE_iff (stageE_dom_subset em h1M h1 hs1)).mp (pair_mem_leE_set.mp hus).2.2
          obtain ⟨w, hw1, hwu, hfm1⟩ := H π s hmem (truncE o1 u) htr_u1 (pair_mem_leE_set.mpr ⟨htr_u1, htr1, htr_uq⟩) (pair_mem_leE_set.mpr ⟨htr_u1, hs1, htr_us⟩)
          have hw_dom := stageE_dom_subset em h1M h1 hw1
          let r := combineE o1 w u
          have hr2 : r ∈ E2 := combineE_mem_stageE em h1M h1 h2M h2 hle hw1 hu2
          have hru : leE r u := combineE_le_right hw_dom (pair_mem_leE_set.mp hwu).2.2
          have htr_r1 : truncE o1 r ∈ E1 := truncE_mem_stageE em h1M h1 h2M h2 hr2
          have htr_rw : leE (truncE o1 r) w := (leE_truncE_iff hw_dom).mp (combineE_le_left hw_dom)
          have hfm1' : forcesMemSet E1 le1 (truncE o1 r) π b :=
            forcesMemSet_mono hP1 htr_r1 (pair_mem_leE_set.mpr ⟨htr_r1, hw1, htr_rw⟩) hfm1
          exact ⟨r, hr2, pair_mem_leE_set.mpr ⟨hr2, hu2, hru⟩, (hih π s hmem r hr2).mpr hfm1'⟩
      exact and_congr
        (hdir τ σ hτr hσr fun π s hmem r hr2 =>
          (ih (π, σ) (rankPair_lt_left (pair_fst_rank_lt hmem)) (le_of_lt ((pair_fst_rank_lt hmem).trans_le hτr)) hσr r hr2).1)
        (hdir σ τ hσr hτr fun π s hmem r hr2 =>
          (ih (π, τ) (by
            have hc : rankPair π τ = rankPair τ π := by simp [rankPair, max_comm, min_comm]
            change Prod.Lex (· < ·) (· < ·) (rankPair π τ) (rankPair τ σ)
            rw [hc]; exact rankPair_lt_right (pair_fst_rank_lt hmem))
            (le_of_lt ((pair_fst_rank_lt hmem).trans_le hσr)) hτr r hr2).1)

/-! ### Class atomic forcing relations `fMemClass` / `fEqClass` and `AtomicForcing em.M` -/

def fMemClass (em : ElemTransModel.{u}) (p τ σ : ZFSet.{u}) : Prop :=
  ∃ o ∈ em.M, o.IsOrdinal ∧ τ ∈ stageV em o ∧ σ ∈ stageV em o ∧ p ∈ stageE em o ∧
    forcesMemSet (stageE em o) (leE_set (stageE em o)) p τ σ

def fEqClass (em : ElemTransModel.{u}) (p τ σ : ZFSet.{u}) : Prop :=
  ∃ o ∈ em.M, o.IsOrdinal ∧ τ ∈ stageV em o ∧ σ ∈ stageV em o ∧ p ∈ stageE em o ∧
    forcesEqSet (stageE em o) (leE_set (stageE em o)) p τ σ

theorem fMemClass_iff_at (em : ElemTransModel.{u}) {o p τ σ : ZFSet.{u}}
    (hoM : o ∈ em.M) (ho : o.IsOrdinal) (hτ : τ ∈ stageV em o) (hσ : σ ∈ stageV em o) (hp : p ∈ stageE em o) :
    fMemClass em p τ σ ↔ forcesMemSet (stageE em o) (leE_set (stageE em o)) p τ σ := by
  constructor
  · rintro ⟨o', ho'M, ho', hτ', hσ', hp', hf'⟩
    have hτr : τ.rank ≤ o.rank := le_of_lt ((mem_stageV_iff em hoM ho τ).mp hτ).2
    have hσr : σ.rank ≤ o.rank := le_of_lt ((mem_stageV_iff em hoM ho σ).mp hσ).2
    have hτr' : τ.rank ≤ o'.rank := le_of_lt ((mem_stageV_iff em ho'M ho' τ).mp hτ').2
    have hσr' : σ.rank ≤ o'.rank := le_of_lt ((mem_stageV_iff em ho'M ho' σ).mp hσ').2
    rcases ho.subset_total ho' with hle | hle
    · have hp_tr : truncE o p = p := by
        ext z; rw [mem_truncE]
        refine ⟨And.left, fun hz => ⟨hz, ?_⟩⟩
        obtain ⟨_, δ, hδ, hfunc, _⟩ := (mem_stageE_iff em hoM ho p).mp hp
        obtain ⟨ξ, hξ, a, rfl⟩ := hfunc.1 z hz
        exact ⟨ξ, by rcases hδ with h | rfl; exact ho.mem_trans hξ h; exact hξ, a, rfl⟩
      have hinv := (forcesAtom_stageE_invar em hoM ho ho'M ho' hle (τ, σ) hτr hσr p (stageE_mono em hoM ho ho'M ho' hle hp)).1
      rw [hp_tr] at hinv
      exact hinv.mp hf'
    · have hp_tr : truncE o' p = p := by
        ext z; rw [mem_truncE]
        refine ⟨And.left, fun hz => ⟨hz, ?_⟩⟩
        obtain ⟨_, δ, hδ, hfunc, _⟩ := (mem_stageE_iff em ho'M ho' p).mp hp'
        obtain ⟨ξ, hξ, a, rfl⟩ := hfunc.1 z hz
        exact ⟨ξ, by rcases hδ with h | rfl; exact ho'.mem_trans hξ h; exact hξ, a, rfl⟩
      have hinv := (forcesAtom_stageE_invar em ho'M ho' hoM ho hle (τ, σ) hτr' hσr' p hp).1
      rw [hp_tr] at hinv
      exact hinv.mpr hf'
  · intro hf
    exact ⟨o, hoM, ho, hτ, hσ, hp, hf⟩

theorem fEqClass_iff_at (em : ElemTransModel.{u}) {o p τ σ : ZFSet.{u}}
    (hoM : o ∈ em.M) (ho : o.IsOrdinal) (hτ : τ ∈ stageV em o) (hσ : σ ∈ stageV em o) (hp : p ∈ stageE em o) :
    fEqClass em p τ σ ↔ forcesEqSet (stageE em o) (leE_set (stageE em o)) p τ σ := by
  constructor
  · rintro ⟨o', ho'M, ho', hτ', hσ', hp', hf'⟩
    have hτr : τ.rank ≤ o.rank := le_of_lt ((mem_stageV_iff em hoM ho τ).mp hτ).2
    have hσr : σ.rank ≤ o.rank := le_of_lt ((mem_stageV_iff em hoM ho σ).mp hσ).2
    have hτr' : τ.rank ≤ o'.rank := le_of_lt ((mem_stageV_iff em ho'M ho' τ).mp hτ').2
    have hσr' : σ.rank ≤ o'.rank := le_of_lt ((mem_stageV_iff em ho'M ho' σ).mp hσ').2
    rcases ho.subset_total ho' with hle | hle
    · have hp_tr : truncE o p = p := by
        ext z; rw [mem_truncE]
        refine ⟨And.left, fun hz => ⟨hz, ?_⟩⟩
        obtain ⟨_, δ, hδ, hfunc, _⟩ := (mem_stageE_iff em hoM ho p).mp hp
        obtain ⟨ξ, hξ, a, rfl⟩ := hfunc.1 z hz
        exact ⟨ξ, by rcases hδ with h | rfl; exact ho.mem_trans hξ h; exact hξ, a, rfl⟩
      have hinv := (forcesAtom_stageE_invar em hoM ho ho'M ho' hle (τ, σ) hτr hσr p (stageE_mono em hoM ho ho'M ho' hle hp)).2
      rw [hp_tr] at hinv
      exact hinv.mp hf'
    · have hp_tr : truncE o' p = p := by
        ext z; rw [mem_truncE]
        refine ⟨And.left, fun hz => ⟨hz, ?_⟩⟩
        obtain ⟨_, δ, hδ, hfunc, _⟩ := (mem_stageE_iff em ho'M ho' p).mp hp'
        obtain ⟨ξ, hξ, a, rfl⟩ := hfunc.1 z hz
        exact ⟨ξ, by rcases hδ with h | rfl; exact ho'.mem_trans hξ h; exact hξ, a, rfl⟩
      have hinv := (forcesAtom_stageE_invar em ho'M ho' hoM ho hle (τ, σ) hτr' hσr' p hp).2
      rw [hp_tr] at hinv
      exact hinv.mpr hf'
  · intro hf
    exact ⟨o, hoM, ho, hτ, hσ, hp, hf⟩

theorem ElemTransModel.exists_ord_bound (em : ElemTransModel.{u}) {x : ZFSet.{u}} (hxM : x ∈ em.M) :
    ∃ o ∈ em.M, o.IsOrdinal ∧ x ∈ stageV em o := by
  let q : Fm := FmOps.ex (.and (FmOps.inst1 0 FmOps.fmIsOrd)
    (FmOps.ex (.and (FmOps.inst2 0 1 FmOps.fmIsSucc)
      (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex
        (.and (FmOps.rename (fun k => match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | 5 => 7 | _ => 8) fmStageSeq)
          (FmOps.ex (.and (FmOps.inst3 4 6 0 FmOps.fmApp) (.mem 7 0)))))))))))
  -- Even simpler: prove `∃ o ∈ em.M, o.IsOrdinal ∧ x.rank < o.rank` directly from `em.sat_of_univ` via `fmVSeq` or just `o = (Order.succ x.rank).toZFSet`!
  -- Wait: `x.rank.toZFSet` IS in `em.M`! Because in `Set.univ`, every set `x` belongs to `V_o` for some ordinal `o`, so `∃ o s FV FE FL FA V, IsOrd o ∧ s = succ o ∧ fmStageSeq FV FE FL FA s ω two ∧ pair o V ∈ FV ∧ x ∈ V`!
  have huniv : ∀ w : ℕ → ZFSet.{u},
      Sat Set.univ (FmOps.imp (.and (FmOps.inst1 1 FmOps.fmIsOmega) (FmOps.inst1 2 fmIsTwo)) q) w := by
    intro w
    rw [FmOps.sat_imp]
    rintro ⟨hω, htwo⟩
    rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOmega trans_univ trivial] at hω
    rw [FmOps.inst1, FmOps.sat_rename, sat_fmIsTwo trans_univ trivial trivial trivial] at htwo
    simp only [Function.comp] at hω htwo
    dsimp only [q]
    let o : Ordinal.{u} := Order.succ (w 0).rank
    let s : Ordinal.{u} := o + 1
    rw [FmOps.sat_ex]; refine ⟨o.toZFSet, trivial, ?_, ?_⟩
    · rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOrd trans_univ trivial]; exact ZFSet.isOrdinal_toZFSet o
    · rw [FmOps.sat_ex]; refine ⟨s.toZFSet, trivial, ?_, ?_⟩
      · rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsSucc trans_univ trivial trivial]
        exact Ordinal.toZFSet_add_one o
      · rw [FmOps.sat_ex]; refine ⟨ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageV_u ξ.1.rank), trivial, ?_⟩
        rw [FmOps.sat_ex]; refine ⟨ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageE_u ξ.1.rank), trivial, ?_⟩
        rw [FmOps.sat_ex]; refine ⟨ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageL_u ξ.1.rank), trivial, ?_⟩
        rw [FmOps.sat_ex]; refine ⟨ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageA_u ξ.1.rank), trivial, ?_, ?_⟩
        · rw [FmOps.sat_rename]
          have hc : (cons (ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageA_u ξ.1.rank))
              (cons (ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageL_u ξ.1.rank))
                (cons (ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageE_u ξ.1.rank))
                  (cons (ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageV_u ξ.1.rank))
                    (cons s.toZFSet (cons o.toZFSet w))))) ∘
              fun k => match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | 5 => 7 | _ => 8) =
              (fun k => match k with
                | 0 => ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageV_u ξ.1.rank)
                | 1 => ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageE_u ξ.1.rank)
                | 2 => ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageL_u ξ.1.rank)
                | 3 => ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageA_u ξ.1.rank)
                | 4 => s.toZFSet
                | 5 => omegaZF
                | _ => twoZF) := by
            funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => exact hω | succ _ => exact htwo
          rw [hc, sat_fmStageSeq trans_univ trivial trivial trivial trivial trivial trivial]
          exact isStageSeq_univ s
        · rw [FmOps.sat_ex]; refine ⟨stageV_u o, trivial, ?_, ?_⟩
          · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp trans_univ trivial]
            exact ZFSet.mem_range.mpr ⟨⟨o.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ o)⟩, by rw [Ordinal.rank_toZFSet]; rfl⟩
          · rw [stageV_u_eq]; exact ZFSet.mem_vonNeumann_succ (w 0)
  have h1M : ({∅} : ZFSet.{u}) ∈ em.M := by rw [← ZFSet.pair_eq_singleton]; exact em.zfc.pairing _ em.empty_mem _ em.empty_mem
  have hm := em.sat_of_univ (v := fun k => match k with | 0 => x | 1 => omegaZF | _ => twoZF)
    (fun k => by cases k with | zero => exact hxM | succ k => cases k with | zero => exact em.zfc.infinity | succ _ => exact twoZF_mem em) huniv
  rw [FmOps.sat_imp] at hm
  have hpre : Sat em.M ((FmOps.inst1 1 FmOps.fmIsOmega).and (FmOps.inst1 2 fmIsTwo))
      (fun k => match k with | 0 => x | 1 => omegaZF | _ => twoZF) := by
    refine ⟨?_, ?_⟩
    · rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOmega em.zfc.trans (by dsimp only [Function.comp]; exact em.zfc.infinity)]; rfl
    · rw [FmOps.inst1, FmOps.sat_rename, sat_fmIsTwo em.zfc.trans em.empty_mem h1M (by simp [Function.comp, twoZF_mem em])]; rfl
  have hex := hm hpre
  dsimp only [q] at hex
  rw [FmOps.sat_ex] at hex; rcases hex with ⟨o, hoM, ho, hex⟩
  rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOrd em.zfc.trans (by simp [Function.comp, cons, hoM])] at ho
  rw [FmOps.sat_ex] at hex; rcases hex with ⟨s, hsM, hseq_s, hex⟩
  rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsSucc em.zfc.trans (by simp [Function.comp, cons, hsM]) (by simp [Function.comp, cons, hoM])] at hseq_s
  simp only [Function.comp, cons] at hseq_s
  rw [FmOps.sat_ex] at hex; rcases hex with ⟨FV, hFV, hex⟩
  rw [FmOps.sat_ex] at hex; rcases hex with ⟨FE, hFE, hex⟩
  rw [FmOps.sat_ex] at hex; rcases hex with ⟨FL, hFL, hex⟩
  rw [FmOps.sat_ex] at hex; rcases hex with ⟨FA, hFA, hst, hex⟩
  rw [FmOps.sat_rename] at hst
  have hc : (cons FA (cons FL (cons FE (cons FV (cons s (cons o fun k => match k with | 0 => x | 1 => omegaZF | _ => twoZF))))) ∘
      fun k => match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | 5 => 7 | _ => 8) =
      (fun k => match k with | 0 => FV | 1 => FE | 2 => FL | 3 => FA | 4 => s | 5 => omegaZF | _ => twoZF) := by
    funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
  rw [hc, sat_fmStageSeq em.zfc.trans hFV hFE hFL hFA hsM (twoZF_mem em)] at hst
  rw [FmOps.sat_ex] at hex; rcases hex with ⟨V, _, hVapp, hxV⟩
  rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hFV])] at hVapp
  simp only [Function.comp, cons] at hVapp hxV
  have ho_in : o ∈ s := hseq_s ▸ mem_succ_self o
  have hV0 := (stageData_spec em hoM ho hFV hFE hFL hFA hst ho_in).1
  obtain ⟨V0, _, hVu⟩ := hst.2.1.2 o ho_in
  have hVeq : V = stageV em o := (hVu V hVapp).trans (hVu _ hV0).symm
  exact ⟨o, hoM, ho, hVeq ▸ hxV⟩

/-! ### First-order formulas `fmInClassE`, `fmLeClassE`, `fmFMemClass`, `fmFEqClass` -/

/-- `fmStageAt`: vars 0 = o, 1 = V, 2 = E, 3 = ω, 4 = two.
Says `IsOrd o ∧ ∃ s FV FE FL FA, s = succ o ∧ fmStageSeq FV FE FL FA s ω two ∧ pair o V ∈ FV ∧ pair o E ∈ FE`. -/
def fmStageAt : Fm :=
  .and (FmOps.inst1 0 FmOps.fmIsOrd)
    (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex
      (.and (FmOps.inst2 4 5 FmOps.fmIsSucc)
        (.and (FmOps.rename (fun k => match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | 5 => 8 | _ => 9) fmStageSeq)
          (.and (FmOps.inst3 3 5 6 FmOps.fmApp) (FmOps.inst3 2 5 7 FmOps.fmApp)))))))))

/-! ### Complete `sat_fmStageAt` with `ho : o.IsOrdinal` in scope! -/

theorem sat_fmStageAt' (em : ElemTransModel.{u}) {o V E : ZFSet.{u}}
    (hoM : o ∈ em.M) (hVM : V ∈ em.M) (hEM : E ∈ em.M) :
    Sat em.M fmStageAt (fun k => match k with | 0 => o | 1 => V | 2 => E | 3 => omegaZF | _ => twoZF) ↔
      o.IsOrdinal ∧ V = stageV em o ∧ E = stageE em o := by
  dsimp only [fmStageAt]
  simp only [Sat, FmOps.inst1, FmOps.sat_rename]
  rw [FmOps.sat_fmIsOrd em.zfc.trans (by simp [Function.comp, hoM])]
  refine and_congr_right fun ho => ?_
  simp only [FmOps.sat_ex]
  constructor
  · rintro ⟨s, hsM, FV, hFV, FE, hFE, FL, hFL, FA, hFA, hs_eq, hst, hVapp, hEapp⟩
    rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsSucc em.zfc.trans (by simp [Function.comp, cons, hsM]) (by simp [Function.comp, cons, hoM])] at hs_eq
    simp only [Function.comp, cons] at hs_eq
    rw [FmOps.sat_rename] at hst
    have hc : (cons FA (cons FL (cons FE (cons FV (cons s fun k => match k with | 0 => o | 1 => V | 2 => E | 3 => omegaZF | _ => twoZF)))) ∘
        fun k => match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | 5 => 8 | _ => 9) =
        (fun k => match k with | 0 => FV | 1 => FE | 2 => FL | 3 => FA | 4 => s | 5 => omegaZF | _ => twoZF) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc, sat_fmStageSeq em.zfc.trans hFV hFE hFL hFA hsM (twoZF_mem em)] at hst
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hFV])] at hVapp
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hFE])] at hEapp
    simp only [Function.comp, cons] at hVapp hEapp
    have ho_in : o ∈ s := hs_eq ▸ mem_succ_self o
    obtain ⟨hV0, hE0, _, _⟩ := stageData_spec em hoM ho hFV hFE hFL hFA hst ho_in
    obtain ⟨_, _, hVu⟩ := hst.2.1.2 o ho_in
    obtain ⟨_, _, hEu⟩ := hst.2.2.1.2 o ho_in
    exact ⟨(hVu V hVapp).trans (hVu _ hV0).symm, (hEu E hEapp).trans (hEu _ hE0).symm⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨FV, hFV, FE, hFE, FL, hFL, FA, hFA, hst⟩ := em.exists_stageSeq' (em.succ_mem hoM) (ZFSet.isOrdinal_succ ho)
    obtain ⟨hV0, hE0, _, _⟩ := stageData_spec em hoM ho hFV hFE hFL hFA hst (mem_succ_self o)
    refine ⟨insert o o, em.succ_mem hoM, FV, hFV, FE, hFE, FL, hFL, FA, hFA, ?_, ?_, ?_, ?_⟩
    · rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsSucc em.zfc.trans (by simp [Function.comp, cons, em.succ_mem hoM]) (by simp [Function.comp, cons, hoM])]; rfl
    · rw [FmOps.sat_rename]
      have hc : (cons FA (cons FL (cons FE (cons FV (cons (insert o o) fun k => match k with | 0 => o | 1 => stageV em o | 2 => stageE em o | 3 => omegaZF | _ => twoZF)))) ∘
          fun k => match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | 5 => 8 | _ => 9) =
          (fun k => match k with | 0 => FV | 1 => FE | 2 => FL | 3 => FA | 4 => insert o o | 5 => omegaZF | _ => twoZF) := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
      rw [hc, sat_fmStageSeq em.zfc.trans hFV hFE hFL hFA (em.succ_mem hoM) (twoZF_mem em)]
      exact hst
    · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hFV])]; exact hV0
    · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hFE])]; exact hE0

/-- `fmIsLeESet`: vars 0 = L, 1 = E. Says `L = leE_set E`. -/
def fmIsLeESet : Fm :=
  .and (FmOps.ball 0 (FmOps.bex 2 (FmOps.bex 3 (.and (FmOps.inst3 2 1 0 FmOps.fmIsOPair) (FmOps.inst2 1 0 fmLeERaw)))))
    (FmOps.ball 1 (FmOps.ball 2 (FmOps.imp (FmOps.inst2 1 0 fmLeERaw) (FmOps.inst3 2 1 0 FmOps.fmApp))))

theorem sat_fmIsLeESet {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
    {L E : ZFSet.{u}} (hLM : L ∈ M) (hEM : E ∈ M) :
    Sat M fmIsLeESet (fun k => match k with | 0 => L | _ => E) ↔ L = leE_set E := by
  dsimp only [fmIsLeESet]
  simp only [Sat]
  rw [FmOps.sat_ball hT hLM, FmOps.sat_ball hT hEM]
  constructor
  · rintro ⟨h1, h2⟩
    ext z
    rw [leE_set, ZFSet.mem_sep]
    constructor
    · intro hz
      have h := h1 z hz
      rw [FmOps.sat_bex hT (by simp [cons, hEM])] at h
      rcases h with ⟨q, hq, h⟩
      have hqM := hT E hEM q hq
      rw [FmOps.sat_bex hT (by simp [cons, hEM])] at h
      rcases h with ⟨p, hp, heq, hle⟩
      have hpM := hT E hEM p hp
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hT (by simp [Function.comp, cons, hT L hLM z hz])] at heq
      rw [FmOps.inst2, FmOps.sat_rename] at hle
      have hc : (cons p (cons q (cons z fun k => match k with | 0 => L | _ => E)) ∘ fun k => match k with | 0 => 1 | _ => 0) =
          (fun k => match k with | 0 => q | _ => p) := by funext k; cases k <;> rfl
      rw [hc, sat_fmLeERaw hT hqM hpM] at hle
      simp only [Function.comp, cons] at heq
      exact ⟨heq ▸ ZFSet.pair_mem_prod.mpr ⟨hq, hp⟩, q, hq, p, hp, heq, hle⟩
    · rintro ⟨_, q, hq, p, hp, rfl, hle⟩
      have hqM := hT E hEM q hq; have hpM := hT E hEM p hp
      have h := h2 q hq
      rw [FmOps.sat_ball hT (by simp [cons, hEM])] at h
      have h' := h p hp
      rw [FmOps.sat_imp, FmOps.inst2, FmOps.sat_rename, FmOps.inst3, FmOps.sat_rename,
        FmOps.sat_fmApp hT (by simp [Function.comp, cons, hLM])] at h'
      have hc : (cons p (cons q fun k => match k with | 0 => L | _ => E) ∘ fun k => match k with | 0 => 1 | _ => 0) =
          (fun k => match k with | 0 => q | _ => p) := by funext k; cases k <;> rfl
      rw [hc, sat_fmLeERaw hT hqM hpM] at h'
      exact h' hle
  · rintro rfl
    constructor
    · intro z hz
      obtain ⟨_, q, hq, p, hp, rfl, hle⟩ := ZFSet.mem_sep.mp hz
      have hqM := hT E hEM q hq; have hpM := hT E hEM p hp
      rw [FmOps.sat_bex hT (by simp [cons, hEM])]; refine ⟨q, hq, ?_⟩
      rw [FmOps.sat_bex hT (by simp [cons, hEM])]; refine ⟨p, hp, ?_, ?_⟩
      · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hT (by simp [Function.comp, cons, hT _ hLM _ hz])]; rfl
      · rw [FmOps.inst2, FmOps.sat_rename]
        have hc : (cons p (cons q (cons (ZFSet.pair q p) fun k => match k with | 0 => leE_set E | _ => E)) ∘ fun k => match k with | 0 => 1 | _ => 0) =
            (fun k => match k with | 0 => q | _ => p) := by funext k; cases k <;> rfl
        rw [hc, sat_fmLeERaw hT hqM hpM]; exact hle
    · intro q hq
      have hqM := hT E hEM q hq
      rw [FmOps.sat_ball hT (by simp [cons, hEM])]
      intro p hp
      have hpM := hT E hEM p hp
      rw [FmOps.sat_imp, FmOps.inst2, FmOps.sat_rename, FmOps.inst3, FmOps.sat_rename,
        FmOps.sat_fmApp hT (by simp [Function.comp, cons, hLM])]
      have hc : (cons p (cons q fun k => match k with | 0 => leE_set E | _ => E) ∘ fun k => match k with | 0 => 1 | _ => 0) =
          (fun k => match k with | 0 => q | _ => p) := by funext k; cases k <;> rfl
      rw [hc, sat_fmLeERaw hT hqM hpM]
      intro hle
      exact pair_mem_leE_set.mpr ⟨hq, hp, hle⟩

/-- `fmInClassE`: vars 0 = p, 1 = ω, 2 = two. -/
def fmInClassE : Fm :=
  FmOps.ex (FmOps.ex (FmOps.ex (.and (FmOps.inst5 2 1 0 4 5 fmStageAt) (.mem 3 0))))

/-- `fmLeClassE`: vars 0 = q, 1 = p, 2 = ω, 3 = two. -/
def fmLeClassE : Fm :=
  .and (FmOps.inst3 0 2 3 fmInClassE)
    (.and (FmOps.inst3 1 2 3 fmInClassE) (FmOps.inst2 0 1 fmLeERaw))

/-- `fmFMemClass`: vars 0 = p, 1 = τ, 2 = σ, 3 = ω, 4 = two. -/
def fmFMemClass : Fm :=
  FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex
    (.and (FmOps.inst5 3 2 1 7 8 fmStageAt)
      (.and (FmOps.inst2 0 1 fmIsLeESet)
        (.and (.mem 5 2) (.and (.mem 6 2) (.and (.mem 4 1)
          (FmOps.inst5 4 5 6 1 0 fmForcesMemSet)))))))))

/-- `fmFEqClass`: vars 0 = p, 1 = τ, 2 = σ, 3 = ω, 4 = two. -/
def fmFEqClass : Fm :=
  FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex
    (.and (FmOps.inst5 3 2 1 7 8 fmStageAt)
      (.and (FmOps.inst2 0 1 fmIsLeESet)
        (.and (.mem 5 2) (.and (.mem 6 2) (.and (.mem 4 1)
          (FmOps.inst5 4 5 6 1 0 fmForcesEqSet)))))))))

theorem sat_fmInClassE (em : ElemTransModel.{u}) {p : ZFSet.{u}} (hpM : p ∈ em.M) :
    Sat em.M fmInClassE (cons p (fun k => match k with | 0 => omegaZF | _ => twoZF)) ↔ p ∈ classE em := by
  dsimp only [fmInClassE, classE]
  simp only [FmOps.sat_ex]
  constructor
  · rintro ⟨o, hoM, V, hVM, E, hEM, hst, hpE⟩
    rw [FmOps.inst5, FmOps.sat_rename] at hst
    have hc : (cons E (cons V (cons o (cons p fun k => match k with | 0 => omegaZF | _ => twoZF))) ∘
        fun k => match k with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 4 | _ => 5) =
        (fun k => match k with | 0 => o | 1 => V | 2 => E | 3 => omegaZF | _ => twoZF) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc, sat_fmStageAt' em hoM hVM hEM] at hst
    exact ⟨o, hoM, hst.1, hst.2.2 ▸ hpE⟩
  · rintro ⟨o, hoM, ho, hpE⟩
    refine ⟨o, hoM, stageV em o, (stage_mem em hoM ho).1, stageE em o, (stage_mem em hoM ho).2.1, ?_, hpE⟩
    rw [FmOps.inst5, FmOps.sat_rename]
    have hc : (cons (stageE em o) (cons (stageV em o) (cons o (cons p fun k => match k with | 0 => omegaZF | _ => twoZF))) ∘
        fun k => match k with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 4 | _ => 5) =
        (fun k => match k with | 0 => o | 1 => stageV em o | 2 => stageE em o | 3 => omegaZF | _ => twoZF) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc, sat_fmStageAt' em hoM (stage_mem em hoM ho).1 (stage_mem em hoM ho).2.1]
    exact ⟨ho, rfl, rfl⟩

theorem sat_fmLeClassE (em : ElemTransModel.{u}) {q p : ZFSet.{u}} (hqM : q ∈ em.M) (hpM : p ∈ em.M) :
    Sat em.M fmLeClassE (cons q (cons p (fun k => match k with | 0 => omegaZF | _ => twoZF))) ↔
      q ∈ classE em ∧ p ∈ classE em ∧ leE q p := by
  dsimp only [fmLeClassE]
  simp only [Sat]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [FmOps.inst3, FmOps.sat_rename]
    have hc : (cons q (cons p fun k => match k with | 0 => omegaZF | _ => twoZF) ∘ fun k => match k with | 0 => 0 | 1 => 2 | _ => 3) =
        cons q (fun k => match k with | 0 => omegaZF | _ => twoZF) := by
      funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc, sat_fmInClassE em hqM]
  · rw [FmOps.inst3, FmOps.sat_rename]
    have hc : (cons q (cons p fun k => match k with | 0 => omegaZF | _ => twoZF) ∘ fun k => match k with | 0 => 1 | 1 => 2 | _ => 3) =
        cons p (fun k => match k with | 0 => omegaZF | _ => twoZF) := by
      funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc, sat_fmInClassE em hpM]
  · rw [FmOps.inst2, FmOps.sat_rename]
    have hc : (cons q (cons p fun k => match k with | 0 => omegaZF | _ => twoZF) ∘ fun k => match k with | 0 => 0 | _ => 1) =
        (fun k => match k with | 0 => q | _ => p) := by funext k; cases k <;> rfl
    rw [hc, sat_fmLeERaw em.zfc.trans hqM hpM]

theorem sat_fmFMemClass (em : ElemTransModel.{u}) {p τ σ : ZFSet.{u}}
    (hpM : p ∈ em.M) (hτM : τ ∈ em.M) (hσM : σ ∈ em.M) :
    Sat em.M fmFMemClass (cons p (cons τ (cons σ (fun k => match k with | 0 => omegaZF | _ => twoZF)))) ↔
      p ∈ classE em ∧ fMemClass em p τ σ := by
  dsimp only [fmFMemClass, fMemClass]
  simp only [FmOps.sat_ex]
  constructor
  · rintro ⟨o, hoM, V, hVM, E, hEM, L, hLM, hst, hLeq, hτV, hσV, hpE, hf⟩
    rw [FmOps.inst5, FmOps.sat_rename] at hst
    have hc1 : (cons L (cons E (cons V (cons o (cons p (cons τ (cons σ fun k => match k with | 0 => omegaZF | _ => twoZF)))))) ∘
        fun k => match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 7 | _ => 8) =
        (fun k => match k with | 0 => o | 1 => V | 2 => E | 3 => omegaZF | _ => twoZF) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc1, sat_fmStageAt' em hoM hVM hEM] at hst
    obtain ⟨ho, rfl, rfl⟩ := hst
    rw [FmOps.inst2, FmOps.sat_rename] at hLeq
    have hc2 : (cons L (cons (stageE em o) (cons (stageV em o) (cons o (cons p (cons τ (cons σ fun k => match k with | 0 => omegaZF | _ => twoZF)))))) ∘
        fun k => match k with | 0 => 0 | _ => 1) = (fun k => match k with | 0 => L | _ => stageE em o) := by
      funext k; cases k <;> rfl
    rw [hc2, sat_fmIsLeESet em.zfc.trans hLM hEM] at hLeq
    subst hLeq
    rw [FmOps.inst5, FmOps.sat_rename] at hf
    have hc3 : (cons (leE_set (stageE em o)) (cons (stageE em o) (cons (stageV em o) (cons o (cons p (cons τ (cons σ fun k => match k with | 0 => omegaZF | _ => twoZF)))))) ∘
        fun k => match k with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 1 | _ => 0) =
        cons p (cons τ (cons σ (fun k => match k with | 0 => stageE em o | _ => leE_set (stageE em o)))) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc3, em.sat_fmForcesMemSet hEM hLM ZFSet.sep_subset hpM hτM hσM] at hf
    exact ⟨⟨o, hoM, ho, hpE⟩, o, hoM, ho, hτV, hσV, hpE, hf.2⟩
  · rintro ⟨_, o, hoM, ho, hτV, hσV, hpE, hf⟩
    have hVM := (stage_mem em hoM ho).1
    have hEM := (stage_mem em hoM ho).2.1
    have hLM := leE_set_mem em hEM
    refine ⟨o, hoM, stageV em o, hVM, stageE em o, hEM, leE_set (stageE em o), hLM, ?_, ?_, hτV, hσV, hpE, ?_⟩
    · rw [FmOps.inst5, FmOps.sat_rename]
      have hc1 : (cons (leE_set (stageE em o)) (cons (stageE em o) (cons (stageV em o) (cons o (cons p (cons τ (cons σ fun k => match k with | 0 => omegaZF | _ => twoZF)))))) ∘
          fun k => match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 7 | _ => 8) =
          (fun k => match k with | 0 => o | 1 => stageV em o | 2 => stageE em o | 3 => omegaZF | _ => twoZF) := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
      rw [hc1, sat_fmStageAt' em hoM hVM hEM]; exact ⟨ho, rfl, rfl⟩
    · rw [FmOps.inst2, FmOps.sat_rename]
      have hc2 : (cons (leE_set (stageE em o)) (cons (stageE em o) (cons (stageV em o) (cons o (cons p (cons τ (cons σ fun k => match k with | 0 => omegaZF | _ => twoZF)))))) ∘
          fun k => match k with | 0 => 0 | _ => 1) = (fun k => match k with | 0 => leE_set (stageE em o) | _ => stageE em o) := by
        funext k; cases k <;> rfl
      rw [hc2, sat_fmIsLeESet em.zfc.trans hLM hEM]
    · rw [FmOps.inst5, FmOps.sat_rename]
      have hc3 : (cons (leE_set (stageE em o)) (cons (stageE em o) (cons (stageV em o) (cons o (cons p (cons τ (cons σ fun k => match k with | 0 => omegaZF | _ => twoZF)))))) ∘
          fun k => match k with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 1 | _ => 0) =
          cons p (cons τ (cons σ (fun k => match k with | 0 => stageE em o | _ => leE_set (stageE em o)))) := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
      rw [hc3, em.sat_fmForcesMemSet hEM hLM ZFSet.sep_subset hpM hτM hσM]
      exact ⟨hpE, hf⟩

theorem sat_fmFEqClass (em : ElemTransModel.{u}) {p τ σ : ZFSet.{u}}
    (hpM : p ∈ em.M) (hτM : τ ∈ em.M) (hσM : σ ∈ em.M) :
    Sat em.M fmFEqClass (cons p (cons τ (cons σ (fun k => match k with | 0 => omegaZF | _ => twoZF)))) ↔
      p ∈ classE em ∧ fEqClass em p τ σ := by
  dsimp only [fmFEqClass, fEqClass]
  simp only [FmOps.sat_ex]
  constructor
  · rintro ⟨o, hoM, V, hVM, E, hEM, L, hLM, hst, hLeq, hτV, hσV, hpE, hf⟩
    rw [FmOps.inst5, FmOps.sat_rename] at hst
    have hc1 : (cons L (cons E (cons V (cons o (cons p (cons τ (cons σ fun k => match k with | 0 => omegaZF | _ => twoZF)))))) ∘
        fun k => match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 7 | _ => 8) =
        (fun k => match k with | 0 => o | 1 => V | 2 => E | 3 => omegaZF | _ => twoZF) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc1, sat_fmStageAt' em hoM hVM hEM] at hst
    obtain ⟨ho, rfl, rfl⟩ := hst
    rw [FmOps.inst2, FmOps.sat_rename] at hLeq
    have hc2 : (cons L (cons (stageE em o) (cons (stageV em o) (cons o (cons p (cons τ (cons σ fun k => match k with | 0 => omegaZF | _ => twoZF)))))) ∘
        fun k => match k with | 0 => 0 | _ => 1) = (fun k => match k with | 0 => L | _ => stageE em o) := by
      funext k; cases k <;> rfl
    rw [hc2, sat_fmIsLeESet em.zfc.trans hLM hEM] at hLeq
    subst hLeq
    rw [FmOps.inst5, FmOps.sat_rename] at hf
    have hc3 : (cons (leE_set (stageE em o)) (cons (stageE em o) (cons (stageV em o) (cons o (cons p (cons τ (cons σ fun k => match k with | 0 => omegaZF | _ => twoZF)))))) ∘
        fun k => match k with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 1 | _ => 0) =
        cons p (cons τ (cons σ (fun k => match k with | 0 => stageE em o | _ => leE_set (stageE em o)))) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc3, em.sat_fmForcesEqSet hEM hLM ZFSet.sep_subset hpM hτM hσM] at hf
    exact ⟨⟨o, hoM, ho, hpE⟩, o, hoM, ho, hτV, hσV, hpE, hf.2⟩
  · rintro ⟨_, o, hoM, ho, hτV, hσV, hpE, hf⟩
    have hVM := (stage_mem em hoM ho).1
    have hEM := (stage_mem em hoM ho).2.1
    have hLM := leE_set_mem em hEM
    refine ⟨o, hoM, stageV em o, hVM, stageE em o, hEM, leE_set (stageE em o), hLM, ?_, ?_, hτV, hσV, hpE, ?_⟩
    · rw [FmOps.inst5, FmOps.sat_rename]
      have hc1 : (cons (leE_set (stageE em o)) (cons (stageE em o) (cons (stageV em o) (cons o (cons p (cons τ (cons σ fun k => match k with | 0 => omegaZF | _ => twoZF)))))) ∘
          fun k => match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 7 | _ => 8) =
          (fun k => match k with | 0 => o | 1 => stageV em o | 2 => stageE em o | 3 => omegaZF | _ => twoZF) := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
      rw [hc1, sat_fmStageAt' em hoM hVM hEM]; exact ⟨ho, rfl, rfl⟩
    · rw [FmOps.inst2, FmOps.sat_rename]
      have hc2 : (cons (leE_set (stageE em o)) (cons (stageE em o) (cons (stageV em o) (cons o (cons p (cons τ (cons σ fun k => match k with | 0 => omegaZF | _ => twoZF)))))) ∘
          fun k => match k with | 0 => 0 | _ => 1) = (fun k => match k with | 0 => leE_set (stageE em o) | _ => stageE em o) := by
        funext k; cases k <;> rfl
      rw [hc2, sat_fmIsLeESet em.zfc.trans hLM hEM]
    · rw [FmOps.inst5, FmOps.sat_rename]
      have hc3 : (cons (leE_set (stageE em o)) (cons (stageE em o) (cons (stageV em o) (cons o (cons p (cons τ (cons σ fun k => match k with | 0 => omegaZF | _ => twoZF)))))) ∘
          fun k => match k with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 1 | _ => 0) =
          cons p (cons τ (cons σ (fun k => match k with | 0 => stageE em o | _ => leE_set (stageE em o)))) := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
      rw [hc3, em.sat_fmForcesEqSet hEM hLM ZFSet.sep_subset hpM hτM hσM]
      exact ⟨hpE, hf⟩

/-! ### Class genericity and `classAtomicForcing` -/

structure IsClassGeneric (em : ElemTransModel.{u}) (G : ZFSet.{u}) : Prop where
  sub : ∀ p ∈ G, p ∈ classE em
  one_mem : (∅ : ZFSet.{u}) ∈ G
  up : ∀ p ∈ G, ∀ q ∈ classE em, leE p q → q ∈ G
  compat : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, leE r p ∧ leE r q
  meets_def : ∀ (d : Fm) (v : ℕ → ZFSet.{u}), (∀ n, v n ∈ em.M) →
    (∀ p ∈ classE em, ∃ q ∈ classE em, leE q p ∧ Sat em.M d (cons q v)) →
    ∃ p ∈ G, Sat em.M d (cons p v)

theorem isSetGeneric_trunc (em : ElemTransModel.{u}) {G o : ZFSet.{u}}
    (hG : IsClassGeneric em G) (hoM : o ∈ em.M) (ho : o.IsOrdinal) :
    IsSetGeneric em.M (stageE em o) (leE_set (stageE em o)) ∅ (G.sep (· ∈ stageE em o)) := by
  let Go := G.sep (· ∈ stageE em o)
  have hEoM := (stage_mem em hoM ho).2.1
  refine ⟨⟨fun p hp => (ZFSet.mem_sep.mp hp).2, ZFSet.mem_sep.mpr ⟨hG.one_mem, empty_mem_stageE em hoM ho⟩, ?_, ?_⟩, ?_⟩
  · intro p hp q hq hle
    exact ZFSet.mem_sep.mpr ⟨hG.up p (ZFSet.mem_sep.mp hp).1 q ⟨o, hoM, ho, hq⟩ (pair_mem_leE_set.mp hle).2.2, hq⟩
  · intro p hp q hq
    obtain ⟨r, hrG, hrp, hrq⟩ := hG.compat p (ZFSet.mem_sep.mp hp).1 q (ZFSet.mem_sep.mp hq).1
    obtain ⟨o', ho'M, ho', hrE'⟩ := hG.sub r hrG
    let tr := truncE o r
    have htr1 : tr ∈ stageE em o := truncE_mem_stageE em hoM ho ho'M ho' hrE'
    have htrG : tr ∈ G := hG.up r hrG tr ⟨o, hoM, ho, htr1⟩ (leE_truncE_self o r)
    have htrp : leE tr p := (leE_truncE_iff (stageE_dom_subset em hoM ho (ZFSet.mem_sep.mp hp).2)).mp hrp
    have htrq : leE tr q := (leE_truncE_iff (stageE_dom_subset em hoM ho (ZFSet.mem_sep.mp hq).2)).mp hrq
    exact ⟨tr, ZFSet.mem_sep.mpr ⟨htrG, htr1⟩,
      pair_mem_leE_set.mpr ⟨htr1, (ZFSet.mem_sep.mp hp).2, htrp⟩,
      pair_mem_leE_set.mpr ⟨htr1, (ZFSet.mem_sep.mp hq).2, htrq⟩⟩
  · intro D hDM hDsub hDdense
    -- `d`: `∃ u ∈ D, leE q u` (vars: 0 = q, 1 = D)
    let d : Fm := FmOps.bex 1 (FmOps.inst2 1 0 fmLeERaw)
    have hd : ∀ p ∈ classE em, ∃ q ∈ classE em, leE q p ∧ Sat em.M d (cons q (fun _ => D)) := by
      intro p ⟨o2, ho2M, ho2, hp2⟩
      let o' := ordMax o o2
      have ho'M : o' ∈ em.M := ordMax_mem em hoM ho2M
      have ho' : o'.IsOrdinal := ordMax_isOrdinal ho ho2
      have h1le : o ⊆ o' := subset_ordMax_left o o2
      have h2le : o2 ⊆ o' := subset_ordMax_right o o2
      have hp' : p ∈ stageE em o' := stageE_mono em ho2M ho2 ho'M ho' h2le hp2
      have htr : truncE o p ∈ stageE em o := truncE_mem_stageE em hoM ho ho'M ho' hp'
      obtain ⟨u, huD, hup⟩ := hDdense (truncE o p) htr
      have hu1 : u ∈ stageE em o := hDsub huD
      have hu_dom := stageE_dom_subset em hoM ho hu1
      let q := combineE o u p
      have hq' : q ∈ stageE em o' := combineE_mem_stageE em hoM ho ho'M ho' h1le hu1 hp'
      have hqp : leE q p := combineE_le_right hu_dom (pair_mem_leE_set.mp hup).2.2
      have hqu : leE q u := combineE_le_left hu_dom
      refine ⟨q, ⟨o', ho'M, ho', hq'⟩, hqp, ?_⟩
      dsimp only [d]
      rw [FmOps.sat_bex em.zfc.trans (by simp [cons, hDM])]
      refine ⟨u, huD, ?_⟩
      rw [FmOps.inst2, FmOps.sat_rename]
      have hc : (cons u (cons q fun _ => D) ∘ fun k => match k with | 0 => 1 | _ => 0) =
          (fun k => match k with | 0 => q | _ => u) := by funext k; cases k <;> rfl
      rw [hc, sat_fmLeERaw em.zfc.trans (em.zfc.trans _ (stage_mem em ho'M ho').2.1 q hq') (em.zfc.trans D hDM u huD)]
      exact hqu
    obtain ⟨q, hqG, hqd⟩ := hG.meets_def d (fun _ => D) (fun _ => hDM) hd
    dsimp only [d] at hqd
    rw [FmOps.sat_bex em.zfc.trans (by simp [cons, hDM])] at hqd
    rcases hqd with ⟨u, huD, hqu⟩
    obtain ⟨o', ho'M, ho', hq'⟩ := hG.sub q hqG
    rw [FmOps.inst2, FmOps.sat_rename] at hqu
    have hc : (cons u (cons q fun _ => D) ∘ fun k => match k with | 0 => 1 | _ => 0) =
        (fun k => match k with | 0 => q | _ => u) := by funext k; cases k <;> rfl
    rw [hc, sat_fmLeERaw em.zfc.trans (em.zfc.trans _ (stage_mem em ho'M ho').2.1 q hq') (em.zfc.trans D hDM u huD)] at hqu
    have hu1 : u ∈ stageE em o := hDsub huD
    exact ⟨u, ZFSet.mem_sep.mpr ⟨hG.up q hqG u ⟨o, hoM, ho, hu1⟩ hqu, hu1⟩, huD⟩

/-- Clean rank-induction proof of `val G τ = val (G.sep (· ∈ stageE em o)) τ`. -/
theorem val_eq_val_trunc' (em : ElemTransModel.{u}) {G o : ZFSet.{u}}
    (hG : IsClassGeneric em G) (hoM : o ∈ em.M) (ho : o.IsOrdinal) :
    ∀ τ, τ.rank ≤ o.rank → val G τ = val (G.sep (· ∈ stageE em o)) τ := by
  intro τ
  induction τ using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h τ ih =>
    intro hτr
    ext y
    rw [mem_val, mem_val]
    constructor
    · rintro ⟨σ, s, hsG, hmem, rfl⟩
      obtain ⟨o', ho'M, ho', hs'⟩ := hG.sub s hsG
      have hsr : s.rank ≤ o.rank := le_of_lt ((ZFSet.rank_lt_of_mem (by
        rw [ZFSet.mem_sUnion]; exact ⟨{σ, s}, ZFSet.mem_sUnion.mpr ⟨ZFSet.pair σ s, hmem, by simp [ZFSet.pair]⟩, by simp⟩
        : s ∈ ⋃₀ ⋃₀ τ)).trans_le ((ZFSet.rank_sUnion_le _).trans (ZFSet.rank_sUnion_le τ)) |>.trans_le hτr)
      have hs1 : s ∈ stageE em o := mem_stageE_of_rank_le em hoM ho ho'M ho' hs' hsr
      exact ⟨σ, s, ZFSet.mem_sep.mpr ⟨hsG, hs1⟩, hmem,
        (ih σ (pair_fst_rank_lt hmem) (le_of_lt ((pair_fst_rank_lt hmem).trans_le hτr))).symm⟩
    · rintro ⟨σ, s, hsGo, hmem, rfl⟩
      exact ⟨σ, s, (ZFSet.mem_sep.mp hsGo).1, hmem,
        ih σ (pair_fst_rank_lt hmem) (le_of_lt ((pair_fst_rank_lt hmem).trans_le hτr))⟩

/-- `AtomicForcing` instance for the class forcing `classE em`. -/
noncomputable def classAtomicForcing (em : ElemTransModel.{u}) {G : ZFSet.{u}} (hG : IsClassGeneric em G) :
    AtomicForcing em.M where
  P := classE em
  P_sub := fun p ⟨o, hoM, ho, hp⟩ => em.zfc.trans _ (stage_mem em hoM ho).2.1 p hp
  le := leE
  one := ∅
  one_mem := ⟨∅, em.empty_mem, ZFSet.isOrdinal_empty, empty_mem_stageE em em.empty_mem ZFSet.isOrdinal_empty⟩
  refl := fun p _ => leE_refl p
  trans := fun _ _ _ _ _ _ => leE_trans
  le_one := fun p _ => leE_empty p
  G := G
  G_sub := hG.sub
  G_one := hG.one_mem
  G_up := hG.up
  G_compat := hG.compat
  G_meets_def := hG.meets_def
  fMem := fMemClass em
  fEq := fEqClass em
  fMem_mono := fun p hp q hq hqp τ hτ σ hσ hfm => by
    obtain ⟨o1, ho1M, ho1, hτ1, hσ1, hp1, hf1⟩ := hfm
    obtain ⟨o2, ho2M, ho2, hq2⟩ := hq
    let o := ordMax o1 o2
    have hoM : o ∈ em.M := ordMax_mem em ho1M ho2M
    have ho : o.IsOrdinal := ordMax_isOrdinal ho1 ho2
    have h1le : o1 ⊆ o := subset_ordMax_left o1 o2
    have h2le : o2 ⊆ o := subset_ordMax_right o1 o2
    have hτo : τ ∈ stageV em o := (mem_stageV_iff em hoM ho τ).mpr
      ⟨hτ, lt_of_lt_of_le ((mem_stageV_iff em ho1M ho1 τ).mp hτ1).2 ((ord_rank_le_iff_subset ho1 ho).mpr h1le)⟩
    have hσo : σ ∈ stageV em o := (mem_stageV_iff em hoM ho σ).mpr
      ⟨hσ, lt_of_lt_of_le ((mem_stageV_iff em ho1M ho1 σ).mp hσ1).2 ((ord_rank_le_iff_subset ho1 ho).mpr h1le)⟩
    have hpo : p ∈ stageE em o := stageE_mono em ho1M ho1 hoM ho h1le hp1
    have hqo : q ∈ stageE em o := stageE_mono em ho2M ho2 hoM ho h2le hq2
    have hfo := (fMemClass_iff_at em hoM ho hτo hσo hpo).mp ⟨o1, ho1M, ho1, hτ1, hσ1, hp1, hf1⟩
    exact (fMemClass_iff_at em hoM ho hτo hσo hqo).mpr
      (forcesMemSet_mono (isPreorder_stageE em hoM ho) hqo (pair_mem_leE_set.mpr ⟨hqo, hpo, hqp⟩) hfo)
  fEq_mono := fun p hp q hq hqp τ hτ σ hσ hfe => by
    obtain ⟨o1, ho1M, ho1, hτ1, hσ1, hp1, hf1⟩ := hfe
    obtain ⟨o2, ho2M, ho2, hq2⟩ := hq
    let o := ordMax o1 o2
    have hoM : o ∈ em.M := ordMax_mem em ho1M ho2M
    have ho : o.IsOrdinal := ordMax_isOrdinal ho1 ho2
    have h1le : o1 ⊆ o := subset_ordMax_left o1 o2
    have h2le : o2 ⊆ o := subset_ordMax_right o1 o2
    have hτo : τ ∈ stageV em o := (mem_stageV_iff em hoM ho τ).mpr
      ⟨hτ, lt_of_lt_of_le ((mem_stageV_iff em ho1M ho1 τ).mp hτ1).2 ((ord_rank_le_iff_subset ho1 ho).mpr h1le)⟩
    have hσo : σ ∈ stageV em o := (mem_stageV_iff em hoM ho σ).mpr
      ⟨hσ, lt_of_lt_of_le ((mem_stageV_iff em ho1M ho1 σ).mp hσ1).2 ((ord_rank_le_iff_subset ho1 ho).mpr h1le)⟩
    have hpo : p ∈ stageE em o := stageE_mono em ho1M ho1 hoM ho h1le hp1
    have hqo : q ∈ stageE em o := stageE_mono em ho2M ho2 hoM ho h2le hq2
    have hfo := (fEqClass_iff_at em hoM ho hτo hσo hpo).mp ⟨o1, ho1M, ho1, hτ1, hσ1, hp1, hf1⟩
    exact (fEqClass_iff_at em hoM ho hτo hσo hqo).mpr
      (forcesEqSet_mono (isPreorder_stageE em hoM ho) hqo (pair_mem_leE_set.mpr ⟨hqo, hpo, hqp⟩) hfo)
  fMem_dense := fun p hp τ hτ σ hσ hd => by
    obtain ⟨o1, ho1M, ho1, hp1⟩ := hp
    obtain ⟨o2, ho2M, ho2, hτ2⟩ := em.exists_ord_bound hτ
    obtain ⟨o3, ho3M, ho3, hσ3⟩ := em.exists_ord_bound hσ
    let o12 := ordMax o1 o2
    have ho12M : o12 ∈ em.M := ordMax_mem em ho1M ho2M
    have ho12 : o12.IsOrdinal := ordMax_isOrdinal ho1 ho2
    let o := ordMax o12 o3
    have hoM : o ∈ em.M := ordMax_mem em ho12M ho3M
    have ho : o.IsOrdinal := ordMax_isOrdinal ho12 ho3
    have h1le : o1 ⊆ o := (subset_ordMax_left o1 o2).trans (subset_ordMax_left o12 o3)
    have h2le : o2 ⊆ o := (subset_ordMax_right o1 o2).trans (subset_ordMax_left o12 o3)
    have h3le : o3 ⊆ o := subset_ordMax_right o12 o3
    have hpo : p ∈ stageE em o := stageE_mono em ho1M ho1 hoM ho h1le hp1
    have hτo : τ ∈ stageV em o := (mem_stageV_iff em hoM ho τ).mpr
      ⟨hτ, lt_of_lt_of_le ((mem_stageV_iff em ho2M ho2 τ).mp hτ2).2 ((ord_rank_le_iff_subset ho2 ho).mpr h2le)⟩
    have hσo : σ ∈ stageV em o := (mem_stageV_iff em hoM ho σ).mpr
      ⟨hσ, lt_of_lt_of_le ((mem_stageV_iff em ho3M ho3 σ).mp hσ3).2 ((ord_rank_le_iff_subset ho3 ho).mpr h3le)⟩
    refine (fMemClass_iff_at em hoM ho hτo hσo hpo).mpr
      (forcesMemSet_dense (isPreorder_stageE em hoM ho) hpo fun q hqo hqp => ?_)
    obtain ⟨r, hrE, hrq, hfr⟩ := hd q ⟨o, hoM, ho, hqo⟩ (pair_mem_leE_set.mp hqp).2.2
    obtain ⟨o', ho'M, ho', hr'⟩ := hrE
    let om := ordMax o o'
    have homM : om ∈ em.M := ordMax_mem em hoM ho'M
    have hom : om.IsOrdinal := ordMax_isOrdinal ho ho'
    have hole : o ⊆ om := subset_ordMax_left o o'
    have ho'le : o' ⊆ om := subset_ordMax_right o o'
    have hrm : r ∈ stageE em om := stageE_mono em ho'M ho' homM hom ho'le hr'
    have hτm : τ ∈ stageV em om := (mem_stageV_iff em homM hom τ).mpr
      ⟨hτ, lt_of_lt_of_le ((mem_stageV_iff em hoM ho τ).mp hτo).2 ((ord_rank_le_iff_subset ho hom).mpr hole)⟩
    have hσm : σ ∈ stageV em om := (mem_stageV_iff em homM hom σ).mpr
      ⟨hσ, lt_of_lt_of_le ((mem_stageV_iff em hoM ho σ).mp hσo).2 ((ord_rank_le_iff_subset ho hom).mpr hole)⟩
    have hfrm := (fMemClass_iff_at em homM hom hτm hσm hrm).mp hfr
    have hinv := (forcesAtom_stageE_invar em hoM ho homM hom hole (τ, σ)
      (le_of_lt ((mem_stageV_iff em hoM ho τ).mp hτo).2) (le_of_lt ((mem_stageV_iff em hoM ho σ).mp hσo).2) r hrm).1.mp hfrm
    have htr1 : truncE o r ∈ stageE em o := truncE_mem_stageE em hoM ho homM hom hrm
    have htrq : leE (truncE o r) q := (leE_truncE_iff (stageE_dom_subset em hoM ho hqo)).mp hrq
    exact ⟨truncE o r, htr1, pair_mem_leE_set.mpr ⟨htr1, hqo, htrq⟩, hinv⟩
  fEq_dense := fun p hp τ hτ σ hσ hd => by
    obtain ⟨o1, ho1M, ho1, hp1⟩ := hp
    obtain ⟨o2, ho2M, ho2, hτ2⟩ := em.exists_ord_bound hτ
    obtain ⟨o3, ho3M, ho3, hσ3⟩ := em.exists_ord_bound hσ
    let o12 := ordMax o1 o2
    have ho12M : o12 ∈ em.M := ordMax_mem em ho1M ho2M
    have ho12 : o12.IsOrdinal := ordMax_isOrdinal ho1 ho2
    let o := ordMax o12 o3
    have hoM : o ∈ em.M := ordMax_mem em ho12M ho3M
    have ho : o.IsOrdinal := ordMax_isOrdinal ho12 ho3
    have h1le : o1 ⊆ o := (subset_ordMax_left o1 o2).trans (subset_ordMax_left o12 o3)
    have h2le : o2 ⊆ o := (subset_ordMax_right o1 o2).trans (subset_ordMax_left o12 o3)
    have h3le : o3 ⊆ o := subset_ordMax_right o12 o3
    have hpo : p ∈ stageE em o := stageE_mono em ho1M ho1 hoM ho h1le hp1
    have hτo : τ ∈ stageV em o := (mem_stageV_iff em hoM ho τ).mpr
      ⟨hτ, lt_of_lt_of_le ((mem_stageV_iff em ho2M ho2 τ).mp hτ2).2 ((ord_rank_le_iff_subset ho2 ho).mpr h2le)⟩
    have hσo : σ ∈ stageV em o := (mem_stageV_iff em hoM ho σ).mpr
      ⟨hσ, lt_of_lt_of_le ((mem_stageV_iff em ho3M ho3 σ).mp hσ3).2 ((ord_rank_le_iff_subset ho3 ho).mpr h3le)⟩
    refine (fEqClass_iff_at em hoM ho hτo hσo hpo).mpr
      (forcesEqSet_dense (isPreorder_stageE em hoM ho) hpo fun q hqo hqp => ?_)
    obtain ⟨r, hrE, hrq, hfr⟩ := hd q ⟨o, hoM, ho, hqo⟩ (pair_mem_leE_set.mp hqp).2.2
    obtain ⟨o', ho'M, ho', hr'⟩ := hrE
    let om := ordMax o o'
    have homM : om ∈ em.M := ordMax_mem em hoM ho'M
    have hom : om.IsOrdinal := ordMax_isOrdinal ho ho'
    have hole : o ⊆ om := subset_ordMax_left o o'
    have ho'le : o' ⊆ om := subset_ordMax_right o o'
    have hrm : r ∈ stageE em om := stageE_mono em ho'M ho' homM hom ho'le hr'
    have hτm : τ ∈ stageV em om := (mem_stageV_iff em homM hom τ).mpr
      ⟨hτ, lt_of_lt_of_le ((mem_stageV_iff em hoM ho τ).mp hτo).2 ((ord_rank_le_iff_subset ho hom).mpr hole)⟩
    have hσm : σ ∈ stageV em om := (mem_stageV_iff em homM hom σ).mpr
      ⟨hσ, lt_of_lt_of_le ((mem_stageV_iff em hoM ho σ).mp hσo).2 ((ord_rank_le_iff_subset ho hom).mpr hole)⟩
    have hfrm := (fEqClass_iff_at em homM hom hτm hσm hrm).mp hfr
    have hinv := (forcesAtom_stageE_invar em hoM ho homM hom hole (τ, σ)
      (le_of_lt ((mem_stageV_iff em hoM ho τ).mp hτo).2) (le_of_lt ((mem_stageV_iff em hoM ho σ).mp hσo).2) r hrm).2.mp hfrm
    have htr1 : truncE o r ∈ stageE em o := truncE_mem_stageE em hoM ho homM hom hrm
    have htrq : leE (truncE o r) q := (leE_truncE_iff (stageE_dom_subset em hoM ho hqo)).mp hrq
    exact ⟨truncE o r, htr1, pair_mem_leE_set.mpr ⟨htr1, hqo, htrq⟩, hinv⟩
  atomic_mem_truth := fun τ hτ σ hσ => by
    obtain ⟨o1, ho1M, ho1, hτ1⟩ := em.exists_ord_bound hτ
    obtain ⟨o2, ho2M, ho2, hσ2⟩ := em.exists_ord_bound hσ
    let o := ordMax o1 o2
    have hoM : o ∈ em.M := ordMax_mem em ho1M ho2M
    have ho : o.IsOrdinal := ordMax_isOrdinal ho1 ho2
    have h1le : o1 ⊆ o := subset_ordMax_left o1 o2
    have h2le : o2 ⊆ o := subset_ordMax_right o1 o2
    have hτo : τ ∈ stageV em o := (mem_stageV_iff em hoM ho τ).mpr
      ⟨hτ, lt_of_lt_of_le ((mem_stageV_iff em ho1M ho1 τ).mp hτ1).2 ((ord_rank_le_iff_subset ho1 ho).mpr h1le)⟩
    have hσo : σ ∈ stageV em o := (mem_stageV_iff em hoM ho σ).mpr
      ⟨hσ, lt_of_lt_of_le ((mem_stageV_iff em ho2M ho2 σ).mp hσ2).2 ((ord_rank_le_iff_subset ho2 ho).mpr h2le)⟩
    have hτr := le_of_lt ((mem_stageV_iff em hoM ho τ).mp hτo).2
    have hσr := le_of_lt ((mem_stageV_iff em hoM ho σ).mp hσo).2
    rw [val_eq_val_trunc' em hG hoM ho τ hτr, val_eq_val_trunc' em hG hoM ho σ hσr,
      (setForcing_atomic_truth em (stage_mem em hoM ho).2.1 (leE_set_mem em (stage_mem em hoM ho).2.1)
        (isPreorder_stageE em hoM ho) (isSetGeneric_trunc em hG hoM ho) (τ, σ) hτ hσ).1]
    constructor
    · rintro ⟨p, hpGo, hfm⟩
      obtain ⟨hpG, hpE⟩ := ZFSet.mem_sep.mp hpGo
      exact ⟨p, hpG, (fMemClass_iff_at em hoM ho hτo hσo hpE).mpr hfm⟩
    · rintro ⟨p, hpG, hfm⟩
      obtain ⟨o', ho'M, ho', hp'⟩ := hG.sub p hpG
      let om := ordMax o o'
      have homM : om ∈ em.M := ordMax_mem em hoM ho'M
      have hom : om.IsOrdinal := ordMax_isOrdinal ho ho'
      have hole : o ⊆ om := subset_ordMax_left o o'
      have ho'le : o' ⊆ om := subset_ordMax_right o o'
      have hpm : p ∈ stageE em om := stageE_mono em ho'M ho' homM hom ho'le hp'
      have hτm : τ ∈ stageV em om := (mem_stageV_iff em homM hom τ).mpr
        ⟨hτ, lt_of_lt_of_le ((mem_stageV_iff em hoM ho τ).mp hτo).2 ((ord_rank_le_iff_subset ho hom).mpr hole)⟩
      have hσm : σ ∈ stageV em om := (mem_stageV_iff em homM hom σ).mpr
        ⟨hσ, lt_of_lt_of_le ((mem_stageV_iff em hoM ho σ).mp hσo).2 ((ord_rank_le_iff_subset ho hom).mpr hole)⟩
      have hfm_m := (fMemClass_iff_at em homM hom hτm hσm hpm).mp hfm
      have htr1 : truncE o p ∈ stageE em o := truncE_mem_stageE em hoM ho homM hom hpm
      have htrG : truncE o p ∈ G := hG.up p hpG (truncE o p) ⟨o, hoM, ho, htr1⟩ (leE_truncE_self o p)
      exact ⟨truncE o p, ZFSet.mem_sep.mpr ⟨htrG, htr1⟩,
        (forcesAtom_stageE_invar em hoM ho homM hom hole (τ, σ) hτr hσr p hpm).1.mp hfm_m⟩
  atomic_eq_truth := fun τ hτ σ hσ => by
    obtain ⟨o1, ho1M, ho1, hτ1⟩ := em.exists_ord_bound hτ
    obtain ⟨o2, ho2M, ho2, hσ2⟩ := em.exists_ord_bound hσ
    let o := ordMax o1 o2
    have hoM : o ∈ em.M := ordMax_mem em ho1M ho2M
    have ho : o.IsOrdinal := ordMax_isOrdinal ho1 ho2
    have h1le : o1 ⊆ o := subset_ordMax_left o1 o2
    have h2le : o2 ⊆ o := subset_ordMax_right o1 o2
    have hτo : τ ∈ stageV em o := (mem_stageV_iff em hoM ho τ).mpr
      ⟨hτ, lt_of_lt_of_le ((mem_stageV_iff em ho1M ho1 τ).mp hτ1).2 ((ord_rank_le_iff_subset ho1 ho).mpr h1le)⟩
    have hσo : σ ∈ stageV em o := (mem_stageV_iff em hoM ho σ).mpr
      ⟨hσ, lt_of_lt_of_le ((mem_stageV_iff em ho2M ho2 σ).mp hσ2).2 ((ord_rank_le_iff_subset ho2 ho).mpr h2le)⟩
    have hτr := le_of_lt ((mem_stageV_iff em hoM ho τ).mp hτo).2
    have hσr := le_of_lt ((mem_stageV_iff em hoM ho σ).mp hσo).2
    rw [val_eq_val_trunc' em hG hoM ho τ hτr, val_eq_val_trunc' em hG hoM ho σ hσr,
      (setForcing_atomic_truth em (stage_mem em hoM ho).2.1 (leE_set_mem em (stage_mem em hoM ho).2.1)
        (isPreorder_stageE em hoM ho) (isSetGeneric_trunc em hG hoM ho) (τ, σ) hτ hσ).2]
    constructor
    · rintro ⟨p, hpGo, hfe⟩
      obtain ⟨hpG, hpE⟩ := ZFSet.mem_sep.mp hpGo
      exact ⟨p, hpG, (fEqClass_iff_at em hoM ho hτo hσo hpE).mpr hfe⟩
    · rintro ⟨p, hpG, hfe⟩
      obtain ⟨o', ho'M, ho', hp'⟩ := hG.sub p hpG
      let om := ordMax o o'
      have homM : om ∈ em.M := ordMax_mem em hoM ho'M
      have hom : om.IsOrdinal := ordMax_isOrdinal ho ho'
      have hole : o ⊆ om := subset_ordMax_left o o'
      have ho'le : o' ⊆ om := subset_ordMax_right o o'
      have hpm : p ∈ stageE em om := stageE_mono em ho'M ho' homM hom ho'le hp'
      have hτm : τ ∈ stageV em om := (mem_stageV_iff em homM hom τ).mpr
        ⟨hτ, lt_of_lt_of_le ((mem_stageV_iff em hoM ho τ).mp hτo).2 ((ord_rank_le_iff_subset ho hom).mpr hole)⟩
      have hσm : σ ∈ stageV em om := (mem_stageV_iff em homM hom σ).mpr
        ⟨hσ, lt_of_lt_of_le ((mem_stageV_iff em hoM ho σ).mp hσo).2 ((ord_rank_le_iff_subset ho hom).mpr hole)⟩
      have hfe_m := (fEqClass_iff_at em homM hom hτm hσm hpm).mp hfe
      have htr1 : truncE o p ∈ stageE em o := truncE_mem_stageE em hoM ho homM hom hpm
      have htrG : truncE o p ∈ G := hG.up p hpG (truncE o p) ⟨o, hoM, ho, htr1⟩ (leE_truncE_self o p)
      exact ⟨truncE o p, ZFSet.mem_sep.mpr ⟨htrG, htr1⟩,
        (forcesAtom_stageE_invar em hoM ho homM hom hole (τ, σ) hτr hσr p hpm).2.mp hfe_m⟩
  params := fun k => match k with | 0 => omegaZF | _ => twoZF
  params_mem := fun k => by cases k with | zero => exact em.zfc.infinity | succ _ => exact twoZF_mem em
  fmP := fmInClassE
  fmLe := fmLeClassE
  fmFMem := fmFMemClass
  fmFEq := fmFEqClass
  sat_fmP := fun p hp => sat_fmInClassE em hp
  sat_fmLe := fun q hq p hp => sat_fmLeClassE em hq hp
  sat_fmFMem := fun p hp τ hτ σ hσ => sat_fmFMemClass em hp hτ hσ
  sat_fmFEq := fun p hp τ hτ σ hσ => sat_fmFEqClass em hp hτ hσ

/-! ### Master Closure Lemma (proved in `Set.univ` using `Cardinal.isRegular_succ`, transferred to `em.M`) -/

/-- `q ∈ 𝔼_{≥β}`: `q ∈ classE` and `∀ ξ ∈ β, ∀ a, pair ξ a ∈ q → a = ∅`. -/
def fmInTail (qIdx βIdx ωIdx twoIdx : ℕ) : Fm :=
  .and (FmOps.inst3 qIdx ωIdx twoIdx fmInClassE)
    (FmOps.ball βIdx (.all (FmOps.imp (FmOps.inst3 (qIdx + 2) 1 0 FmOps.fmApp) (FmOps.inst1 0 FmOps.fmIsEmpty))))

/-- `sat_fmStageAt` in `Set.univ`. -/
theorem sat_fmStageAt_univ {o V E : ZFSet.{u}} :
    Sat Set.univ fmStageAt (fun k => match k with | 0 => o | 1 => V | 2 => E | 3 => omegaZF | _ => twoZF) ↔
      o.IsOrdinal ∧ V = stageV_u o.rank ∧ E = stageE_u o.rank := by
  dsimp only [fmStageAt]
  simp only [Sat, FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOrd trans_univ trivial, Function.comp]
  refine and_congr_right fun ho => ?_
  simp only [FmOps.sat_ex]
  constructor
  · rintro ⟨s, _, FV, _, FE, _, FL, _, FA, _, hs_eq, hst, hVapp, hEapp⟩
    rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsSucc trans_univ trivial trivial] at hs_eq
    simp only [Function.comp, cons] at hs_eq
    rw [FmOps.sat_rename] at hst
    have hc : (cons FA (cons FL (cons FE (cons FV (cons s fun k => match k with | 0 => o | 1 => V | 2 => E | 3 => omegaZF | _ => twoZF)))) ∘
        fun k => match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | 5 => 8 | _ => 9) =
        (fun k => match k with | 0 => FV | 1 => FE | 2 => FL | 3 => FA | 4 => s | 5 => omegaZF | _ => twoZF) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc, sat_fmStageSeq trans_univ trivial trivial trivial trivial trivial trivial] at hst
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp trans_univ trivial] at hVapp
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp trans_univ trivial] at hEapp
    simp only [Function.comp, cons] at hVapp hEapp
    have hs_ord : s = (o.rank + 1).toZFSet := by rw [Ordinal.toZFSet_add_one, ho.toZFSet_rank_eq]; exact hs_eq
    have ho_in : o ∈ (o.rank + 1).toZFSet := by
      rw [← ho.toZFSet_rank_eq, Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.rank_toZFSet, ← Order.succ_eq_add_one]
      exact Order.lt_succ o.rank
    have hsu := isStageSeq_univ (o.rank + 1)
    obtain ⟨eV, eE, _, _⟩ := isStageSeq_unique trans_univ trivial trivial trivial trivial trivial trivial trivial trivial (hs_ord ▸ hst) hsu o ho_in ho_in
    exact ⟨eV V (stageV_u o.rank) hVapp (ZFSet.mem_range.mpr ⟨⟨o, ho_in⟩, rfl⟩),
      eE E (stageE_u o.rank) hEapp (ZFSet.mem_range.mpr ⟨⟨o, ho_in⟩, rfl⟩)⟩
  · rintro ⟨rfl, rfl⟩
    let s := o.rank + 1
    have ho_in : o ∈ s.toZFSet := by
      rw [← ho.toZFSet_rank_eq, Ordinal.toZFSet_mem_toZFSet_iff]
      dsimp only [s]; rw [← Order.succ_eq_add_one]; exact Order.lt_succ o.rank
    refine ⟨s.toZFSet, trivial,
      ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageV_u ξ.1.rank), trivial,
      ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageE_u ξ.1.rank), trivial,
      ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageL_u ξ.1.rank), trivial,
      ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageA_u ξ.1.rank), trivial, ?_, ?_, ?_, ?_⟩
    · rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsSucc trans_univ trivial trivial]
      simp only [Function.comp, cons, s, Ordinal.toZFSet_add_one, ho.toZFSet_rank_eq]
    · rw [FmOps.sat_rename]
      have hc : (cons (ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageA_u ξ.1.rank))
          (cons (ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageL_u ξ.1.rank))
            (cons (ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageE_u ξ.1.rank))
              (cons (ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageV_u ξ.1.rank))
                (cons s.toZFSet fun k => match k with | 0 => o | 1 => stageV_u o.rank | 2 => stageE_u o.rank | 3 => omegaZF | _ => twoZF)))) ∘
          fun k => match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | 5 => 8 | _ => 9) =
          (fun k => match k with
            | 0 => ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageV_u ξ.1.rank)
            | 1 => ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageE_u ξ.1.rank)
            | 2 => ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageL_u ξ.1.rank)
            | 3 => ZFSet.range fun ξ : s.toZFSet => ZFSet.pair ξ.1 (stageA_u ξ.1.rank)
            | 4 => s.toZFSet
            | 5 => omegaZF
            | _ => twoZF) := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
      rw [hc, sat_fmStageSeq trans_univ trivial trivial trivial trivial trivial trivial]
      exact isStageSeq_univ s
    · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp trans_univ trivial]
      exact ZFSet.mem_range.mpr ⟨⟨o, ho_in⟩, rfl⟩
    · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp trans_univ trivial]
      exact ZFSet.mem_range.mpr ⟨⟨o, ho_in⟩, rfl⟩

theorem sat_fmInClassE_univ {p : ZFSet.{u}} :
    Sat Set.univ fmInClassE (cons p (fun k => match k with | 0 => omegaZF | _ => twoZF)) ↔
      ∃ o : Ordinal.{u}, p ∈ stageE_u o := by
  dsimp only [fmInClassE]
  simp only [FmOps.sat_ex]
  constructor
  · rintro ⟨o, _, V, _, E, _, hst, hpE⟩
    rw [FmOps.inst5, FmOps.sat_rename] at hst
    have hc : (cons E (cons V (cons o (cons p fun k => match k with | 0 => omegaZF | _ => twoZF))) ∘
        fun k => match k with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 4 | _ => 5) =
        (fun k => match k with | 0 => o | 1 => V | 2 => E | 3 => omegaZF | _ => twoZF) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc, sat_fmStageAt_univ] at hst
    exact ⟨o.rank, hst.2.2 ▸ hpE⟩
  · rintro ⟨o, hpE⟩
    refine ⟨o.toZFSet, trivial, stageV_u o, trivial, stageE_u o, trivial, ?_, hpE⟩
    rw [FmOps.inst5, FmOps.sat_rename]
    have hc : (cons (stageE_u o) (cons (stageV_u o) (cons o.toZFSet (cons p fun k => match k with | 0 => omegaZF | _ => twoZF))) ∘
        fun k => match k with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 4 | _ => 5) =
        (fun k => match k with | 0 => o.toZFSet | 1 => stageV_u o | 2 => stageE_u o | 3 => omegaZF | _ => twoZF) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc, sat_fmStageAt_univ, Ordinal.rank_toZFSet]
    exact ⟨ZFSet.isOrdinal_toZFSet o, rfl, rfl⟩

/-- Master Closure Lemma in `em.M` (transferred from `Set.univ`!):
For ANY formula `φR` (var 0 = `s`, var 1 = `q`, vars `2..` = `v_rest`), any ordinal `β ∈ em.M`,
any `S ⊆ prod (stageV em β) (stageE em β)` in `em.M`, if `φR` is downward-closed in `q ∈ tailE em β`,
then for every `q0 ∈ tailE em β`, there exists `q* ∈ tailE em β` with `leE q* q0` deciding every `s ∈ S`! -/
theorem master_closure_lemma (em : ElemTransModel.{u}) (φR : Fm)
    {β S q0 : ZFSet.{u}} {v_rest : ℕ → ZFSet.{u}}
    (hβM : β ∈ em.M) (hβ : β.IsOrdinal) (hSM : S ∈ em.M)
    (hSsub : S ⊆ ZFSet.prod (stageV em β) (stageE em β))
    (hq0E : q0 ∈ classE em) (hq0_tail : ∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ q0 → a = ∅)
    (hvM : ∀ n, v_rest n ∈ em.M)
    (hmono : ∀ s ∈ S, ∀ q1 ∈ classE em, (∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ q1 → a = ∅) →
      ∀ q2 ∈ classE em, (∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ q2 → a = ∅) →
      leE q2 q1 → Sat em.M φR (cons s (cons q1 v_rest)) → Sat em.M φR (cons s (cons q2 v_rest))) :
    ∃ qstar ∈ classE em, (∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ qstar → a = ∅) ∧ leE qstar q0 ∧
      ∀ s ∈ S, Sat em.M φR (cons s (cons qstar v_rest)) ∨
        ∀ q' ∈ classE em, (∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ q' → a = ∅) → leE q' qstar →
          ¬ Sat em.M φR (cons s (cons q' v_rest)) := by
  -- Construct the exact closed-over-params formula `qMaster` with parameter vector:
  -- `w := cons β (cons (stageV em β) (cons (stageE em β) (cons S (cons q0 (cons omegaZF (cons twoZF v_rest))))))`
  -- Indices in `w`:
  --   0 = β, 1 = Vβ, 2 = Eβ, 3 = S, 4 = q0, 5 = ω, 6 = two, n + 7 = v_rest n!
  let tailAt (qIdx off : ℕ) : Fm := fmInTail qIdx off (off + 5) (off + 6)
  let shiftR (sIdx qIdx off : ℕ) : Fm :=
    FmOps.rename (fun k => match k with | 0 => sIdx | 1 => qIdx | n + 2 => n + off + 7) φR
  let fmPrem : Fm :=
    .and (FmOps.inst1 5 FmOps.fmIsOmega)
      (.and (FmOps.inst1 6 fmIsTwo)
        (.and (FmOps.inst5 0 1 2 5 6 fmStageAt)
          (.and (FmOps.ball 3 (FmOps.bex 2 (FmOps.bex 4 (FmOps.inst3 2 1 0 FmOps.fmIsOPair))))
            (.and (tailAt 4 0)
              (FmOps.ball 3 (.all (.all (FmOps.imp
                (.and (tailAt 1 3) (.and (tailAt 0 3) (.and (FmOps.inst2 0 1 fmLeERaw) (shiftR 2 1 3))))
                (shiftR 2 0 3)))))))))
  let fmConc : Fm :=
    FmOps.ex (.and (tailAt 0 1) (.and (FmOps.inst2 0 5 fmLeERaw)
      (FmOps.ball 4 (FmOps.or (shiftR 0 1 2)
        (.all (FmOps.imp (.and (tailAt 0 3) (FmOps.inst2 0 2 fmLeERaw)) (.neg (shiftR 1 0 3))))))))
  let qMaster : Fm := FmOps.imp fmPrem fmConc
  -- Helper: unpack `tailAt` in any transitive model `M`!
  have hsat_tail_univ : ∀ (q β_u : ZFSet.{u}) (env : ℕ → ZFSet.{u}) (qIdx off : ℕ),
      env qIdx = q → env off = β_u → env (off + 5) = omegaZF → env (off + 6) = twoZF →
      (Sat Set.univ (tailAt qIdx off) env ↔
        (∃ o : Ordinal.{u}, q ∈ stageE_u o) ∧ ∀ ξ ∈ β_u, ∀ a, ZFSet.pair ξ a ∈ q → a = ∅) := by
    intro q β_u env qIdx off hq hβe hωe h2e
    dsimp only [tailAt, fmInTail]
    simp only [Sat]
    refine and_congr ?_ ?_
    · rw [FmOps.inst3, FmOps.sat_rename]
      have hc : (env ∘ fun k => match k with | 0 => qIdx | 1 => off + 5 | _ => off + 6) =
          cons q (fun k => match k with | 0 => omegaZF | _ => twoZF) := by
        funext k; cases k with | zero => exact hq | succ k => cases k with | zero => exact hωe | succ _ => exact h2e
      rw [hc, sat_fmInClassE_univ]
    · rw [FmOps.sat_ball trans_univ trivial, hβe]
      refine forall₂_congr fun ξ hξ => ?_
      simp only [Sat]
      refine forall_congr' fun a => ?_
      simp only [Set.mem_univ, forall_true_left, FmOps.sat_imp, FmOps.inst3, FmOps.inst1, FmOps.sat_rename,
        FmOps.sat_fmApp trans_univ trivial, FmOps.sat_fmIsEmpty trans_univ trivial]
      simp [Function.comp, cons, hq]
  -- Prove `qMaster` in `Set.univ`!
  have huniv : ∀ w : ℕ → ZFSet.{u}, Sat Set.univ qMaster w := by
    intro w
    dsimp only [qMaster]
    rw [FmOps.sat_imp]
    intro hprem
    dsimp only [fmPrem] at hprem
    rcases hprem with ⟨hω, h2, hst, hSsub_u, hq0_u, hmono_u⟩
    rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOmega trans_univ trivial] at hω
    rw [FmOps.inst1, FmOps.sat_rename, sat_fmIsTwo trans_univ trivial trivial trivial] at h2
    simp only [Function.comp] at hω h2
    rw [FmOps.inst5, FmOps.sat_rename] at hst
    have hcst : (w ∘ fun k => match k with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | _ => 6) =
        (fun k => match k with | 0 => w 0 | 1 => w 1 | 2 => w 2 | 3 => omegaZF | _ => twoZF) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => exact hω | succ _ => exact h2
    rw [hcst, sat_fmStageAt_univ] at hst
    obtain ⟨hβu_ord, hV_eq, hE_eq⟩ := hst
    let βo : Ordinal.{u} := (w 0).rank
    have hβ_eq : w 0 = βo.toZFSet := hβu_ord.toZFSet_rank_eq.symm
    have hSsub' : w 3 ⊆ ZFSet.prod (stageV_u βo) (stageE_u βo) := by
      rw [FmOps.sat_ball trans_univ trivial] at hSsub_u
      intro z hz
      have h := hSsub_u z hz
      rw [FmOps.sat_bex trans_univ trivial] at h; rcases h with ⟨a, ha, h⟩
      rw [FmOps.sat_bex trans_univ trivial] at h; rcases h with ⟨b, hb, h⟩
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair trans_univ trivial] at h
      simp only [Function.comp, cons] at ha hb h
      rw [hV_eq] at ha; rw [hE_eq] at hb
      exact ZFSet.mem_prod.mpr ⟨a, ha, b, hb, h⟩
    have hq0_spec := (hsat_tail_univ (w 4) (w 0) w 4 0 rfl rfl hω h2).mp hq0_u
    have hmono' : ∀ s ∈ w 3, ∀ q1, ((∃ o : Ordinal.{u}, q1 ∈ stageE_u o) ∧ ∀ ξ ∈ w 0, ∀ a, ZFSet.pair ξ a ∈ q1 → a = ∅) →
        ∀ q2, ((∃ o : Ordinal.{u}, q2 ∈ stageE_u o) ∧ ∀ ξ ∈ w 0, ∀ a, ZFSet.pair ξ a ∈ q2 → a = ∅) →
        leE q2 q1 → Sat Set.univ φR (cons s (cons q1 (fun n => w (n + 7)))) →
        Sat Set.univ φR (cons s (cons q2 (fun n => w (n + 7)))) := by
      rw [FmOps.sat_ball trans_univ trivial] at hmono_u
      intro s hs q1 hq1 q2 hq2 hle hs1
      have h := hmono_u s hs q1 trivial q2 trivial
      rw [FmOps.sat_imp] at h
      have ht1 := (hsat_tail_univ q1 (w 0) (cons q2 (cons q1 (cons s w))) 1 3 rfl rfl hω h2).mpr hq1
      have ht2 := (hsat_tail_univ q2 (w 0) (cons q2 (cons q1 (cons s w))) 0 3 rfl rfl hω h2).mpr hq2
      have hle_s : Sat Set.univ (FmOps.inst2 0 1 fmLeERaw) (cons q2 (cons q1 (cons s w))) := by
        rw [FmOps.inst2, FmOps.sat_rename]
        have hc : (cons q2 (cons q1 (cons s w)) ∘ fun k => match k with | 0 => 0 | _ => 1) =
            (fun k => match k with | 0 => q2 | _ => q1) := by funext k; cases k <;> rfl
        rw [hc, sat_fmLeERaw trans_univ trivial trivial]; exact hle
      have hc1 : (cons q2 (cons q1 (cons s w)) ∘ fun k => match k with | 0 => 2 | 1 => 1 | n + 2 => n + 3 + 7) =
          cons s (cons q1 (fun n => w (n + 7))) := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ n => rfl
      have hc2 : (cons q2 (cons q1 (cons s w)) ∘ fun k => match k with | 0 => 2 | 1 => 0 | n + 2 => n + 3 + 7) =
          cons s (cons q2 (fun n => w (n + 7))) := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ n => rfl
      have hres := h ⟨ht1, ht2, hle_s, by dsimp only [shiftR]; rw [FmOps.sat_rename, hc1]; exact hs1⟩
      dsimp only [shiftR] at hres; rw [FmOps.sat_rename, hc2] at hres; exact hres
    -- Now run the `θ < c_β.ord` transfinite recursion in `Set.univ`!
    let Yβ := omegaZF ∪ stageE_u βo ∪ stageV_u βo
    let cβ := Order.succ (Cardinal.mk (Shrink.{u} Yβ))
    have hcβ_reg : cβ.IsRegular := stageL_u_card_regular βo
    have hY_inf : Cardinal.aleph0 ≤ Cardinal.mk (Shrink.{u} Yβ) := by
      have hle : Cardinal.mk (Shrink.{u} omegaZF) ≤ Cardinal.mk (Shrink.{u} Yβ) := by
        refine Cardinal.mk_le_of_injective (f := fun x => equivShrink Yβ ⟨((equivShrink omegaZF).symm x).1, by
          simp [Yβ, ((equivShrink omegaZF).symm x).2]⟩) ?_
        intro a b hab
        have h1 : ((equivShrink omegaZF).symm a).1 = ((equivShrink omegaZF).symm b).1 :=
          congrArg (Subtype.val : Yβ → ZFSet.{u}) ((equivShrink Yβ).injective hab)
        exact (equivShrink omegaZF).symm.injective (Subtype.ext h1)
      have hinf : Infinite (Shrink.{u} omegaZF) :=
        Infinite.of_injective (fun n : ℕ => equivShrink omegaZF
          ⟨(n : Ordinal.{u}).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)⟩) fun m n hmn => by
            exact_mod_cast Ordinal.toZFSet_injective (congrArg Subtype.val ((equivShrink omegaZF).injective hmn))
      exact (Cardinal.aleph0_le_mk (Shrink.{u} omegaZF)).trans hle
    -- Cardinality of `S = w 3` is `≤ #Yβ < cβ`:
    have hS_lt : Cardinal.mk (Shrink.{u} (w 3)) < cβ := by
      have hle_prod : Cardinal.mk (Shrink.{u} (w 3)) ≤ Cardinal.mk (Shrink.{u} Yβ × Shrink.{u} Yβ) := by
        let f : Shrink.{u} (w 3) → Shrink.{u} Yβ × Shrink.{u} Yβ := fun x =>
          let z := ((equivShrink (w 3)).symm x).1
          have hz := hSsub' ((equivShrink (w 3)).symm x).2
          let a := Classical.choose (ZFSet.mem_prod.mp hz)
          let ha := Classical.choose_spec (ZFSet.mem_prod.mp hz)
          let b := Classical.choose ha.2
          let hb := Classical.choose_spec ha.2
          (equivShrink Yβ ⟨a, ZFSet.mem_union.mpr (Or.inr ha.1)⟩,
           equivShrink Yβ ⟨b, ZFSet.mem_union.mpr (Or.inl (ZFSet.mem_union.mpr (Or.inr hb.1)))⟩)
        refine Cardinal.mk_le_of_injective (f := f) ?_
        intro x1 x2 heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        have ea := congrArg (Subtype.val : Yβ → ZFSet.{u}) ((equivShrink Yβ).injective h1)
        have eb := congrArg (Subtype.val : Yβ → ZFSet.{u}) ((equivShrink Yβ).injective h2)
        dsimp only at ea eb
        have hz1 := (Classical.choose_spec (Classical.choose_spec (ZFSet.mem_prod.mp (hSsub' ((equivShrink (w 3)).symm x1).2))).2).2
        have hz2 := (Classical.choose_spec (Classical.choose_spec (ZFSet.mem_prod.mp (hSsub' ((equivShrink (w 3)).symm x2).2))).2).2
        exact (equivShrink (w 3)).symm.injective (Subtype.ext (hz1.trans ((congrArg₂ ZFSet.pair ea eb).trans hz2.symm)))
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self hY_inf] at hle_prod
      exact Order.lt_succ_iff.mpr hle_prod
    -- Well-order `Shrink (w 3)` in order type `θ < cβ.ord`:
    let rS : Shrink.{u} (w 3) → Shrink.{u} (w 3) → Prop := WellOrderingRel
    let θ : Ordinal.{u} := Ordinal.type rS
    let eS := Ordinal.enum rS
    have hθ_lt : θ < cβ.ord := by
      rw [Cardinal.lt_ord]
      have hcard : θ.card = Cardinal.mk (Shrink.{u} (w 3)) := Ordinal.card_type rS
      rw [hcard]; exact hS_lt
    -- Helper: limit lower bound of any decreasing sequence of length `< cβ.ord` in `tail_u βo`:
    let IsTail (q : ZFSet.{u}) : Prop :=
      (∃ o : Ordinal.{u}, q ∈ stageE_u o) ∧ ∀ ξ ∈ w 0, ∀ a, ZFSet.pair ξ a ∈ q → a = ∅
    have htail_lim : ∀ (η : Ordinal.{u}) (hη : η < cβ.ord) (seq : Set.Iio η → ZFSet.{u}),
        (∀ i, IsTail (seq i)) → (∀ i j : Set.Iio η, i.1 ≤ j.1 → leE (seq j) (seq i)) →
        ∃ qLim, IsTail qLim ∧ ∀ i : Set.Iio η, leE qLim (seq i) := by
      intro η hη seq hTseq hdec
      by_cases hη0 : η = 0
      · subst hη0; exact ⟨w 4, hq0_spec, fun i => (not_lt_zero' (Set.mem_Iio.mp i.2)).elim⟩
      have h0η : 0 < η := pos_iff_ne_zero.mpr hη0
      haveI : Nonempty (Set.Iio η) := ⟨⟨0, h0η⟩⟩
      obtain ⟨αη, rη, _, hη_eq⟩ := exists_type_eq η
      let eη : Set.Iio η ≃ αη := hη_eq ▸ (Ordinal.enum rη).toEquiv
      haveI : Nonempty αη := ⟨eη ⟨0, h0η⟩⟩
      haveI : Small.{u} (Set.Iio η) := ⟨αη, ⟨eη⟩⟩
      -- For each `i`, get its domain ordinal `δ_i`
      have hdom_ex : ∀ i : Set.Iio η, ∃ δ : Ordinal.{u}, FmOps.IsFuncOn δ.toZFSet (seq i) ∧
          ∀ ξ ∈ δ.toZFSet, ∀ a, ZFSet.pair ξ a ∈ seq i → a ∈ stageA_u ξ.rank := fun i => by
        obtain ⟨⟨o, ho⟩, _⟩ := hTseq i
        obtain ⟨δ, hδ, hfunc, hval⟩ := mem_stageE_u.mp ho
        have hδord : δ.IsOrdinal := by rcases hδ with h | rfl; exact (ZFSet.isOrdinal_toZFSet o).mem h; exact ZFSet.isOrdinal_toZFSet o
        exact ⟨δ.rank, hδord.toZFSet_rank_eq.symm ▸ hfunc, hδord.toZFSet_rank_eq.symm ▸ hval⟩
      let δf : Set.Iio η → Ordinal.{u} := fun i => Classical.choose (hdom_ex i)
      let γ : Ordinal.{u} := ⨆ i : Set.Iio η, δf i
      -- For each `ξ ∈ γ.toZFSet`: if `ξ ∈ w 0`, value is `∅`; else coordinatewise union of `seq i (ξ)`!
      let coordVal (ξ : ZFSet.{u}) : ZFSet.{u} :=
        open Classical in
        if ξ ∈ w 0 then ∅
        else ⋃₀ (ZFSet.range fun i : Set.Iio η =>
          if h : ∃ a, ZFSet.pair ξ a ∈ seq i then Classical.choose h else ∅)
      let qLim : ZFSet.{u} := ZFSet.range fun ξ : γ.toZFSet => ZFSet.pair ξ.1 (coordVal ξ.1)
      -- Prove `coordVal ξ ∈ stageA_u ξ.rank` for all `ξ ∈ γ.toZFSet`!
      have hcoord_A : ∀ ξ ∈ γ.toZFSet, coordVal ξ ∈ stageA_u ξ.rank := by
        intro ξ hξγ
        dsimp only [coordVal]
        split_ifs with hξ0
        · exact empty_mem_stageA_u ξ.rank
        · have hξord : ξ.IsOrdinal := (ZFSet.isOrdinal_toZFSet γ).mem hξγ
          have hβleξ : βo ≤ ξ.rank := by
            rw [hβ_eq] at hξ0
            have hnot : ¬ ξ.rank < βo := fun hlt =>
              hξ0 (hξord.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
            exact le_of_not_gt hnot
          let cξ := Order.succ (Cardinal.mk (Shrink.{u} ((omegaZF ∪ stageE_u ξ.rank ∪ stageV_u ξ.rank : ZFSet.{u}))))
          have hcξ_reg : cξ.IsRegular := stageL_u_card_regular ξ.rank
          have hcβ_le_cξ : cβ ≤ cξ := by
            have := stageL_u_mono hβleξ
            rw [stageL_u_eq, stageL_u_eq, Ordinal.toZFSet_subset_toZFSet_iff] at this
            exact Cardinal.ord_le_ord.mp this
          -- For each `i : Set.Iio η`, `val_i := if h : ∃ a, pair ξ a ∈ seq i then choose h else ∅` is in `stageA_u ξ.rank`
          let valI : Set.Iio η → ZFSet.{u} := fun i =>
            open Classical in
            if h : ∃ a, ZFSet.pair ξ a ∈ seq i then Classical.choose h else ∅
          have hvalI_A : ∀ i, valI i ∈ stageA_u ξ.rank := fun i => by
            dsimp only [valI]; split_ifs with h
            · have hsp := Classical.choose_spec h
              have hspec := Classical.choose_spec (hdom_ex i)
              obtain ⟨ξ', hξ', a', he⟩ := hspec.1.1 _ hsp
              obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
              exact hspec.2 ξ hξ' _ hsp
            · exact empty_mem_stageA_u ξ.rank
          have hvalI_dom : ∀ i, ∃ di : Ordinal.{u}, di < cξ.ord ∧ ZFSet.IsFunc di.toZFSet twoZF (valI i) := fun i => by
            obtain ⟨d, hdL, hfd⟩ := (mem_stageA_u hξord).mp (hvalI_A i)
            rw [stageL_u_eq] at hdL
            obtain ⟨di, hdi, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hdL
            exact ⟨di, hdi, hfd⟩
          let dI : Set.Iio η → Ordinal.{u} := fun i => Classical.choose (hvalI_dom i)
          -- By `Cardinal.iSup_lt_ord_of_isRegular`, `dSup := ⨆ i, dI i < cξ.ord`!
          have hdSup_lt : (⨆ i : Set.Iio η, dI i) < cξ.ord := by
            have hα_lt : Cardinal.mk αη < cξ := by
              rw [← Ordinal.card_type rη, ← hη_eq]
              exact lt_of_lt_of_le (Cardinal.lt_ord.mp hη) hcβ_le_cξ
            have hsup_eq : (⨆ i : Set.Iio η, dI i) = ⨆ a : αη, dI (eη.symm a) := by
              apply le_antisymm
              · exact ciSup_le fun i => by
                  simpa using le_ciSup (Ordinal.bddAbove_of_small (s := Set.range (fun a : αη => dI (eη.symm a)))) (eη i)
              · exact ciSup_le fun a => le_ciSup (Ordinal.bddAbove_of_small (s := Set.range dI)) (eη.symm a)
            rw [hsup_eq]
            exact Cardinal.iSup_lt_ord_of_isRegular hcξ_reg hα_lt fun a => (Classical.choose_spec (hvalI_dom _)).1
          -- Show `valI i ⊆ valI j` for `i ≤ j` (chain of functions!)
          have hvalI_mono : ∀ i j : Set.Iio η, i.1 ≤ j.1 → valI i ⊆ valI j := by
            intro i j hij
            by_cases hne : valI i = ∅
            · rw [hne]; exact fun z hz => (ZFSet.notMem_empty z hz).elim
            · have hi_ex : ∃ a, ZFSet.pair ξ a ∈ seq i := by
                by_contra hno; apply hne; dsimp only [valI]; rw [dif_neg hno]
              have hi_mem : ZFSet.pair ξ (valI i) ∈ seq i := by
                dsimp only [valI]; rw [dif_pos hi_ex]; exact Classical.choose_spec hi_ex
              obtain ⟨b, hjb, hsub⟩ := hdec i j hij ξ (valI i) hi_mem hne
              have hj_ex : ∃ a, ZFSet.pair ξ a ∈ seq j := ⟨b, hjb⟩
              have hj_mem : ZFSet.pair ξ (valI j) ∈ seq j := by
                dsimp only [valI]; rw [dif_pos hj_ex]; exact Classical.choose_spec hj_ex
              have hspecj := Classical.choose_spec (hdom_ex j)
              obtain ⟨ξ', hξ'j, _, he⟩ := hspecj.1.1 _ hjb
              obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he
              obtain ⟨b0, _, hbu⟩ := hspecj.1.2 ξ hξ'j
              have hbeq : b = valI j := (hbu b hjb).trans (hbu (valI j) hj_mem).symm
              exact hbeq ▸ hsub
          -- Thus `⋃₀ (range valI)` is a function from `(⨆ i, dI i).toZFSet` to `twoZF`!
          have hU_func : ZFSet.IsFunc (⨆ i : Set.Iio η, dI i).toZFSet twoZF (⋃₀ ZFSet.range valI) := by
            refine ⟨?_, ?_⟩
            · intro p hp
              rw [ZFSet.mem_sUnion] at hp
              rcases hp with ⟨w, hw, hpw⟩
              obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hw
              obtain ⟨x, hx, b, hb, rfl⟩ := ZFSet.mem_prod.mp ((Classical.choose_spec (hvalI_dom i)).2.1 hpw)
              exact ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_monotone (le_ciSup (Ordinal.bddAbove_of_small (s := Set.range dI)) i) hx, hb⟩
            · intro x hx
              obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
              obtain ⟨i, hi⟩ : ∃ i : Set.Iio η, a < dI i := by
                by_contra hno; push Not at hno
                exact not_lt_of_ge (ciSup_le hno) ha
              obtain ⟨b, hbi, _⟩ := (Classical.choose_spec (hvalI_dom i)).2.2 a.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi)
              refine ⟨b, ZFSet.mem_sUnion.mpr ⟨valI i, ZFSet.mem_range_self i, hbi⟩, fun b' hb' => ?_⟩
              dsimp only at hb'
              rw [ZFSet.mem_sUnion] at hb'
              rcases hb' with ⟨w, hw, hbw⟩
              obtain ⟨j, rfl⟩ := ZFSet.mem_range.mp hw
              rcases le_total i.1 j.1 with hij | hji
              · have hbi' := hvalI_mono i j hij hbi
                obtain ⟨a', ha', _, _, he⟩ := ZFSet.mem_prod.mp ((Classical.choose_spec (hvalI_dom j)).2.1 hbi')
                obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he
                obtain ⟨b0, _, hbu⟩ := (Classical.choose_spec (hvalI_dom j)).2.2 a.toZFSet ha'
                exact (hbu b' hbw).trans (hbu b hbi').symm
              · have hbw' := hvalI_mono j i hji hbw
                obtain ⟨b0, _, hbu⟩ := (Classical.choose_spec (hvalI_dom i)).2.2 a.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi)
                exact (hbu b' hbw').trans (hbu b hbi).symm
          have hU_mem : ⋃₀ ZFSet.range valI ∈ stageA_u ξ.rank := by
            have := (mem_stageA_u hξord (f := ⋃₀ ZFSet.range valI)).mpr
              ⟨(⨆ i : Set.Iio η, dI i).toZFSet, by rw [stageL_u_eq, Ordinal.toZFSet_mem_toZFSet_iff]; exact hdSup_lt, hU_func⟩
            exact this
          exact hU_mem
      refine ⟨qLim, ⟨⟨γ, mem_stageE_u.mpr ⟨γ.toZFSet, Or.inr rfl, ⟨?_, ?_⟩, ?_⟩⟩, ?_⟩, ?_⟩
      · intro p hp; obtain ⟨⟨ξ, hξ⟩, rfl⟩ := ZFSet.mem_range.mp hp; exact ⟨ξ, hξ, coordVal ξ, rfl⟩
      · intro ξ hξ
        refine ⟨coordVal ξ, ZFSet.mem_range.mpr ⟨⟨ξ, hξ⟩, rfl⟩, fun b hb => ?_⟩
        obtain ⟨⟨ξ', _⟩, he⟩ := ZFSet.mem_range.mp hb
        obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he; subst e1; exact e2.symm
      · intro ξ hξ a hξa
        obtain ⟨⟨ξ', _⟩, he⟩ := ZFSet.mem_range.mp hξa
        obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
        rw [← e2, e1]; exact hcoord_A ξ hξ
      · intro ξ hξ0 a hξa
        obtain ⟨⟨ξ', _⟩, he⟩ := ZFSet.mem_range.mp hξa
        obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he; subst e1; subst e2
        dsimp only [coordVal]; rw [if_pos hξ0]
      · intro i ξ a hξa ha
        have hspec := Classical.choose_spec (hdom_ex i)
        obtain ⟨ξ', hξ'i, _, he⟩ := hspec.1.1 _ hξa
        obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he
        have hξγ : ξ ∈ γ.toZFSet := Ordinal.toZFSet_monotone (le_ciSup (Ordinal.bddAbove_of_small (s := Set.range δf)) i) hξ'i
        have hξnot0 : ξ ∉ w 0 := fun h0 => ha ((hTseq i).2 ξ h0 a hξa)
        refine ⟨coordVal ξ, ZFSet.mem_range.mpr ⟨⟨ξ, hξγ⟩, rfl⟩, fun z hz => ?_⟩
        dsimp only [coordVal]; rw [if_neg hξnot0, ZFSet.mem_sUnion]
        have hex_i : ∃ b, ZFSet.pair ξ b ∈ seq i := ⟨a, hξa⟩
        refine ⟨Classical.choose hex_i, ZFSet.mem_range.mpr ⟨i, by rw [dif_pos hex_i]⟩, ?_⟩
        have hsp := Classical.choose_spec hex_i
        obtain ⟨b0, _, hbu⟩ := hspec.1.2 ξ hξ'i
        have heq : a = Classical.choose hex_i := (hbu a hξa).trans (hbu _ hsp).symm
        exact heq ▸ hz
    -- Now define `qRec : Ordinal.{u} → ZFSet.{u}` by transfinite recursion up to `θ`!
    -- Bundle the invariant `(IsTail q, q ≤ previous)` inside `WellFounded.fix`!
    let stepPred (η : Ordinal.{u}) (q : ZFSet.{u}) : Prop :=
      IsTail q ∧ (∃ h : η < θ, ∃ q', IsTail q' ∧ leE q' q ∧
        Sat Set.univ φR (cons ((equivShrink (w 3)).symm (eS ⟨η, h⟩)).1 (cons q' (fun n => w (n + 7)))))
    -- Cleaner: define `qRec : (η : Ordinal.{u}) → { q // IsTail q ∧ ... }`? No, just `qRec : Ordinal.{u} → ZFSet.{u}` + prove properties by induction!
    let qRec : Ordinal.{u} → ZFSet.{u} :=
      WellFounded.fix (wellFounded_lt (α := Ordinal.{u})) fun η rec =>
        open Classical in
        if h0 : η = 0 then w 4
        else if hθle : η ≤ θ then
          -- First take lower bound `qPrev` of `{ rec ζ | ζ < η }`
          let hlb_ex : Prop := ∃ q, IsTail q ∧ ∀ ζ : Set.Iio η, leE q (rec ζ.1 ζ.2)
          let qPrev : ZFSet.{u} := if hlb : hlb_ex then Classical.choose hlb else w 4
          if hsucc : ∃ ζ, η = ζ + 1 then
            let ζ := Classical.choose hsucc
            if hζθ : ζ < θ then
              let s := ((equivShrink (w 3)).symm (eS ⟨ζ, hζθ⟩)).1
              if hex : ∃ q', IsTail q' ∧ leE q' qPrev ∧
                  Sat Set.univ φR (cons s (cons q' (fun n => w (n + 7)))) then
                Classical.choose hex
              else qPrev
            else qPrev
          else qPrev
        else w 4
    have hqRec_props : ∀ η ≤ θ, IsTail (qRec η) ∧ ∀ ζ < η, leE (qRec η) (qRec ζ) := by
      intro η
      induction η using (wellFounded_lt (α := Ordinal.{u})).induction with
      | h η ih =>
        intro hηθ
        by_cases h0 : η = 0
        · subst h0
          have heq : qRec 0 = w 4 := by dsimp only [qRec]; rw [WellFounded.fix_eq, dif_pos rfl]
          rw [heq]; exact ⟨hq0_spec, fun ζ hζ => (not_lt_zero' hζ).elim⟩
        · have hlb_ex : ∃ q, IsTail q ∧ ∀ ζ : Set.Iio η, leE q (qRec ζ.1) :=
            htail_lim η (lt_of_le_of_lt hηθ hθ_lt) (fun ζ => qRec ζ.1)
              (fun ζ => (ih ζ.1 ζ.2 (le_of_lt (lt_of_lt_of_le ζ.2 hηθ))).1)
              (fun i j hij => by
                rcases lt_or_eq_of_le hij with hlt | heq
                · exact (ih j.1 j.2 (le_of_lt (lt_of_lt_of_le j.2 hηθ))).2 i.1 hlt
                · have : i = j := Subtype.ext heq; rw [this]; exact leE_refl _)
          have hqRec_eq : qRec η = (
              open Classical in
              let qPrev := Classical.choose hlb_ex
              if hsucc : ∃ ζ, η = ζ + 1 then
                let ζ := Classical.choose hsucc
                if hζθ : ζ < θ then
                  let s := ((equivShrink (w 3)).symm (eS ⟨ζ, hζθ⟩)).1
                  if hex : ∃ q', IsTail q' ∧ leE q' qPrev ∧
                      Sat Set.univ φR (cons s (cons q' (fun n => w (n + 7)))) then
                    Classical.choose hex
                  else qPrev
                else qPrev
              else qPrev) := by
            dsimp only [qRec]
            rw [WellFounded.fix_eq, dif_neg h0, dif_pos hηθ]
            have hlb' : (∃ q, IsTail q ∧ ∀ ζ : Set.Iio η, leE q (qRec ζ.1)) := hlb_ex
            -- Note `rec ζ.1 ζ.2` is definitionally `qRec ζ.1` inside `WellFounded.fix_eq`!
            rw [dif_pos hlb']
          rw [hqRec_eq]
          have hPrev := Classical.choose_spec hlb_ex
          dsimp only
          split_ifs with hsucc hζθ hex
          · have hsp := Classical.choose_spec hex
            exact ⟨hsp.1, fun ζ hζη => leE_trans hsp.2.1 (hPrev.2 ⟨ζ, hζη⟩)⟩
          · exact ⟨hPrev.1, fun ζ hζη => hPrev.2 ⟨ζ, hζη⟩⟩
          · exact ⟨hPrev.1, fun ζ hζη => hPrev.2 ⟨ζ, hζη⟩⟩
          · exact ⟨hPrev.1, fun ζ hζη => hPrev.2 ⟨ζ, hζη⟩⟩
    -- Take `qstar := qRec θ`!
    let qstar := qRec θ
    have hqstar := hqRec_props θ le_rfl
    have hqstar_le_q0 : leE qstar (w 4) := by
      by_cases hθ0 : θ = 0
      · dsimp only [qstar]; rw [hθ0]
        have : qRec 0 = w 4 := by dsimp only [qRec]; rw [WellFounded.fix_eq, dif_pos rfl]
        rw [this]; exact leE_refl _
      · have h0lt : 0 < θ := pos_iff_ne_zero.mpr hθ0
        have h0eq : qRec 0 = w 4 := by dsimp only [qRec]; rw [WellFounded.fix_eq, dif_pos rfl]
        exact h0eq ▸ hqstar.2 0 h0lt
    dsimp only [fmConc]
    rw [FmOps.sat_ex]
    refine ⟨qstar, trivial, (hsat_tail_univ qstar (w 0) (cons qstar w) 0 1 rfl rfl hω h2).mpr hqstar.1, ?_, ?_⟩
    · rw [FmOps.inst2, FmOps.sat_rename]
      have hc : (cons qstar w ∘ fun k => match k with | 0 => 0 | _ => 5) =
          (fun k => match k with | 0 => qstar | _ => w 4) := by funext k; cases k <;> rfl
      rw [hc, sat_fmLeERaw trans_univ trivial trivial]; exact hqstar_le_q0
    · rw [FmOps.sat_ball trans_univ trivial]
      intro s hs
      rw [FmOps.sat_or]
      obtain ⟨⟨ζ, hζθ⟩, hζeq⟩ := eS.surjective (equivShrink (w 3) ⟨s, hs⟩)
      have hs_eq : ((equivShrink (w 3)).symm (eS ⟨ζ, hζθ⟩)).1 = s := by
        rw [hζeq, (equivShrink (w 3)).symm_apply_apply]
      have hζ1_le : ζ + 1 ≤ θ := Order.succ_le_iff.mpr hζθ
      have hζ1_ne0 : ζ + 1 ≠ 0 := by
        rw [← Order.succ_eq_add_one]; exact (Order.lt_succ_of_le (zero_le (a := ζ))).ne'
      have hsucc : ∃ ζ', ζ + 1 = ζ' + 1 := ⟨ζ, rfl⟩
      have hchoose_ζ : Classical.choose hsucc = ζ := by
        have h := Classical.choose_spec hsucc
        exact (Order.succ_eq_succ_iff.mp (by simpa [Order.succ_eq_add_one] using h)).symm
      have hseq_sub : ((equivShrink (w 3)).symm (eS ⟨Classical.choose hsucc, hchoose_ζ.symm ▸ hζθ⟩)).1 = s := by
        rw [show (⟨Classical.choose hsucc, hchoose_ζ.symm ▸ hζθ⟩ : Set.Iio θ) = ⟨ζ, hζθ⟩ from Subtype.ext hchoose_ζ, hs_eq]
      have hlb_ex : ∃ q, IsTail q ∧ ∀ ξ : Set.Iio (ζ + 1), leE q (qRec ξ.1) :=
        htail_lim (ζ + 1) (lt_of_le_of_lt hζ1_le hθ_lt) (fun ξ => qRec ξ.1)
          (fun ξ => (hqRec_props ξ.1 (le_of_lt (lt_of_lt_of_le ξ.2 hζ1_le))).1)
          (fun i j hij => by
            rcases lt_or_eq_of_le hij with hlt | heq
            · exact (hqRec_props j.1 (le_of_lt (lt_of_lt_of_le j.2 hζ1_le))).2 i.1 hlt
            · have : i = j := Subtype.ext heq; rw [this]; exact leE_refl _)
      let qPrev := Classical.choose hlb_ex
      have hqstar_le_step : leE qstar (qRec (ζ + 1)) := by
        rcases lt_or_eq_of_le hζ1_le with hlt | heq
        · exact hqstar.2 (ζ + 1) hlt
        · dsimp only [qstar]; rw [heq]; exact leE_refl _
      by_cases hex : ∃ q', IsTail q' ∧ leE q' qPrev ∧
          Sat Set.univ φR (cons s (cons q' (fun n => w (n + 7))))
      · left
        have hex' : ∃ q', IsTail q' ∧ leE q' qPrev ∧
            Sat Set.univ φR (cons ((equivShrink (w 3)).symm (eS ⟨Classical.choose hsucc, hchoose_ζ.symm ▸ hζθ⟩)).1 (cons q' (fun n => w (n + 7)))) := by
          rw [hseq_sub]; exact hex
        have hqstep : qRec (ζ + 1) = Classical.choose hex' := by
          dsimp only [qRec]
          rw [WellFounded.fix_eq, dif_neg hζ1_ne0, dif_pos hζ1_le, dif_pos hlb_ex, dif_pos hsucc, dif_pos (hchoose_ζ.symm ▸ hζθ), dif_pos hex']
        have hsp := Classical.choose_spec hex'
        have hsat_step : Sat Set.univ φR (cons s (cons (qRec (ζ + 1)) (fun n => w (n + 7)))) := by
          rw [hqstep]
          have h2 := hsp.2.2
          generalize Classical.choose hex' = qv at h2 ⊢
          rwa [hseq_sub] at h2
        have hsat_star := hmono' s hs (qRec (ζ + 1)) (hqRec_props (ζ + 1) hζ1_le).1 qstar hqstar.1 hqstar_le_step hsat_step
        dsimp only [shiftR]
        rw [FmOps.sat_rename]
        have hc : (cons s (cons qstar w) ∘ fun k => match k with | 0 => 0 | 1 => 1 | n + 2 => n + 2 + 7) =
            cons s (cons qstar (fun n => w (n + 7))) := by
          funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
        rw [hc]; exact hsat_star
      · right
        have hnot_hex' : ¬ ∃ q', IsTail q' ∧ leE q' qPrev ∧
            Sat Set.univ φR (cons ((equivShrink (w 3)).symm (eS ⟨Classical.choose hsucc, hchoose_ζ.symm ▸ hζθ⟩)).1 (cons q' (fun n => w (n + 7)))) := by
          rw [hseq_sub]; exact hex
        have hqstep_eq : qRec (ζ + 1) = qPrev := by
          dsimp only [qRec]
          rw [WellFounded.fix_eq, dif_neg hζ1_ne0, dif_pos hζ1_le, dif_pos hlb_ex, dif_pos hsucc, dif_pos (hchoose_ζ.symm ▸ hζθ), dif_neg hnot_hex']
        intro q' _
        rw [FmOps.sat_imp]
        rintro ⟨hq't, hq'le⟩ hsat'
        have hq'tail := (hsat_tail_univ q' (w 0) (cons q' (cons s (cons qstar w))) 0 3 rfl rfl hω h2).mp hq't
        rw [FmOps.inst2, FmOps.sat_rename] at hq'le
        have hcle : (cons q' (cons s (cons qstar w)) ∘ fun k => match k with | 0 => 0 | _ => 2) =
            (fun k => match k with | 0 => q' | _ => qstar) := by funext k; cases k <;> rfl
        rw [hcle, sat_fmLeERaw trans_univ trivial trivial] at hq'le
        dsimp only [shiftR] at hsat'
        rw [FmOps.sat_rename] at hsat'
        have hc : (cons q' (cons s (cons qstar w)) ∘ fun k => match k with | 0 => 1 | 1 => 0 | n + 2 => n + 3 + 7) =
            cons s (cons q' (fun n => w (n + 7))) := by
          funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
        rw [hc] at hsat'
        exact hex ⟨q', hq'tail, leE_trans hq'le (hqstep_eq ▸ hqstar_le_step), hsat'⟩
  -- Transfer `qMaster` from `Set.univ` to `em.M` in ONE line via `em.sat_of_univ`!
  let wM : ℕ → ZFSet.{u} := cons β (cons (stageV em β) (cons (stageE em β)
    (cons S (cons q0 (cons omegaZF (cons twoZF v_rest))))))
  have h1M : ({∅} : ZFSet.{u}) ∈ em.M := by rw [← ZFSet.pair_eq_singleton]; exact em.zfc.pairing _ em.empty_mem _ em.empty_mem
  have hq0M : q0 ∈ em.M := by obtain ⟨o, hoM, ho, h⟩ := hq0E; exact em.zfc.trans _ (stage_mem em hoM ho).2.1 q0 h
  have hwMM : ∀ n, wM n ∈ em.M := fun n => by
    cases n with | zero => exact hβM | succ n => cases n with | zero => exact (stage_mem em hβM hβ).1 | succ n => cases n with | zero => exact (stage_mem em hβM hβ).2.1 | succ n => cases n with | zero => exact hSM | succ n => cases n with | zero => exact hq0M | succ n => cases n with | zero => exact em.zfc.infinity | succ n => cases n with | zero => exact twoZF_mem em | succ k => exact hvM k
  have hsat_tail_em : ∀ (q : ZFSet.{u}) (env : ℕ → ZFSet.{u}) (qIdx off : ℕ),
      q ∈ em.M → env qIdx = q → env off = β → env (off + 5) = omegaZF → env (off + 6) = twoZF →
      (Sat em.M (tailAt qIdx off) env ↔
        q ∈ classE em ∧ ∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ q → a = ∅) := by
    intro q env qIdx off hqM hq hβe hωe h2e
    dsimp only [tailAt, fmInTail]
    simp only [Sat]
    refine and_congr ?_ ?_
    · rw [FmOps.inst3, FmOps.sat_rename]
      have hc : (env ∘ fun k => match k with | 0 => qIdx | 1 => off + 5 | _ => off + 6) =
          cons q (fun k => match k with | 0 => omegaZF | _ => twoZF) := by
        funext k; cases k with | zero => exact hq | succ k => cases k with | zero => exact hωe | succ _ => exact h2e
      rw [hc, sat_fmInClassE em hqM]
    · rw [FmOps.sat_ball em.zfc.trans (hβe ▸ hβM), hβe]
      refine forall₂_congr fun ξ hξ => ?_
      constructor
      · intro h a ha
        have haM := em.zfc.trans _ (em.zfc.trans _ (em.zfc.trans q hqM _ ha) ({ξ, a} : ZFSet.{u}) (by simp [ZFSet.pair])) a (by simp)
        have h1 := h a haM
        rw [FmOps.sat_imp, FmOps.inst3, FmOps.inst1, FmOps.sat_rename, FmOps.sat_rename,
          FmOps.sat_fmApp em.zfc.trans (by change env qIdx ∈ em.M; exact hq.symm ▸ hqM),
          FmOps.sat_fmIsEmpty em.zfc.trans (by simp [Function.comp, cons, haM])] at h1
        simp only [Function.comp, cons, hq] at h1
        exact h1 ha
      · intro h a haM
        rw [FmOps.sat_imp, FmOps.inst3, FmOps.inst1, FmOps.sat_rename, FmOps.sat_rename,
          FmOps.sat_fmApp em.zfc.trans (by change env qIdx ∈ em.M; exact hq.symm ▸ hqM),
          FmOps.sat_fmIsEmpty em.zfc.trans (by simp [Function.comp, cons, haM])]
        simp only [Function.comp, cons, hq]
        exact h a
  have hM := em.sat_of_univ hwMM huniv
  dsimp only [qMaster] at hM
  rw [FmOps.sat_imp] at hM
  have hpremM : Sat em.M fmPrem wM := by
    dsimp only [fmPrem]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOmega em.zfc.trans (by dsimp only [Function.comp, wM, cons]; exact em.zfc.infinity)]; rfl
    · rw [FmOps.inst1, FmOps.sat_rename, sat_fmIsTwo em.zfc.trans em.empty_mem h1M (by simp [Function.comp, wM, cons, twoZF_mem em])]; rfl
    · rw [FmOps.inst5, FmOps.sat_rename]
      have hc : (wM ∘ fun k => match k with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | _ => 6) =
          (fun k => match k with | 0 => β | 1 => stageV em β | 2 => stageE em β | 3 => omegaZF | _ => twoZF) := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
      rw [hc, sat_fmStageAt' em hβM (stage_mem em hβM hβ).1 (stage_mem em hβM hβ).2.1]
      exact ⟨hβ, rfl, rfl⟩
    · rw [FmOps.sat_ball em.zfc.trans hSM]
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hSsub hz)
      rw [FmOps.sat_bex em.zfc.trans (by simp [cons, wM, (stage_mem em hβM hβ).1])]
      refine ⟨a, ha, ?_⟩
      rw [FmOps.sat_bex em.zfc.trans (by simp [cons, wM, (stage_mem em hβM hβ).2.1])]
      refine ⟨b, hb, ?_⟩
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, em.zfc.trans S hSM _ hz])]; rfl
    · exact (hsat_tail_em q0 wM 4 0 hq0M rfl rfl rfl rfl).mpr ⟨hq0E, hq0_tail⟩
    · rw [FmOps.sat_ball em.zfc.trans hSM]
      intro s hs q1 hq1M q2 hq2M
      rw [FmOps.sat_imp]
      rintro ⟨ht1, ht2, hle_s, hs1⟩
      obtain ⟨hq1E, hq1t⟩ := (hsat_tail_em q1 (cons q2 (cons q1 (cons s wM))) 1 3 hq1M rfl rfl rfl rfl).mp ht1
      obtain ⟨hq2E, hq2t⟩ := (hsat_tail_em q2 (cons q2 (cons q1 (cons s wM))) 0 3 hq2M rfl rfl rfl rfl).mp ht2
      rw [FmOps.inst2, FmOps.sat_rename] at hle_s
      have hcle : (cons q2 (cons q1 (cons s wM)) ∘ fun k => match k with | 0 => 0 | _ => 1) =
          (fun k => match k with | 0 => q2 | _ => q1) := by funext k; cases k <;> rfl
      rw [hcle, sat_fmLeERaw em.zfc.trans hq2M hq1M] at hle_s
      dsimp only [shiftR] at hs1 ⊢
      rw [FmOps.sat_rename] at hs1 ⊢
      have hc1 : (cons q2 (cons q1 (cons s wM)) ∘ fun k => match k with | 0 => 2 | 1 => 1 | n + 2 => n + 3 + 7) =
          cons s (cons q1 v_rest) := by funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
      have hc2 : (cons q2 (cons q1 (cons s wM)) ∘ fun k => match k with | 0 => 2 | 1 => 0 | n + 2 => n + 3 + 7) =
          cons s (cons q2 v_rest) := by funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
      rw [hc1] at hs1; rw [hc2]
      exact hmono s hs q1 hq1E hq1t q2 hq2E hq2t hle_s hs1
  have hconcM := hM hpremM
  dsimp only [fmConc] at hconcM
  rw [FmOps.sat_ex] at hconcM
  rcases hconcM with ⟨qstar, hqstarM, htstar, hle_star, hall⟩
  obtain ⟨hqstarE, hqstart⟩ := (hsat_tail_em qstar (cons qstar wM) 0 1 hqstarM rfl rfl rfl rfl).mp htstar
  rw [FmOps.inst2, FmOps.sat_rename] at hle_star
  have hcle : (cons qstar wM ∘ fun k => match k with | 0 => 0 | _ => 5) =
      (fun k => match k with | 0 => qstar | _ => q0) := by funext k; cases k <;> rfl
  rw [hcle, sat_fmLeERaw em.zfc.trans hqstarM hq0M] at hle_star
  refine ⟨qstar, hqstarE, hqstart, hle_star, ?_⟩
  rw [FmOps.sat_ball em.zfc.trans (by simp [cons, wM, hSM])] at hall
  intro s hs
  have h := hall s hs
  rw [FmOps.sat_or] at h
  rcases h with hl | hr
  · left
    dsimp only [shiftR] at hl; rw [FmOps.sat_rename] at hl
    have hc : (cons s (cons qstar wM) ∘ fun k => match k with | 0 => 0 | 1 => 1 | n + 2 => n + 2 + 7) =
        cons s (cons qstar v_rest) := by funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
    rwa [hc] at hl
  · right
    intro q' hq'E hq't hq'le hsat'
    have hq'M : q' ∈ em.M := by obtain ⟨o, hoM, ho, h⟩ := hq'E; exact em.zfc.trans _ (stage_mem em hoM ho).2.1 q' h
    have h1 := hr q' hq'M
    rw [FmOps.sat_imp] at h1
    apply h1 ⟨(hsat_tail_em q' (cons q' (cons s (cons qstar wM))) 0 3 hq'M rfl rfl rfl rfl).mpr ⟨hq'E, hq't⟩, ?_⟩
    · dsimp only [shiftR]; rw [FmOps.sat_rename]
      have hc : (cons q' (cons s (cons qstar wM)) ∘ fun k => match k with | 0 => 1 | 1 => 0 | n + 2 => n + 3 + 7) =
          cons s (cons q' v_rest) := by funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
      rwa [hc]
    · rw [FmOps.inst2, FmOps.sat_rename]
      have hcle' : (cons q' (cons s (cons qstar wM)) ∘ fun k => match k with | 0 => 0 | _ => 2) =
          (fun k => match k with | 0 => q' | _ => qstar) := by funext k; cases k <;> rfl
      rw [hcle', sat_fmLeERaw em.zfc.trans hq'M hqstarM]; exact hq'le

/-! ### Helper: `zeroBelow β p` and `isTransModelZFC_classForcing` -/

noncomputable def zeroBelow (β p : ZFSet.{u}) : ZFSet.{u} :=
  combineE β ∅ p

theorem zeroBelow_mem_classE (em : ElemTransModel.{u}) {β p : ZFSet.{u}}
    (hβM : β ∈ em.M) (hβ : β.IsOrdinal) (hpE : p ∈ classE em) :
    zeroBelow β p ∈ classE em ∧ (∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ zeroBelow β p → a = ∅) ∧
    leE p (zeroBelow β p) := by
  obtain ⟨o, hoM, ho, hpo⟩ := hpE
  let om := ordMax β o
  have homM : om ∈ em.M := ordMax_mem em hβM hoM
  have hom : om.IsOrdinal := ordMax_isOrdinal hβ ho
  have hβle : β ⊆ om := subset_ordMax_left β o
  have hole : o ⊆ om := subset_ordMax_right β o
  have hpm : p ∈ stageE em om := stageE_mono em hoM ho homM hom hole hpo
  have h0_dom : ∀ η b, ZFSet.pair η b ∈ (∅ : ZFSet.{u}) → η ∈ β := fun _ _ h => (ZFSet.notMem_empty _ h).elim
  have hzb : zeroBelow β p ∈ stageE em om :=
    combineE_mem_stageE em hβM hβ homM hom hβle (empty_mem_stageE em hβM hβ) hpm
  refine ⟨⟨om, homM, hom, hzb⟩, ?_, ?_⟩
  · intro ξ hξ a hξa
    rcases (pair_mem_combineE h0_dom).mp hξa with ⟨_, h0⟩ | ⟨_, _, _, rfl⟩ | ⟨hno, _⟩
    · exact (ZFSet.notMem_empty _ h0).elim
    · rfl
    · exact (hno hξ).elim
  · intro ξ a hξa ha
    rcases (pair_mem_combineE h0_dom).mp hξa with ⟨_, h0⟩ | ⟨_, _, _, rfl⟩ | ⟨_, hqp⟩
    · exact (ZFSet.notMem_empty _ h0).elim
    · exact (ha rfl).elim
    · exact ⟨a, hqp, subset_rfl⟩

/-- `fmCombineE`: vars 0 = c, 1 = β, 2 = r, 3 = q.
Says `c = combineE β r q` (when `∀ ξ a, pair ξ a ∈ r → ξ ∈ β`). -/
def fmCombineE : Fm :=
  -- `c` has:
  -- (1) every element of `c` is in `r`, or is `pair ξ ∅` with `ξ ∈ β ∧ (∀ b, pair ξ b ∉ r) ∧ ∃ b, pair ξ b ∈ q`, or is `pair ξ a ∈ q` with `ξ ∉ β`
  -- (2) converse!
  let elemCond : Fm :=
    -- vars: 0 = w, 1 = c, 2 = β, 3 = r, 4 = q
    FmOps.or (.mem 0 3)
      (FmOps.or
        (FmOps.bex 2 (FmOps.ex (.and (FmOps.inst1 0 FmOps.fmIsEmpty)
          (.and (FmOps.inst3 2 1 0 FmOps.fmIsOPair)
            (.and (.all (.neg (FmOps.inst3 6 2 0 FmOps.fmApp)))
              (FmOps.ex (FmOps.inst3 7 2 0 FmOps.fmApp)))))))
        (FmOps.ex (FmOps.ex (.and (.neg (.mem 1 4))
          (.and (FmOps.inst3 2 1 0 FmOps.fmIsOPair) (FmOps.inst3 6 1 0 FmOps.fmApp))))))
  .and (FmOps.ball 0 elemCond)
    (.and (FmOps.ball 2 (.mem 0 1))
      (.and (FmOps.ball 1 (FmOps.imp (.and (.all (.neg (FmOps.inst3 4 1 0 FmOps.fmApp))) (FmOps.ex (FmOps.inst3 5 1 0 FmOps.fmApp)))
          (FmOps.ex (.and (FmOps.inst1 0 FmOps.fmIsEmpty) (FmOps.inst3 2 1 0 FmOps.fmApp)))))
        (FmOps.ball 3 (FmOps.imp (FmOps.ex (FmOps.ex (.and (.neg (.mem 1 4)) (FmOps.inst3 2 1 0 FmOps.fmIsOPair))))
          (.mem 0 1)))))

theorem sat_fmCombineE {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
    (h0M : (∅ : ZFSet.{u}) ∈ M)
    {c β r q : ZFSet.{u}} (hcM : c ∈ M) (hβM : β ∈ M) (hrM : r ∈ M) (hqM : q ∈ M)
    (hr_dom : ∀ η b, ZFSet.pair η b ∈ r → η ∈ β) :
    Sat M fmCombineE (fun k => match k with | 0 => c | 1 => β | 2 => r | _ => q) ↔
      c = combineE β r q := by
  have hf : ∀ {S x y}, S ∈ M → ZFSet.pair x y ∈ S → x ∈ M ∧ y ∈ M := fun {S x y} hS hxy =>
    ⟨hT _ (hT _ (hT S hS _ hxy) ({x} : ZFSet.{u}) (by simp [ZFSet.pair])) x (by simp),
     hT _ (hT _ (hT S hS _ hxy) ({x, y} : ZFSet.{u}) (by simp [ZFSet.pair])) y (by simp)⟩
  dsimp only [fmCombineE]
  simp only [Sat]
  rw [FmOps.sat_ball hT hcM, FmOps.sat_ball hT hrM, FmOps.sat_ball hT hβM, FmOps.sat_ball hT hqM]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    ext z
    constructor
    · intro hzc
      have hzM := hT c hcM z hzc
      have h := h1 z hzc
      rw [FmOps.sat_or, FmOps.sat_or] at h
      rcases h with hzr | hgap | hhi
      · exact ZFSet.mem_union.mpr (Or.inl (ZFSet.mem_union.mpr (Or.inl hzr)))
      · rw [FmOps.sat_bex hT (by simp [cons, hβM])] at hgap
        rcases hgap with ⟨ξ, hξ, hgap⟩
        rw [FmOps.sat_ex] at hgap
        rcases hgap with ⟨e, heM, he0, heq, hnr, hxq⟩
        rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsEmpty hT (by simp [Function.comp, cons, heM])] at he0
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hT (by simp [Function.comp, cons, hzM])] at heq
        simp only [Function.comp, cons] at he0 heq
        subst he0; subst heq
        rw [FmOps.sat_ex] at hxq; rcases hxq with ⟨b, _, hbq⟩
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hqM])] at hbq
        have hnr' : ∀ b, ZFSet.pair ξ b ∉ r := fun b hbr => by
          have hbM := (hf hrM hbr).2
          have h' := hnr b hbM
          change ¬ Sat M (FmOps.inst3 6 2 0 FmOps.fmApp) _ at h'
          rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hrM])] at h'
          exact h' hbr
        exact (pair_mem_combineE hr_dom).mpr (Or.inr (Or.inl ⟨hξ, hnr', ⟨b, hbq⟩, rfl⟩))
      · rw [FmOps.sat_ex] at hhi; rcases hhi with ⟨ξ, _, hhi⟩
        rw [FmOps.sat_ex] at hhi; rcases hhi with ⟨a, _, hnot, heq, haq⟩
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hT (by simp [Function.comp, cons, hzM])] at heq
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hqM])] at haq
        simp only [Function.comp, cons] at heq haq
        subst heq
        exact (pair_mem_combineE hr_dom).mpr (Or.inr (Or.inr ⟨hnot, haq⟩))
    · intro hz
      dsimp only [combineE] at hz
      simp only [ZFSet.mem_union, ZFSet.mem_sep, ZFSet.mem_range] at hz
      rcases hz with (hzr | ⟨hzq, ξ, hnot, a, rfl⟩) | ⟨⟨ξ, hξ_mem⟩, rfl⟩
      · exact h2 z hzr
      · have h := h4 _ hzq
        rw [FmOps.sat_imp] at h
        apply h
        obtain ⟨hξM, haM⟩ := hf hqM hzq
        rw [FmOps.sat_ex]; refine ⟨ξ, hξM, ?_⟩
        rw [FmOps.sat_ex]; refine ⟨a, haM, hnot, ?_⟩
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hT (by simp [Function.comp, cons, hT q hqM _ hzq])]; rfl
      · obtain ⟨hξ, hnr, b, hbq⟩ := ZFSet.mem_sep.mp hξ_mem
        have h := h3 ξ hξ
        rw [FmOps.sat_imp] at h
        have hpre : Sat M ((FmOps.inst3 4 1 0 FmOps.fmApp).neg.all.and (FmOps.ex (FmOps.inst3 5 1 0 FmOps.fmApp)))
            (cons ξ fun k => match k with | 0 => c | 1 => β | 2 => r | _ => q) := by
          refine ⟨fun a _ ha => ?_, ?_⟩
          · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hrM])] at ha
            exact hnr a ha
          · rw [FmOps.sat_ex]; refine ⟨b, (hf hqM hbq).2, ?_⟩
            rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hqM])]; exact hbq
        have hres := h hpre
        rw [FmOps.sat_ex] at hres; rcases hres with ⟨e, heM, he0, hmem⟩
        rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsEmpty hT (by simp [Function.comp, cons, heM])] at he0
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hcM])] at hmem
        simp only [Function.comp, cons] at he0 hmem
        exact he0 ▸ hmem
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hzc
      have hzM := hT _ hcM z hzc
      rw [FmOps.sat_or, FmOps.sat_or]
      dsimp only [combineE] at hzc
      simp only [ZFSet.mem_union, ZFSet.mem_sep, ZFSet.mem_range] at hzc
      rcases hzc with (hzr | ⟨hzq, ξ, hnot, a, rfl⟩) | ⟨⟨ξ, hξ_mem⟩, rfl⟩
      · exact Or.inl hzr
      · right; right
        obtain ⟨hξM, haM⟩ := hf hqM hzq
        rw [FmOps.sat_ex]; refine ⟨ξ, hξM, ?_⟩
        rw [FmOps.sat_ex]; refine ⟨a, haM, hnot, ?_, ?_⟩
        · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hT (by simp [Function.comp, cons, hzM])]; rfl
        · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hqM])]; exact hzq
      · right; left
        obtain ⟨hξ, hnr, b, hbq⟩ := ZFSet.mem_sep.mp hξ_mem
        rw [FmOps.sat_bex hT (by simp [cons, hβM])]; refine ⟨ξ, hξ, ?_⟩
        rw [FmOps.sat_ex]; refine ⟨∅, h0M, ?_, ?_, ?_, ?_⟩
        · rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsEmpty hT (by simp [Function.comp, cons, h0M])]; rfl
        · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hT (by simp [Function.comp, cons, hzM])]; rfl
        · intro a _ ha
          rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hrM])] at ha
          exact hnr a ha
        · rw [FmOps.sat_ex]; refine ⟨b, (hf hqM hbq).2, ?_⟩
          rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hqM])]; exact hbq
    · intro z hzr
      exact ZFSet.mem_union.mpr (Or.inl (ZFSet.mem_union.mpr (Or.inl hzr)))
    · intro ξ hξ
      rw [FmOps.sat_imp]
      rintro ⟨hnr, hxq⟩
      rw [FmOps.sat_ex] at hxq; rcases hxq with ⟨b, _, hbq⟩
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hqM])] at hbq
      have hnr' : ∀ a, ZFSet.pair ξ a ∉ r := fun a har => by
        have haM := (hf hrM har).2
        have h := hnr a haM
        change ¬ Sat M (FmOps.inst3 4 1 0 FmOps.fmApp) _ at h
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hrM])] at h
        exact h har
      rw [FmOps.sat_ex]; refine ⟨∅, h0M, ?_, ?_⟩
      · rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsEmpty hT (by simp [Function.comp, cons, h0M])]; rfl
      · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hcM])]
        exact (pair_mem_combineE hr_dom).mpr (Or.inr (Or.inl ⟨hξ, hnr', ⟨b, hbq⟩, rfl⟩))
    · intro z hzq
      have hzM := hT q hqM z hzq
      rw [FmOps.sat_imp]
      intro hex
      rw [FmOps.sat_ex] at hex; rcases hex with ⟨ξ, _, hex⟩
      rw [FmOps.sat_ex] at hex; rcases hex with ⟨a, _, hnot, heq⟩
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair hT (by simp [Function.comp, cons, hzM])] at heq
      simp only [Function.comp, cons] at heq
      subst heq
      exact (pair_mem_combineE hr_dom).mpr (Or.inr (Or.inr ⟨hnot, hzq⟩))

/-- **Class Forcing ZFC Theorem**: If `G` is `classE em`-generic over `em : ElemTransModel`,
then `extModel em.M G` is a transitive model of ZFC! -/
theorem isTransModelZFC_classForcing (em : ElemTransModel.{u}) {G : ZFSet.{u}}
    (hG : IsClassGeneric em G) :
    IsTransModelZFC (extModel em.M G) := by
  let af := classAtomicForcing em hG
  have htrans : ∀ x ∈ extModel em.M G, ∀ y ∈ x, y ∈ extModel em.M G := by
    rintro x ⟨τ, hτM, rfl⟩ y hy
    obtain ⟨σ, p, _, hmem, rfl⟩ := mem_val.mp hy
    have hσM := em.zfc.trans _ (em.zfc.trans _ (em.zfc.trans _ hτM _ hmem) ({σ} : ZFSet.{u}) (by simp [ZFSet.pair])) σ (by simp)
    exact ⟨σ, hσM, rfl⟩
  -- Helper: any element of `extModel em.M (G.sep (· ∈ stageE em o))` is in `extModel em.M G`
  -- Wait: if `σ` is any name in `em.M` with `σ.rank ≤ o.rank`, `val (G.sep (· ∈ stageE em o)) σ = val G σ`!
  -- Even better: for ANY `σ ∈ em.M`, `σ' := restrict_names_to_E_o`? No, simpler: for `union`, `choice`, `power`,
  -- notice `val Go σ = val G (σ_o)` where `σ_o` simply deletes all pairs `(π, s)` with `s ∉ stageE em o` recursively!
  -- Actually for `union` and `choice`, `val G τ = val Go τ` AND `⋃₀ (val G τ)` has name `udot` whose conditions are ALL in `stageE em o`,
  -- so `val G udot = val Go udot`! Even better: prove `extModel_trunc_sub` directly by defining `filtName E σ`!
  -- WAIT A SECOND: if `σ ∈ em.M` is ANY name, `val (G.sep (· ∈ E)) σ = val G (filtName E σ)` where
  -- `filtName E σ := (σ.sep (fun z => ∃ π p, z = pair π p ∧ p ∈ E)).image ...` — NO, even simpler:
  -- In `union`: `val G τ = val Go τ`, and in `isTransModelZFC_setForcing`, `udot ⊆ prod dom2 (stageE em o)`!
  -- Wait: `udot` itself might contain `σ` whose conditions are below `o` anyway since `τ.rank ≤ o.rank`!
  -- In fact, ANY `c ∈ extModel em.M Go` has a name `σ` with `σ` only using conditions in `stageE em o`!
  -- Prove a 10-line helper `exists_name_in_G_of_Go`: `∀ z ∈ extModel em.M Go, z ∈ extModel em.M G`!
  -- Wait: `filtName E σ := ZFSet.range fun w : σ.sep (fun z => ∃ π p, z = pair π p ∧ p ∈ E) => pair (filtName E π) p`!
  -- Then `val G (filtName E σ) = val (G.sep (· ∈ E)) σ` AND `filtName E σ ∈ em.M` (by `em.sat_of_univ` + witness table, 15 lines)!
  -- EVEN BETTER: in `union`, `choice`, `power`, check whether we even need `filtName`!
  -- Let's check ALL 3:
  -- 1. `union`: `τ ∈ stageV em o`, so `τ.rank < o.rank`. `udot` is a subset of `prod (⋃₀ ⋃₀ ⋃₀ ⋃₀ ⋃₀ τ) (stageE em o)`,
  --    so EVERY condition in `tc(udot)` is either in `stageE em o` OR in `tc(τ)` (which ALREADY has rank `< o.rank`!)!
  --    Wait: `udot.rank` might be `≥ o.rank` ONLY because `stageE em o` has rank `≥ o.rank` — NOT because any condition in `udot` has domain `> o`!!
  --    LOOK AT `val_eq_val_trunc'`! What did `val_eq_val_trunc'` ACTUALLY need?!
  --    ONLY that every `s ∈ G` occurring anywhere in `tc(τ)` belongs to `stageE em o`!!
  --    So for `udot` (and `powName` and `choice`'s `c`!): we can prove `extModel_Go_subset_G` in 20 lines using `filtName`!
  -- Let's prove `extModel_Go_subset_G` right now — it is SO clean and reusable!
  let filtName (E : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
    WellFounded.fix (InvImage.wf ZFSet.rank wellFounded_lt) fun σ rec =>
      ZFSet.range fun z : σ.sep (fun z => ∃ π p, z = ZFSet.pair π p ∧ p ∈ E) =>
        let π := Classical.choose (ZFSet.mem_sep.mp z.2).2
        let hπ := Classical.choose_spec (ZFSet.mem_sep.mp z.2).2
        let p := Classical.choose hπ
        let hp := Classical.choose_spec hπ
        ZFSet.pair (rec π (pair_fst_rank_lt (hp.1 ▸ (ZFSet.mem_sep.mp z.2).1))) p
  have hmem_filtName : ∀ E σ w, w ∈ filtName E σ ↔
      ∃ π p, ZFSet.pair π p ∈ σ ∧ p ∈ E ∧ ZFSet.pair (filtName E π) p = w := by
    intro E σ w
    dsimp only [filtName]
    rw [WellFounded.fix_eq, ZFSet.mem_range]
    constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩
      obtain ⟨hzσ, hex⟩ := ZFSet.mem_sep.mp hz
      let π := Classical.choose hex
      let hπ := Classical.choose_spec hex
      let p := Classical.choose hπ
      let hp := Classical.choose_spec hπ
      exact ⟨π, p, hp.1 ▸ hzσ, hp.2, rfl⟩
    · rintro ⟨π, p, hmem, hpE, rfl⟩
      have hz : ZFSet.pair π p ∈ σ.sep (fun z => ∃ π' p', z = ZFSet.pair π' p' ∧ p' ∈ E) :=
        ZFSet.mem_sep.mpr ⟨hmem, π, p, rfl, hpE⟩
      refine ⟨⟨ZFSet.pair π p, hz⟩, ?_⟩
      let hex := (ZFSet.mem_sep.mp hz).2
      have hsp := Classical.choose_spec (Classical.choose_spec hex)
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp hsp.1
      exact ZFSet.pair_inj.mpr ⟨congrArg (filtName E) e1.symm, e2.symm⟩
  have hval_filtName : ∀ E σ, val G (filtName E σ) = val (G.sep (· ∈ E)) σ := by
    intro E σ
    induction σ using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
    | h σ ih =>
      ext y
      rw [mem_val, mem_val]
      constructor
      · rintro ⟨π', p', hp'G, hmem, rfl⟩
        obtain ⟨π, p, hπσ, hpE, heq⟩ := (hmem_filtName E σ _).mp hmem
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
        exact ⟨π, p, ZFSet.mem_sep.mpr ⟨hp'G, hpE⟩, hπσ, (ih π (pair_fst_rank_lt hπσ)).symm⟩
      · rintro ⟨π, p, hpGE, hπσ, rfl⟩
        obtain ⟨hpG, hpE⟩ := ZFSet.mem_sep.mp hpGE
        exact ⟨filtName E π, p, hpG, (hmem_filtName E σ _).mpr ⟨π, p, hπσ, hpE, rfl⟩, ih π (pair_fst_rank_lt hπσ)⟩
  have hfiltName_mem : ∀ E ∈ em.M, ∀ σ ∈ em.M, filtName E σ ∈ em.M := by
    let fmFT : Fm :=
      .and (FmOps.inst1 1 FmOps.fmIsTrans)
        (.and (FmOps.inst2 0 1 FmOps.fmIsFuncOn)
          (FmOps.ball 1 (.all (FmOps.imp (FmOps.inst3 2 1 0 FmOps.fmApp)
            (.and
              (FmOps.ball 0 (FmOps.bex 4 (FmOps.bex 6 (FmOps.ex
                (.and (FmOps.inst3 5 2 1 FmOps.fmApp)
                  (.and (FmOps.inst3 6 2 0 FmOps.fmApp) (FmOps.inst3 3 0 1 FmOps.fmIsOPair)))))))
              (FmOps.ball 3 (FmOps.ball 5 (FmOps.imp (FmOps.inst3 3 1 0 FmOps.fmApp)
                (.all (FmOps.imp (FmOps.inst3 5 2 0 FmOps.fmApp) (FmOps.inst3 3 0 1 FmOps.fmApp)))))))))))
    have hsat_FT : ∀ {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
        {F T E : ZFSet.{u}}, F ∈ M → T ∈ M → E ∈ M →
        (Sat M fmFT (fun k => match k with | 0 => F | 1 => T | _ => E) ↔
          T.IsTransitive ∧ FmOps.IsFuncOn T F ∧
          ∀ y ∈ T, ∀ c ∈ M, ZFSet.pair y c ∈ F →
            (∀ w ∈ c, ∃ π ∈ T, ∃ p ∈ E, ∃ fπ ∈ M, ZFSet.pair π p ∈ y ∧ ZFSet.pair π fπ ∈ F ∧ w = ZFSet.pair fπ p) ∧
            (∀ π ∈ T, ∀ p ∈ E, ZFSet.pair π p ∈ y → ∀ fπ ∈ M, ZFSet.pair π fπ ∈ F → ZFSet.pair fπ p ∈ c)) := by
      intro M hT F T E hFM hTM hEM
      dsimp only [fmFT]
      simp only [Sat, FmOps.inst1, FmOps.inst2, FmOps.sat_rename]
      rw [FmOps.sat_fmIsTrans hT (by simpa [Function.comp] using hTM),
        FmOps.sat_fmIsFuncOn hT (by simpa [Function.comp] using hFM) (by simpa [Function.comp] using hTM)]
      refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
      rw [FmOps.sat_ball hT hTM]
      refine forall₂_congr fun y hy => ?_
      have hyM := hT T hTM y hy
      simp only [Sat]
      refine forall₂_congr fun c hcM => ?_
      rw [FmOps.sat_imp, FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFM])]
      refine imp_congr Iff.rfl ?_
      simp only [Sat]
      refine and_congr ?_ ?_
      · rw [FmOps.sat_ball hT (by simp [cons, hcM])]
        refine forall₂_congr fun w hw => ?_
        rw [FmOps.sat_bex hT (by simp [cons, hTM])]
        refine exists_congr fun π => and_congr_right fun hπ => ?_
        rw [FmOps.sat_bex hT (by simp [cons, hEM])]
        refine exists_congr fun p => and_congr_right fun hp => ?_
        rw [FmOps.sat_ex]
        refine exists_congr fun fπ => and_congr_right fun hfπ => ?_
        simp only [Sat, FmOps.inst3, FmOps.sat_rename]
        rw [FmOps.sat_fmApp hT (by simp [Function.comp, cons, hyM]),
          FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFM]),
          FmOps.sat_fmIsOPair hT (by simp [Function.comp, cons, hT c hcM w hw])]
        rfl
      · rw [FmOps.sat_ball hT (by simp [cons, hTM])]
        refine forall₂_congr fun π hπ => ?_
        rw [FmOps.sat_ball hT (by simp [cons, hEM])]
        refine forall₂_congr fun p hp => ?_
        rw [FmOps.sat_imp, FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp hT (by simp [Function.comp, cons, hyM])]
        refine imp_congr Iff.rfl (forall₂_congr fun fπ hfπ => ?_)
        rw [FmOps.sat_imp, FmOps.inst3, FmOps.sat_rename, FmOps.inst3, FmOps.sat_rename,
          FmOps.sat_fmApp hT (by simp [Function.comp, cons, hFM]),
          FmOps.sat_fmApp hT (by simp [Function.comp, cons, hcM])]
        rfl
    have hFT_uniq : ∀ {M : Set ZFSet.{u}} (hT : ∀ x ∈ M, ∀ y ∈ x, y ∈ M) {F T E : ZFSet.{u}},
        F ∈ M → T ∈ M →
        (T.IsTransitive ∧ FmOps.IsFuncOn T F ∧
          ∀ y ∈ T, ∀ c ∈ M, ZFSet.pair y c ∈ F →
            (∀ w ∈ c, ∃ π ∈ T, ∃ p ∈ E, ∃ fπ ∈ M, ZFSet.pair π p ∈ y ∧ ZFSet.pair π fπ ∈ F ∧ w = ZFSet.pair fπ p) ∧
            (∀ π ∈ T, ∀ p ∈ E, ZFSet.pair π p ∈ y → ∀ fπ ∈ M, ZFSet.pair π fπ ∈ F → ZFSet.pair fπ p ∈ c)) →
        ∀ y ∈ T, ∀ c, ZFSet.pair y c ∈ F → c = filtName E y := by
      intro M hT F T E hFM _ htab y
      induction y using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
      | h y ih =>
        intro hyT c hyc
        have hcM := hT _ (hT _ (hT F hFM _ hyc) ({y, c} : ZFSet.{u}) (by simp [ZFSet.pair])) c (by simp)
        obtain ⟨h1, h2⟩ := htab.2.2 y hyT c hcM hyc
        ext w; rw [hmem_filtName]
        constructor
        · intro hwc
          obtain ⟨π, hπT, p, hpE, fπ, _, hmem, hπf, rfl⟩ := h1 w hwc
          exact ⟨π, p, hmem, hpE, by rw [ih π (pair_fst_rank_lt hmem) hπT fπ hπf]⟩
        · rintro ⟨π, p, hmem, hpE, rfl⟩
          have hπT : π ∈ T := htab.1.mem_trans (by simp : π ∈ ({π} : ZFSet.{u}))
            (htab.1.mem_trans (by simp [ZFSet.pair] : ({π} : ZFSet.{u}) ∈ ZFSet.pair π p)
              (htab.1.mem_trans hmem hyT))
          obtain ⟨fπ, hπf, _⟩ := htab.2.1.2 π hπT
          have hfπM := hT _ (hT _ (hT F hFM _ hπf) ({π, fπ} : ZFSet.{u}) (by simp [ZFSet.pair])) fπ (by simp)
          have heq := ih π (pair_fst_rank_lt hmem) hπT fπ hπf
          exact heq ▸ h2 π hπT p hpE hmem fπ hfπM hπf
    intro E hEM σ hσM
    let q : Fm := FmOps.ex (FmOps.ex (FmOps.ex
      (.and (.mem 4 1) (.and (FmOps.inst3 2 1 3 fmFT) (FmOps.inst3 2 4 0 FmOps.fmApp)))))
    have huniv : ∀ w : ℕ → ZFSet.{u}, Sat Set.univ q w := by
      intro w; dsimp only [q]
      let T := ZFSet.vonNeumann (Order.succ (w 1).rank)
      let F := ZFSet.range fun y : T => ZFSet.pair y.1 (filtName (w 0) y.1)
      have hTtr : T.IsTransitive := fun a ha b hb => by rw [ZFSet.mem_vonNeumann] at ha ⊢; exact (ZFSet.rank_lt_of_mem hb).trans ha
      rw [FmOps.sat_ex]; refine ⟨F, trivial, ?_⟩
      rw [FmOps.sat_ex]; refine ⟨T, trivial, ?_⟩
      rw [FmOps.sat_ex]; refine ⟨filtName (w 0) (w 1), trivial, ZFSet.mem_vonNeumann_succ _, ?_, ?_⟩
      · rw [FmOps.inst3, FmOps.sat_rename]
        have hc : (cons (filtName (w 0) (w 1)) (cons T (cons F w)) ∘ fun k => match k with | 0 => 2 | 1 => 1 | _ => 3) =
            (fun k => match k with | 0 => F | 1 => T | _ => w 0) := by funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
        rw [hc, hsat_FT trans_univ trivial trivial trivial]
        refine ⟨hTtr, ⟨fun p hp => by obtain ⟨⟨y, hy⟩, rfl⟩ := ZFSet.mem_range.mp hp; exact ⟨y, hy, filtName (w 0) y, rfl⟩,
          fun y hy => ⟨filtName (w 0) y, ZFSet.mem_range.mpr ⟨⟨y, hy⟩, rfl⟩, fun c hc => by
            obtain ⟨⟨y', _⟩, he⟩ := ZFSet.mem_range.mp hc; obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he; subst e1; exact e2.symm⟩⟩,
          fun y hy c _ hyc => by
            obtain ⟨⟨y', _⟩, he⟩ := ZFSet.mem_range.mp hyc; obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he; subst e1; subst e2
            refine ⟨fun u hu => ?_, fun π hπ p hp hmem fπ _ hπf => ?_⟩
            · obtain ⟨π, p, hmem, hpE, rfl⟩ := (hmem_filtName (w 0) y' u).mp hu
              have hπT : π ∈ T := hTtr.mem_trans (by simp : π ∈ ({π} : ZFSet.{u}))
                (hTtr.mem_trans (by simp [ZFSet.pair] : ({π} : ZFSet.{u}) ∈ ZFSet.pair π p) (hTtr.mem_trans hmem hy))
              exact ⟨π, hπT, p, hpE, filtName (w 0) π, trivial, hmem, ZFSet.mem_range.mpr ⟨⟨π, hπT⟩, rfl⟩, rfl⟩
            · obtain ⟨⟨π', _⟩, he'⟩ := ZFSet.mem_range.mp hπf; obtain ⟨e1', e2'⟩ := ZFSet.pair_inj.mp he'; subst e1'; subst e2'
              exact (hmem_filtName (w 0) y' _).mpr ⟨π', p, hmem, hp, rfl⟩⟩
      · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp trans_univ trivial]
        exact ZFSet.mem_range.mpr ⟨⟨w 1, ZFSet.mem_vonNeumann_succ _⟩, rfl⟩
    have hm := em.sat_of_univ (v := fun k => match k with | 0 => E | _ => σ) (fun k => by cases k with | zero => exact hEM | succ _ => exact hσM) huniv
    dsimp only [q] at hm
    rw [FmOps.sat_ex] at hm; rcases hm with ⟨F, hFM, hm⟩
    rw [FmOps.sat_ex] at hm; rcases hm with ⟨T, hTM, hm⟩
    rw [FmOps.sat_ex] at hm; rcases hm with ⟨c, hcM, hσT, htab, happ⟩
    rw [FmOps.inst3, FmOps.sat_rename] at htab
    have hc : (cons c (cons T (cons F fun k => match k with | 0 => E | _ => σ)) ∘ fun k => match k with | 0 => 2 | 1 => 1 | _ => 3) =
        (fun k => match k with | 0 => F | 1 => T | _ => E) := by funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc, hsat_FT em.zfc.trans hFM hTM hEM] at htab
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hFM])] at happ
    simp only [Function.comp, cons] at hσT happ
    exact (hFT_uniq em.zfc.trans hFM hTM htab σ hσT c happ) ▸ hcM
  have hext_Go_sub : ∀ {o}, o ∈ em.M → o.IsOrdinal →
      extModel em.M (G.sep (· ∈ stageE em o)) ⊆ extModel em.M G := by
    rintro o hoM ho z ⟨σ, hσM, rfl⟩
    exact ⟨filtName (stageE em o) σ, hfiltName_mem (stageE em o) (stage_mem em hoM ho).2.1 σ hσM, hval_filtName _ σ⟩
  have hcomb_class : ∀ {β r q}, β ∈ em.M → β.IsOrdinal → r ∈ stageE em β → q ∈ classE em →
      combineE β r q ∈ classE em := fun {β r q} hβM hβ hr ⟨oq, hoqM, hoq, hqoq⟩ =>
    ⟨ordMax β oq, ordMax_mem em hβM hoqM, ordMax_isOrdinal hβ hoq,
      combineE_mem_stageE em hβM hβ (ordMax_mem em hβM hoqM) (ordMax_isOrdinal hβ hoq)
        (subset_ordMax_left β oq) hr
        (stageE_mono em hoqM hoq (ordMax_mem em hβM hoqM) (ordMax_isOrdinal hβ hoq) (subset_ordMax_right β oq) hqoq)⟩
  have hmeet_tail : ∀ (β S : ZFSet.{u}) (φR : Fm) (wR : ℕ → ZFSet.{u}),
      β ∈ em.M → β.IsOrdinal → S ∈ em.M → S ⊆ ZFSet.prod (stageV em β) (stageE em β) →
      (∀ n, wR n ∈ em.M) →
      (∀ s ∈ S, ∀ q1 ∈ classE em, (∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ q1 → a = ∅) →
        ∀ q2 ∈ classE em, (∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ q2 → a = ∅) →
        leE q2 q1 → Sat em.M φR (cons s (cons q1 wR)) → Sat em.M φR (cons s (cons q2 wR))) →
      ∃ qstar ∈ G, qstar ∈ classE em ∧ (∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ qstar → a = ∅) ∧
        ∀ s ∈ S, Sat em.M φR (cons s (cons qstar wR)) ∨
          ∀ q' ∈ classE em, (∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ q' → a = ∅) → leE q' qstar →
            ¬ Sat em.M φR (cons s (cons q' wR)) := by
    intro β S φR wR hβM hβ hSM hSsub hwRM hmonoR
    let wD : ℕ → ZFSet.{u} := cons S (cons β (cons omegaZF (cons twoZF wR)))
    have hwDM : ∀ n, wD n ∈ em.M := fun n => by
      cases n with | zero => exact hSM | succ n => cases n with | zero => exact hβM | succ n => cases n with | zero => exact em.zfc.infinity | succ n => cases n with | zero => exact twoZF_mem em | succ k => exact hwRM k
    -- Under `cons q (cons p wD)`: 0 = q, 1 = p, 2 = S, 3 = β, 4 = ω, 5 = two, n + 6 = wR n
    let fmD : Fm := FmOps.ex (.and (fmInTail 0 3 4 5)
      (.and (FmOps.inst2 1 0 fmLeERaw)
        (FmOps.ball 2 (FmOps.or
          (FmOps.rename (fun k => match k with | 0 => 0 | 1 => 1 | n + 2 => n + 7) φR)
          (.all (FmOps.imp (.and (fmInTail 0 5 6 7) (FmOps.inst2 0 2 fmLeERaw))
            (.neg (FmOps.rename (fun k => match k with | 0 => 1 | 1 => 0 | n + 2 => n + 8) φR))))))))
    have hD_dense : ∀ p ∈ classE em, ∃ p' ∈ classE em, leE p' p ∧ Sat em.M fmD (cons p' wD) := by
      intro p hpE
      obtain ⟨hq0E, hq0t, hpq0⟩ := zeroBelow_mem_classE em hβM hβ hpE
      obtain ⟨qstar, hqstarE, hqstart, hqstar_q0, hdec⟩ :=
        master_closure_lemma em φR hβM hβ hSM hSsub hq0E hq0t hwRM hmonoR
      obtain ⟨op, hopM, hop, hpop⟩ := hpE
      have htr : truncE β p ∈ stageE em β := truncE_mem_stageE em hβM hβ hopM hop hpop
      have htr_dom := stageE_dom_subset em hβM hβ htr
      let p' := combineE β (truncE β p) qstar
      have hp'E : p' ∈ classE em := hcomb_class hβM hβ htr hqstarE
      have hp'M := af.P_sub hp'E
      have hqstarM := af.P_sub hqstarE
      have hp'p : leE p' p := by
        intro ξ a hpa ha
        by_cases hξ : ξ ∈ β
        · exact ⟨a, (pair_mem_combineE htr_dom).mpr (Or.inl ⟨hξ, pair_mem_truncE.mpr ⟨hpa, hξ⟩⟩), subset_rfl⟩
        · have h0_dom : ∀ η b, ZFSet.pair η b ∈ (∅ : ZFSet.{u}) → η ∈ β := fun _ _ h => (ZFSet.notMem_empty _ h).elim
          have hq0a : ZFSet.pair ξ a ∈ zeroBelow β p := (pair_mem_combineE h0_dom).mpr (Or.inr (Or.inr ⟨hξ, hpa⟩))
          obtain ⟨b, hqb, hab⟩ := hqstar_q0 ξ a hq0a ha
          exact ⟨b, (pair_mem_combineE htr_dom).mpr (Or.inr (Or.inr ⟨hξ, hqb⟩)), hab⟩
      have hp'q : leE p' qstar := by
        intro ξ a hqa ha
        by_cases hξ : ξ ∈ β
        · exact (ha (hqstart ξ hξ a hqa)).elim
        · exact ⟨a, (pair_mem_combineE htr_dom).mpr (Or.inr (Or.inr ⟨hξ, hqa⟩)), subset_rfl⟩
      refine ⟨p', hp'E, hp'p, ?_⟩
      dsimp only [fmD]
      rw [FmOps.sat_ex]
      refine ⟨qstar, hqstarM, ?_, ?_, ?_⟩
      · dsimp only [fmInTail]; simp only [Sat]
        refine ⟨?_, ?_⟩
        · rw [FmOps.inst3, FmOps.sat_rename]
          have hc : (cons qstar (cons p' wD) ∘ fun k => match k with | 0 => 0 | 1 => 4 | _ => 5) =
              cons qstar (fun k => match k with | 0 => omegaZF | _ => twoZF) := by
            funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
          rw [hc, sat_fmInClassE em hqstarM]; exact hqstarE
        · rw [FmOps.sat_ball em.zfc.trans (by simp [cons, wD, hβM])]
          intro ξ hξ a haM
          rw [FmOps.sat_imp, FmOps.inst3, FmOps.inst1, FmOps.sat_rename, FmOps.sat_rename,
            FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hqstarM]),
            FmOps.sat_fmIsEmpty em.zfc.trans (by simp [Function.comp, cons, haM])]
          exact hqstart ξ hξ a
      · rw [FmOps.inst2, FmOps.sat_rename]
        have hc : (cons qstar (cons p' wD) ∘ fun k => match k with | 0 => 1 | _ => 0) =
            (fun k => match k with | 0 => p' | _ => qstar) := by funext k; cases k <;> rfl
        rw [hc, sat_fmLeERaw em.zfc.trans hp'M hqstarM]; exact hp'q
      · rw [FmOps.sat_ball em.zfc.trans (by simp [cons, wD, hSM])]
        intro s hs
        rw [FmOps.sat_or]
        rcases hdec s hs with hl | hr
        · left; rw [FmOps.sat_rename]
          have hc : (cons s (cons qstar (cons p' wD)) ∘ fun k => match k with | 0 => 0 | 1 => 1 | n + 2 => n + 7) =
              cons s (cons qstar wR) := by funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
          rwa [hc]
        · right; intro q' hq'M
          rw [FmOps.sat_imp]
          rintro ⟨hq't, hq'le⟩ hsat'
          dsimp only [fmInTail] at hq't; rcases hq't with ⟨hq'c, hq'b⟩
          rw [FmOps.inst3, FmOps.sat_rename] at hq'c
          have hc0 : (cons q' (cons s (cons qstar (cons p' wD))) ∘ fun k => match k with | 0 => 0 | 1 => 6 | _ => 7) =
              cons q' (fun k => match k with | 0 => omegaZF | _ => twoZF) := by
            funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
          rw [hc0, sat_fmInClassE em hq'M] at hq'c
          rw [FmOps.sat_ball em.zfc.trans (by simp [cons, wD, hβM])] at hq'b
          have hq'tail : ∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ q' → a = ∅ := fun ξ hξ a ha => by
            have haM := em.zfc.trans _ (em.zfc.trans _ (em.zfc.trans q' hq'M _ ha) ({ξ, a} : ZFSet.{u}) (by simp [ZFSet.pair])) a (by simp)
            have h1 := hq'b ξ hξ a haM
            rw [FmOps.sat_imp, FmOps.inst3, FmOps.inst1, FmOps.sat_rename, FmOps.sat_rename,
              FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hq'M]),
              FmOps.sat_fmIsEmpty em.zfc.trans (by simp [Function.comp, cons, haM])] at h1
            exact h1 ha
          rw [FmOps.inst2, FmOps.sat_rename] at hq'le
          have hcle : (cons q' (cons s (cons qstar (cons p' wD))) ∘ fun k => match k with | 0 => 0 | _ => 2) =
              (fun k => match k with | 0 => q' | _ => qstar) := by funext k; cases k <;> rfl
          rw [hcle, sat_fmLeERaw em.zfc.trans hq'M hqstarM] at hq'le
          rw [FmOps.sat_rename] at hsat'
          have hc1 : (cons q' (cons s (cons qstar (cons p' wD))) ∘ fun k => match k with | 0 => 1 | 1 => 0 | n + 2 => n + 8) =
              cons s (cons q' wR) := by funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
          rw [hc1] at hsat'
          exact hr q' hq'c hq'tail hq'le hsat'
    obtain ⟨p0, hp0G, hp0d⟩ := hG.meets_def fmD wD hwDM hD_dense
    dsimp only [fmD] at hp0d
    rw [FmOps.sat_ex] at hp0d
    rcases hp0d with ⟨qstar, hqstarM, htstar, hp0q, hdec_sat⟩
    dsimp only [fmInTail] at htstar; rcases htstar with ⟨hqstarE, hqstart_sat⟩
    rw [FmOps.inst3, FmOps.sat_rename] at hqstarE
    have hcq0 : (cons qstar (cons p0 wD) ∘ fun k => match k with | 0 => 0 | 1 => 4 | _ => 5) =
        cons qstar (fun k => match k with | 0 => omegaZF | _ => twoZF) := by
      funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hcq0, sat_fmInClassE em hqstarM] at hqstarE
    rw [FmOps.sat_ball em.zfc.trans (by simp [cons, wD, hβM])] at hqstart_sat
    have hqstart : ∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ qstar → a = ∅ := fun ξ hξ a ha => by
      have haM := em.zfc.trans _ (em.zfc.trans _ (em.zfc.trans qstar hqstarM _ ha) ({ξ, a} : ZFSet.{u}) (by simp [ZFSet.pair])) a (by simp)
      have h1 := hqstart_sat ξ hξ a haM
      rw [FmOps.sat_imp, FmOps.inst3, FmOps.inst1, FmOps.sat_rename, FmOps.sat_rename,
        FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hqstarM]),
        FmOps.sat_fmIsEmpty em.zfc.trans (by simp [Function.comp, cons, haM])] at h1
      exact h1 ha
    have hp0M : p0 ∈ em.M := af.P_sub (hG.sub p0 hp0G)
    rw [FmOps.inst2, FmOps.sat_rename] at hp0q
    have hcpq : (cons qstar (cons p0 wD) ∘ fun k => match k with | 0 => 1 | _ => 0) =
        (fun k => match k with | 0 => p0 | _ => qstar) := by funext k; cases k <;> rfl
    rw [hcpq, sat_fmLeERaw em.zfc.trans hp0M hqstarM] at hp0q
    have hqstarG : qstar ∈ G := hG.up p0 hp0G qstar hqstarE hp0q
    refine ⟨qstar, hqstarG, hqstarE, hqstart, fun s hs => ?_⟩
    rw [FmOps.sat_ball em.zfc.trans (by simp [cons, wD, hSM])] at hdec_sat
    have hd := hdec_sat s hs
    rw [FmOps.sat_or] at hd
    rcases hd with hl | hr
    · left; rw [FmOps.sat_rename] at hl
      have hc : (cons s (cons qstar (cons p0 wD)) ∘ fun k => match k with | 0 => 0 | 1 => 1 | n + 2 => n + 7) =
          cons s (cons qstar wR) := by funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
      rwa [hc] at hl
    · right; intro q' hq'E hq't hq'le hsat'
      have hq'M := af.P_sub hq'E
      have h1 := hr q' hq'M
      rw [FmOps.sat_imp] at h1
      apply h1 ⟨?_, ?_⟩
      · rw [FmOps.sat_rename]
        have hc : (cons q' (cons s (cons qstar (cons p0 wD))) ∘ fun k => match k with | 0 => 1 | 1 => 0 | n + 2 => n + 8) =
            cons s (cons q' wR) := by funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
        rwa [hc]
      · dsimp only [fmInTail]; simp only [Sat]
        refine ⟨?_, ?_⟩
        · rw [FmOps.inst3, FmOps.sat_rename]
          have hc : (cons q' (cons s (cons qstar (cons p0 wD))) ∘ fun k => match k with | 0 => 0 | 1 => 6 | _ => 7) =
              cons q' (fun k => match k with | 0 => omegaZF | _ => twoZF) := by funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
          rw [hc, sat_fmInClassE em hq'M]; exact hq'E
        · rw [FmOps.sat_ball em.zfc.trans (by simp [cons, wD, hβM])]
          intro ξ hξ a haM
          rw [FmOps.sat_imp, FmOps.inst3, FmOps.inst1, FmOps.sat_rename, FmOps.sat_rename,
            FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hq'M]),
            FmOps.sat_fmIsEmpty em.zfc.trans (by simp [Function.comp, cons, haM])]
          exact hq't ξ hξ a
      · rw [FmOps.inst2, FmOps.sat_rename]
        have hc : (cons q' (cons s (cons qstar (cons p0 wD))) ∘ fun k => match k with | 0 => 0 | _ => 2) =
            (fun k => match k with | 0 => q' | _ => qstar) := by funext k; cases k <;> rfl
        rw [hc, sat_fmLeERaw em.zfc.trans hq'M hqstarM]; exact hq'le
  -- Bounded Separation in `extModel em.M G` (returns `bdot ⊆ prod (⋃₀ ⋃₀ τ) (stageE em β)`!)
  have hsep_bounded : ∀ (p : Fm) (v : ℕ → ZFSet.{u}), (∀ n, v n ∈ extModel em.M G) →
      ∀ {τ β : ZFSet.{u}}, τ ∈ em.M → β ∈ em.M → β.IsOrdinal → τ ∈ stageV em β →
      ∃ bdot ∈ em.M, bdot ⊆ ZFSet.prod (⋃₀ ⋃₀ τ) (stageE em β) ∧
        ∀ y, y ∈ val G bdot ↔ y ∈ val G τ ∧ Sat (extModel em.M G) p (cons y v) := by
    intro φ v hv τ β hτM hβM hβ hτV
    let vdot : ℕ → ZFSet.{u} := fun n => Classical.choose (hv n)
    have hvdotM : ∀ n, vdot n ∈ em.M := fun n => (Classical.choose_spec (hv n)).1
    have hvdot_val : ∀ n, val G (vdot n) = v n := fun n => (Classical.choose_spec (hv n)).2
    let dom : ZFSet.{u} := ⋃₀ ⋃₀ τ
    have hdomM : dom ∈ em.M := em.zfc.union _ (em.zfc.union _ hτM)
    have hdomV : dom ⊆ stageV em β := fun π hπ => by
      have hτr := ((mem_stageV_iff em hβM hβ τ).mp hτV).2
      have hπr : π.rank < τ.rank := (ZFSet.rank_lt_of_mem hπ).trans_le ((ZFSet.rank_sUnion_le _).trans (ZFSet.rank_sUnion_le τ))
      exact (mem_stageV_iff em hβM hβ π).mpr ⟨em.zfc.trans _ hdomM π hπ, hπr.trans hτr⟩
    let Eβ := stageE em β
    have hEβM := (stage_mem em hβM hβ).2.1
    let S := ZFSet.prod dom Eβ
    have hSM := em.prod_mem hdomM hEβM
    have hSsub : S ⊆ ZFSet.prod (stageV em β) Eβ := fun z hz => by
      obtain ⟨π, hπ, r, hr, rfl⟩ := ZFSet.mem_prod.mp hz
      exact ZFSet.pair_mem_prod.mpr ⟨hdomV hπ, hr⟩
    let ψ : Fm := .and (.mem 0 1) (FmOps.rename (fun k => match k with | 0 => 0 | n + 1 => n + 2) φ)
    let wR : ℕ → ZFSet.{u} := cons β (cons dom (cons Eβ (interleave (cons τ vdot) af.params)))
    have hwRM : ∀ n, wR n ∈ em.M := fun n => by
      cases n with | zero => exact hβM | succ n => cases n with | zero => exact hdomM | succ n => cases n with | zero => exact hEβM | succ m =>
        dsimp only [wR, cons, interleave]; split_ifs
        · cases m / 2 <;> simp [cons, hτM, hvdotM]
        · exact af.params_mem _
    let renSep : ℕ → ℕ
      | 0 => 0
      | 1 => 2
      | m + 2 => swapAdj (m + 2) + 6
    have hrenSep : ∀ c r π s q,
        (cons c (cons r (cons π (cons s (cons q wR)))) ∘ renSep) =
        cons c (interleave (cons π (cons τ vdot)) af.params) := by
      intro c r π s q
      funext k
      cases k with
      | zero => rfl
      | succ k => cases k with
        | zero => rfl
        | succ m =>
          simp only [Function.comp, renSep, swapAdj, cons, wR, interleave]
          by_cases hm : (m + 2) % 2 = 0
          · have h1 : (m + 1) % 2 ≠ 0 := by omega
            have h2 : (m + 1) / 2 = m / 2 := by omega
            simp [hm, h1, h2]
          · have h1 : (m + 1) % 2 = 0 := by omega
            simp only [hm, ↓reduceIte, h1]
            cases m with
            | zero => omega
            | succ m' =>
              have hm1 : m' % 2 = 0 := by omega
              have hm2 : (m' + 1 + 1) / 2 = m' / 2 + 1 := by omega
              have hsub : m' + 1 + 2 - 1 = m' + 2 := by omega
              rw [hsub]; simp [hm1, hm2]
    let φR : Fm := FmOps.bex 3 (FmOps.bex 5
      (.and (FmOps.inst3 2 1 0 FmOps.fmIsOPair)
        (FmOps.ex (.and (FmOps.inst4 0 5 1 4 fmCombineE)
          (FmOps.rename renSep (af.forcesFm ψ))))))
    have hsat_φR : ∀ s ∈ S, ∀ q ∈ classE em, (∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ q → a = ∅) →
        (Sat em.M φR (cons s (cons q wR)) ↔
          ∃ π ∈ dom, ∃ r ∈ Eβ, s = ZFSet.pair π r ∧ af.Forces (combineE β r q) ψ (cons π (cons τ vdot))) := by
      intro s hsS q hqE _
      have hsM := em.zfc.trans S hSM s hsS
      have hqM := af.P_sub hqE
      dsimp only [φR]
      rw [FmOps.sat_bex em.zfc.trans (by simp [cons, wR, hdomM])]
      refine exists_congr fun π => and_congr_right fun hπ => ?_
      have hπM := em.zfc.trans dom hdomM π hπ
      rw [FmOps.sat_bex em.zfc.trans (by simpa [cons, wR] using hEβM)]
      refine exists_congr fun r => and_congr_right fun hr => ?_
      have hrM := em.zfc.trans Eβ hEβM r hr
      have hr_dom := stageE_dom_subset em hβM hβ hr
      simp only [Sat]
      refine and_congr (by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hsM])]; rfl) ?_
      rw [FmOps.sat_ex]
      have hcombE : combineE β r q ∈ classE em := hcomb_class hβM hβ hr hqE
      have hcombM := af.P_sub hcombE
      constructor
      · rintro ⟨c, hcM, hceq, hfc⟩
        rw [FmOps.inst4, FmOps.sat_rename] at hceq
        have hc1 : (cons c (cons r (cons π (cons s (cons q wR)))) ∘ fun k => match k with | 0 => 0 | 1 => 5 | 2 => 1 | _ => 4) =
            (fun k => match k with | 0 => c | 1 => β | 2 => r | _ => q) := by
          funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
        rw [hc1, sat_fmCombineE em.zfc.trans em.empty_mem hcM hβM hrM hqM hr_dom] at hceq
        subst hceq
        rw [FmOps.sat_rename, hrenSep,
          af.sat_forcesFm ψ hcM (fun n => by cases n with | zero => exact hπM | succ n => cases n with | zero => exact hτM | succ k => exact hvdotM k)] at hfc
        exact hfc.2
      · intro hf
        refine ⟨combineE β r q, hcombM, ?_, ?_⟩
        · rw [FmOps.inst4, FmOps.sat_rename]
          have hc1 : (cons (combineE β r q) (cons r (cons π (cons s (cons q wR)))) ∘ fun k => match k with | 0 => 0 | 1 => 5 | 2 => 1 | _ => 4) =
              (fun k => match k with | 0 => combineE β r q | 1 => β | 2 => r | _ => q) := by
            funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
          rw [hc1, sat_fmCombineE em.zfc.trans em.empty_mem hcombM hβM hrM hqM hr_dom]
        · rw [FmOps.sat_rename, hrenSep,
            af.sat_forcesFm ψ hcombM (fun n => by cases n with | zero => exact hπM | succ n => cases n with | zero => exact hτM | succ k => exact hvdotM k)]
          exact ⟨hcombE, hf⟩
    have hmonoR : ∀ s ∈ S, ∀ q1 ∈ classE em, (∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ q1 → a = ∅) →
        ∀ q2 ∈ classE em, (∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ q2 → a = ∅) →
        leE q2 q1 → Sat em.M φR (cons s (cons q1 wR)) → Sat em.M φR (cons s (cons q2 wR)) := by
      intro s hs q1 hq1E hq1t q2 hq2E hq2t hle hs1
      rw [hsat_φR s hs q1 hq1E hq1t] at hs1
      rw [hsat_φR s hs q2 hq2E hq2t]
      obtain ⟨π, hπ, r, hr, rfl, hf1⟩ := hs1
      have hπM := em.zfc.trans dom hdomM π hπ
      have hr_dom := stageE_dom_subset em hβM hβ hr
      have hle_comb : leE (combineE β r q2) (combineE β r q1) := by
        intro ξ a h1 ha
        rcases (pair_mem_combineE hr_dom).mp h1 with ⟨hξ, har⟩ | ⟨_, _, _, rfl⟩ | ⟨hnot, haq1⟩
        · exact ⟨a, (pair_mem_combineE hr_dom).mpr (Or.inl ⟨hξ, har⟩), subset_rfl⟩
        · exact (ha rfl).elim
        · obtain ⟨b, hbq2, hab⟩ := hle ξ a haq1 ha
          exact ⟨b, (pair_mem_combineE hr_dom).mpr (Or.inr (Or.inr ⟨hnot, hbq2⟩)), hab⟩
      exact ⟨π, hπ, r, hr, rfl, af.forces_mono (hcomb_class hβM hβ hr hq1E) (hcomb_class hβM hβ hr hq2E) hle_comb ψ
        (fun n => by cases n with | zero => exact hπM | succ n => cases n with | zero => exact hτM | succ k => exact hvdotM k) hf1⟩
    obtain ⟨qstar, hqstarG, hqstarE, hqstart, hdec_star⟩ := hmeet_tail β S φR wR hβM hβ hSM hSsub hwRM hmonoR
    have hqstarM := af.P_sub hqstarE
    obtain ⟨bdot, hbdotM, hbdot_spec⟩ := em.zfc.separation φR (cons qstar wR)
      (fun n => by cases n with | zero => exact hqstarM | succ k => exact hwRM k) S hSM
    refine ⟨bdot, hbdotM, fun z hz => (hbdot_spec z).mp hz |>.1, fun y => ?_⟩
    rw [mem_val]
    constructor
    · rintro ⟨π, r, hrG, hmem, rfl⟩
      obtain ⟨hprS, hsatR⟩ := (hbdot_spec _).mp hmem
      obtain ⟨π', hπ', r', hr', heq, hf⟩ := (hsat_φR _ hprS qstar hqstarE hqstart).mp hsatR
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
      have hπM := em.zfc.trans dom hdomM π hπ'
      obtain ⟨p_com, hp_comG, hcr, hcq⟩ := hG.compat r hrG qstar hqstarG
      have hr_dom := stageE_dom_subset em hβM hβ hr'
      have hcombE : combineE β r qstar ∈ classE em := hcomb_class hβM hβ hr' hqstarE
      have hpc_comb : leE p_com (combineE β r qstar) := by
        intro ξ a hca ha
        rcases (pair_mem_combineE hr_dom).mp hca with ⟨_, har⟩ | ⟨_, _, _, rfl⟩ | ⟨_, haq⟩
        · exact hcr ξ a har ha
        · exact (ha rfl).elim
        · exact hcq ξ a haq ha
      have hcombG : combineE β r qstar ∈ G := hG.up p_com hp_comG _ hcombE hpc_comb
      have hsatψ := (af.truth_lemma ψ (fun n => by cases n with | zero => exact hπM | succ n => cases n with | zero => exact hτM | succ k => exact hvdotM k)).mpr ⟨_, hcombG, hf⟩
      change Sat (extModel em.M G) ψ (fun n => val G (cons π (cons τ vdot) n)) at hsatψ
      dsimp only [ψ] at hsatψ
      simp only [Sat, FmOps.sat_rename] at hsatψ
      have hc : (fun n => val G (cons π (cons τ vdot) n)) ∘ (fun k => match k with | 0 => 0 | n + 1 => n + 2) =
          cons (val G π) v := by funext n; cases n with | zero => rfl | succ k => simp [Function.comp, cons, hvdot_val]
      rw [hc] at hsatψ
      exact hsatψ
    · rintro ⟨hyτ, hsatφ⟩
      obtain ⟨π, s, _, hmem, rfl⟩ := mem_val.mp hyτ
      have hπdom := pair_fst_mem_sUnion_sUnion hmem
      have hπM := em.zfc.trans dom hdomM π hπdom
      have hsatψ : Sat (extModel em.M G) ψ (fun n => val G (cons π (cons τ vdot) n)) := by
        dsimp only [ψ]; simp only [Sat, FmOps.sat_rename]
        have hc : (fun n => val G (cons π (cons τ vdot) n)) ∘ (fun k => match k with | 0 => 0 | n + 1 => n + 2) =
            cons (val G π) v := by funext n; cases n with | zero => rfl | succ k => simp [Function.comp, cons, hvdot_val]
        rw [hc]; exact ⟨hyτ, hsatφ⟩
      obtain ⟨p, hpG, hfp⟩ := (af.truth_lemma ψ (fun n => by cases n with | zero => exact hπM | succ n => cases n with | zero => exact hτM | succ k => exact hvdotM k)).mp hsatψ
      obtain ⟨p', hp'G, hp'p, hp'q⟩ := hG.compat p hpG qstar hqstarG
      obtain ⟨op', hop'M, hop', hp'op⟩ := hG.sub p' hp'G
      let r := truncE β p'
      have hrEβ : r ∈ Eβ := truncE_mem_stageE em hβM hβ hop'M hop' hp'op
      have hrG : r ∈ G := hG.up p' hp'G r ⟨β, hβM, hβ, hrEβ⟩ (leE_truncE_self β p')
      have hr_dom := stageE_dom_subset em hβM hβ hrEβ
      let q' := zeroBelow β p'
      obtain ⟨hq'E, hq't, _⟩ := zeroBelow_mem_classE em hβM hβ (hG.sub p' hp'G)
      have hq'le : leE q' qstar := by
        intro ξ a hqa ha
        by_cases hξ : ξ ∈ β
        · exact (ha (hqstart ξ hξ a hqa)).elim
        · obtain ⟨b, hbp', hab⟩ := hp'q ξ a hqa ha
          have h0_dom : ∀ η b, ZFSet.pair η b ∈ (∅ : ZFSet.{u}) → η ∈ β := fun _ _ h => (ZFSet.notMem_empty _ h).elim
          exact ⟨b, (pair_mem_combineE h0_dom).mpr (Or.inr (Or.inr ⟨hξ, hbp'⟩)), hab⟩
      have hcomb'_le_p' : leE (combineE β r q') p' := by
        intro ξ a hpa ha
        by_cases hξ : ξ ∈ β
        · exact ⟨a, (pair_mem_combineE hr_dom).mpr (Or.inl ⟨hξ, pair_mem_truncE.mpr ⟨hpa, hξ⟩⟩), subset_rfl⟩
        · have h0_dom : ∀ η b, ZFSet.pair η b ∈ (∅ : ZFSet.{u}) → η ∈ β := fun _ _ h => (ZFSet.notMem_empty _ h).elim
          exact ⟨a, (pair_mem_combineE hr_dom).mpr (Or.inr (Or.inr ⟨hξ, (pair_mem_combineE h0_dom).mpr (Or.inr (Or.inr ⟨hξ, hpa⟩))⟩)), subset_rfl⟩
      have hfc' : af.Forces (combineE β r q') ψ (cons π (cons τ vdot)) :=
        af.forces_mono (hG.sub p hpG) (hcomb_class hβM hβ hrEβ hq'E) (leE_trans hcomb'_le_p' hp'p) ψ
          (fun n => by cases n with | zero => exact hπM | succ n => cases n with | zero => exact hτM | succ k => exact hvdotM k) hfp
      have hprS : ZFSet.pair π r ∈ S := ZFSet.pair_mem_prod.mpr ⟨hπdom, hrEβ⟩
      have hsat_star : Sat em.M φR (cons (ZFSet.pair π r) (cons qstar wR)) := by
        rcases hdec_star (ZFSet.pair π r) hprS with hl | hr
        · exact hl
        · exact (hr q' hq'E hq't hq'le ((hsat_φR _ hprS q' hq'E hq't).mpr ⟨π, hπdom, r, hrEβ, rfl, hfc'⟩)).elim
      exact ⟨π, r, hrG, (hbdot_spec _).mpr ⟨hprS, hsat_star⟩, rfl⟩
  have hsep : ∀ (p : Fm) (v : ℕ → ZFSet.{u}), (∀ n, v n ∈ extModel em.M G) → ∀ a ∈ extModel em.M G,
      ∃ b ∈ extModel em.M G, ∀ y, y ∈ b ↔ y ∈ a ∧ Sat (extModel em.M G) p (cons y v) := by
    rintro p v hv a ⟨τ, hτM, rfl⟩
    obtain ⟨β, hβM, hβ, hτV⟩ := em.exists_ord_bound hτM
    obtain ⟨bdot, hbdotM, _, hspec⟩ := hsep_bounded p v hv hτM hβM hβ hτV
    exact ⟨val G bdot, ⟨bdot, hbdotM, rfl⟩, hspec⟩
  refine
    { trans := htrans
      pairing := ?_
      union := ?_
      power := ?_
      infinity := ⟨check ∅ omegaZF, em.check_mem em.empty_mem em.zfc.infinity, val_check hG.one_mem _⟩
      separation := hsep
      replacement := ?_
      choice := ?_ }
  · -- Pairing
    rintro x ⟨τ1, hτ1, rfl⟩ y ⟨τ2, hτ2, rfl⟩
    let u := ({ZFSet.pair τ1 ∅, ZFSet.pair τ2 ∅} : ZFSet.{u})
    have huM := em.zfc.pairing _ (em.pair_mem hτ1 em.empty_mem) _ (em.pair_mem hτ2 em.empty_mem)
    refine ⟨u, huM, ?_⟩
    ext z; rw [mem_val, ZFSet.mem_pair]
    constructor
    · rintro ⟨σ, p, _, hmem, rfl⟩
      rcases ZFSet.mem_pair.mp hmem with h1 | h2
      · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h1; exact Or.inl rfl
      · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h2; exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨τ1, ∅, hG.one_mem, by simp [u], rfl⟩
      · exact ⟨τ2, ∅, hG.one_mem, by simp [u], rfl⟩
  · -- Union (reuses `isTransModelZFC_setForcing.union` on `stageE em o`!)
    rintro x ⟨τ, hτM, rfl⟩
    obtain ⟨o, hoM, ho, hτV⟩ := em.exists_ord_bound hτM
    have hτr := le_of_lt ((mem_stageV_iff em hoM ho τ).mp hτV).2
    have hZ := isTransModelZFC_setForcing em (stage_mem em hoM ho).2.1 (leE_set_mem em (stage_mem em hoM ho).2.1)
      (isPreorder_stageE em hoM ho) (isSetGeneric_trunc em hG hoM ho)
    rw [val_eq_val_trunc' em hG hoM ho τ hτr]
    exact hext_Go_sub hoM ho (hZ.union (val (G.sep (· ∈ stageE em o)) τ) ⟨τ, hτM, rfl⟩)
  · -- Power set: every subset `y ⊆ val G τ` already lives in `extModel em.M Gβ` via `hsep_bounded`!
    rintro x ⟨τ, hτM, rfl⟩
    obtain ⟨β, hβM, hβ, hτV⟩ := em.exists_ord_bound hτM
    have hτr := le_of_lt ((mem_stageV_iff em hβM hβ τ).mp hτV).2
    let Gβ := G.sep (· ∈ stageE em β)
    have hZβ := isTransModelZFC_setForcing em (stage_mem em hβM hβ).2.1 (leE_set_mem em (stage_mem em hβM hβ).2.1)
      (isPreorder_stageE em hβM hβ) (isSetGeneric_trunc em hG hβM hβ)
    obtain ⟨pw, hpwGβ, hpw_spec⟩ := hZβ.power (val Gβ τ) ⟨τ, hτM, rfl⟩
    refine ⟨pw, hext_Go_sub hβM hβ hpwGβ, fun y => ?_⟩
    rw [hpw_spec y, val_eq_val_trunc' em hG hβM hβ τ hτr]
    constructor
    · rintro ⟨hyβ, hysub⟩; exact ⟨hext_Go_sub hβM hβ hyβ, hysub⟩
    · rintro ⟨hyG, hysub⟩
      refine ⟨?_, hysub⟩
      obtain ⟨bdot, hbdotM, hbdot_sub, hbdot_spec⟩ := hsep_bounded (.mem 0 1) (fun _ => y) (fun _ => hyG) hτM hβM hβ hτV
      have hy_eq : val G bdot = y := by
        rw [← val_eq_val_trunc' em hG hβM hβ τ hτr] at hysub
        ext z; rw [hbdot_spec z]; simp only [Sat, cons]
        exact ⟨fun h => h.2, fun hz => ⟨hysub hz, hz⟩⟩
      have hval_eq : val G bdot = val Gβ bdot := by
        ext z; rw [mem_val, mem_val]
        constructor
        · rintro ⟨π, r, hrG, hmem, rfl⟩
          obtain ⟨hπdom, hrEβ⟩ := ZFSet.pair_mem_prod.mp (hbdot_sub hmem)
          have hπr : π.rank ≤ β.rank := le_of_lt (((ZFSet.rank_lt_of_mem hπdom).trans_le
            ((ZFSet.rank_sUnion_le _).trans (ZFSet.rank_sUnion_le τ))).trans_le hτr)
          exact ⟨π, r, ZFSet.mem_sep.mpr ⟨hrG, hrEβ⟩, hmem, (val_eq_val_trunc' em hG hβM hβ π hπr).symm⟩
        · rintro ⟨π, r, hrGβ, hmem, rfl⟩
          obtain ⟨hπdom, _⟩ := ZFSet.pair_mem_prod.mp (hbdot_sub hmem)
          have hπr : π.rank ≤ β.rank := le_of_lt (((ZFSet.rank_lt_of_mem hπdom).trans_le
            ((ZFSet.rank_sUnion_le _).trans (ZFSet.rank_sUnion_le τ))).trans_le hτr)
          exact ⟨π, r, (ZFSet.mem_sep.mp hrGβ).1, hmem, val_eq_val_trunc' em hG hβM hβ π hπr⟩
      exact ⟨bdot, hbdotM, hval_eq.symm.trans hy_eq⟩
  · -- Replacement (using `hmeet_tail` + bounding set via `em.sat_of_univ` + `hsep`!)
    rintro φ v hv a ⟨τ, hτM, rfl⟩ huniq
    let vdot : ℕ → ZFSet.{u} := fun n => Classical.choose (hv n)
    have hvdotM : ∀ n, vdot n ∈ em.M := fun n => (Classical.choose_spec (hv n)).1
    have hvdot_val : ∀ n, val G (vdot n) = v n := fun n => (Classical.choose_spec (hv n)).2
    obtain ⟨β, hβM, hβ, hτV⟩ := em.exists_ord_bound hτM
    let dom : ZFSet.{u} := ⋃₀ ⋃₀ τ
    have hdomM : dom ∈ em.M := em.zfc.union _ (em.zfc.union _ hτM)
    have hdomV : dom ⊆ stageV em β := fun π hπ => by
      have hτr := ((mem_stageV_iff em hβM hβ τ).mp hτV).2
      have hπr : π.rank < τ.rank := (ZFSet.rank_lt_of_mem hπ).trans_le ((ZFSet.rank_sUnion_le _).trans (ZFSet.rank_sUnion_le τ))
      exact (mem_stageV_iff em hβM hβ π).mpr ⟨em.zfc.trans _ hdomM π hπ, hπr.trans hτr⟩
    let Eβ := stageE em β
    have hEβM := (stage_mem em hβM hβ).2.1
    let S := ZFSet.prod dom Eβ
    have hSM := em.prod_mem hdomM hEβM
    have hSsub : S ⊆ ZFSet.prod (stageV em β) Eβ := fun z hz => by
      obtain ⟨π, hπ, r, hr, rfl⟩ := ZFSet.mem_prod.mp hz
      exact ZFSet.pair_mem_prod.mpr ⟨hdomV hπ, hr⟩
    let wR : ℕ → ZFSet.{u} := cons β (cons dom (cons Eβ (interleave vdot af.params)))
    have hwRM : ∀ n, wR n ∈ em.M := fun n => by
      cases n with | zero => exact hβM | succ n => cases n with | zero => exact hdomM | succ n => cases n with | zero => exact hEβM | succ m =>
        dsimp only [wR, cons, interleave]; split_ifs <;> [exact hvdotM _; exact af.params_mem _]
    let renRep : ℕ → ℕ
      | 0 => 1
      | 1 => 0
      | 2 => 10
      | 3 => 3
      | 4 => 12
      | m + 5 => if m % 2 = 0 then m + 9 else m + 13
    have hrenRep : ∀ σ c r π s q,
        (cons σ (cons c (cons r (cons π (cons s (cons q wR))))) ∘ renRep) =
        cons c (interleave (cons σ (cons π vdot)) af.params) := by
      intro σ c r π s q
      funext k
      cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => simp [Function.comp, renRep, cons, wR, interleave] | succ k => cases k with | zero => rfl | succ k => cases k with | zero => simp [Function.comp, renRep, cons, wR, interleave] | succ m =>
        simp only [Function.comp, renRep]
        by_cases hm : m % 2 = 0
        · have h1 : (m + 4) % 2 = 0 := by omega
          have h2 : (m + 4) / 2 = m / 2 + 2 := by omega
          simp [hm, h1, h2, cons, wR, interleave]
        · have h1 : (m + 4) % 2 ≠ 0 := by omega
          have h2 : (m + 4) / 2 = m / 2 + 2 := by omega
          have h3 : (m + 4) % 2 = 1 := by omega
          have h4 : (m + 13) = (m + 4) + 9 := by omega
          simp only [hm, ↓reduceIte, h4]
          simp [cons, wR, interleave, h1, h2]
    let φR : Fm := FmOps.bex 3 (FmOps.bex 5
      (.and (FmOps.inst3 2 1 0 FmOps.fmIsOPair)
        (FmOps.ex (.and (FmOps.inst4 0 5 1 4 fmCombineE)
          (FmOps.ex (FmOps.rename renRep (af.forcesFm φ)))))))
    have hsat_φR : ∀ s ∈ S, ∀ q ∈ classE em, (∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ q → a = ∅) →
        (Sat em.M φR (cons s (cons q wR)) ↔
          ∃ π ∈ dom, ∃ r ∈ Eβ, s = ZFSet.pair π r ∧ ∃ σ ∈ em.M, af.Forces (combineE β r q) φ (cons σ (cons π vdot))) := by
      intro s hsS q hqE _
      have hsM := em.zfc.trans S hSM s hsS
      have hqM := af.P_sub hqE
      dsimp only [φR]
      rw [FmOps.sat_bex em.zfc.trans (by simp [cons, wR, hdomM])]
      refine exists_congr fun π => and_congr_right fun hπ => ?_
      have hπM := em.zfc.trans dom hdomM π hπ
      rw [FmOps.sat_bex em.zfc.trans (by simpa [cons, wR] using hEβM)]
      refine exists_congr fun r => and_congr_right fun hr => ?_
      have hrM := em.zfc.trans Eβ hEβM r hr
      have hr_dom := stageE_dom_subset em hβM hβ hr
      simp only [Sat]
      refine and_congr (by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hsM])]; rfl) ?_
      rw [FmOps.sat_ex]
      have hcombE : combineE β r q ∈ classE em := hcomb_class hβM hβ hr hqE
      have hcombM := af.P_sub hcombE
      constructor
      · rintro ⟨c, hcM, hceq, hexσ⟩
        rw [FmOps.inst4, FmOps.sat_rename] at hceq
        have hc1 : (cons c (cons r (cons π (cons s (cons q wR)))) ∘ fun k => match k with | 0 => 0 | 1 => 5 | 2 => 1 | _ => 4) =
            (fun k => match k with | 0 => c | 1 => β | 2 => r | _ => q) := by
          funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
        rw [hc1, sat_fmCombineE em.zfc.trans em.empty_mem hcM hβM hrM hqM hr_dom] at hceq
        subst hceq
        rw [FmOps.sat_ex] at hexσ; rcases hexσ with ⟨σ, hσM, hfc⟩
        rw [FmOps.sat_rename, hrenRep,
          af.sat_forcesFm φ hcM (fun n => by cases n with | zero => exact hσM | succ n => cases n with | zero => exact hπM | succ k => exact hvdotM k)] at hfc
        exact ⟨σ, hσM, hfc.2⟩
      · rintro ⟨σ, hσM, hf⟩
        refine ⟨combineE β r q, hcombM, ?_, ?_⟩
        · rw [FmOps.inst4, FmOps.sat_rename]
          have hc1 : (cons (combineE β r q) (cons r (cons π (cons s (cons q wR)))) ∘ fun k => match k with | 0 => 0 | 1 => 5 | 2 => 1 | _ => 4) =
              (fun k => match k with | 0 => combineE β r q | 1 => β | 2 => r | _ => q) := by
            funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
          rw [hc1, sat_fmCombineE em.zfc.trans em.empty_mem hcombM hβM hrM hqM hr_dom]
        · rw [FmOps.sat_ex]; refine ⟨σ, hσM, ?_⟩
          rw [FmOps.sat_rename, hrenRep,
            af.sat_forcesFm φ hcombM (fun n => by cases n with | zero => exact hσM | succ n => cases n with | zero => exact hπM | succ k => exact hvdotM k)]
          exact ⟨hcombE, hf⟩
    have hmonoR : ∀ s ∈ S, ∀ q1 ∈ classE em, (∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ q1 → a = ∅) →
        ∀ q2 ∈ classE em, (∀ ξ ∈ β, ∀ a, ZFSet.pair ξ a ∈ q2 → a = ∅) →
        leE q2 q1 → Sat em.M φR (cons s (cons q1 wR)) → Sat em.M φR (cons s (cons q2 wR)) := by
      intro s hs q1 hq1E hq1t q2 hq2E hq2t hle hs1
      rw [hsat_φR s hs q1 hq1E hq1t] at hs1
      rw [hsat_φR s hs q2 hq2E hq2t]
      obtain ⟨π, hπ, r, hr, rfl, σ, hσM, hf1⟩ := hs1
      have hπM := em.zfc.trans dom hdomM π hπ
      have hr_dom := stageE_dom_subset em hβM hβ hr
      have hle_comb : leE (combineE β r q2) (combineE β r q1) := by
        intro ξ a h1 ha
        rcases (pair_mem_combineE hr_dom).mp h1 with ⟨hξ, har⟩ | ⟨_, _, _, rfl⟩ | ⟨hnot, haq1⟩
        · exact ⟨a, (pair_mem_combineE hr_dom).mpr (Or.inl ⟨hξ, har⟩), subset_rfl⟩
        · exact (ha rfl).elim
        · obtain ⟨b, hbq2, hab⟩ := hle ξ a haq1 ha
          exact ⟨b, (pair_mem_combineE hr_dom).mpr (Or.inr (Or.inr ⟨hnot, hbq2⟩)), hab⟩
      exact ⟨π, hπ, r, hr, rfl, σ, hσM, af.forces_mono (hcomb_class hβM hβ hr hq1E) (hcomb_class hβM hβ hr hq2E) hle_comb φ
        (fun n => by cases n with | zero => exact hσM | succ n => cases n with | zero => exact hπM | succ k => exact hvdotM k) hf1⟩
    obtain ⟨qstar, hqstarG, hqstarE, hqstart, hdec_star⟩ := hmeet_tail β S φR wR hβM hβ hSM hSsub hwRM hmonoR
    have hqstarM := af.P_sub hqstarE
    -- Now bound witness names `σ` across `(π, r) ∈ dom × Eβ` at fixed `qstar` via `em.sat_of_univ`!
    let renB2 : ℕ → ℕ
      | 0 => 0
      | 1 => 1
      | 2 => 10
      | 3 => 3
      | 4 => 12
      | m + 5 => if m % 2 = 0 then m + 9 else m + 13
    have hrenB2_ne4 : ∀ k, renB2 k ≠ 4 := fun k => by
      cases k with | zero => decide | succ k => cases k with | zero => decide | succ k => cases k with | zero => decide | succ k => cases k with | zero => decide | succ k => cases k with | zero => decide | succ m =>
        dsimp only [renB2]; split_ifs <;> omega
    let Fφ : Fm := FmOps.ex (.and (FmOps.inst4 0 7 2 8 fmCombineE) (FmOps.rename renB2 (af.forcesFm φ)))
    let qBound : Fm := FmOps.ex (FmOps.ball 1 (FmOps.ball 3 (FmOps.imp (FmOps.ex Fφ) (FmOps.bex 2 Fφ))))
    have huniv_bound : ∀ u_v : ℕ → ZFSet.{u}, Sat Set.univ qBound u_v := by
      intro u_v; dsimp only [qBound]; rw [FmOps.sat_ex]
      have hFφ_indep : ∀ σ r π B1 B2,
          Sat Set.univ Fφ (cons σ (cons r (cons π (cons B1 u_v)))) ↔
          Sat Set.univ Fφ (cons σ (cons r (cons π (cons B2 u_v)))) := by
        intro σ r π B1 B2
        dsimp only [Fφ]; rw [FmOps.sat_ex, FmOps.sat_ex]
        refine exists_congr fun c => and_congr_right fun _ => ?_
        simp only [Sat, FmOps.inst4, FmOps.sat_rename]
        have heq1 : (cons c (cons σ (cons r (cons π (cons B1 u_v)))) ∘ fun k => match k with | 0 => 0 | 1 => 7 | 2 => 2 | _ => 8) =
            (cons c (cons σ (cons r (cons π (cons B2 u_v)))) ∘ fun k => match k with | 0 => 0 | 1 => 7 | 2 => 2 | _ => 8) := by
          funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
        have heq2 : (cons c (cons σ (cons r (cons π (cons B1 u_v)))) ∘ renB2) =
            (cons c (cons σ (cons r (cons π (cons B2 u_v)))) ∘ renB2) := by
          funext k
          have hne := hrenB2_ne4 k
          simp only [Function.comp]
          generalize renB2 k = idx at hne ⊢
          cases idx with | zero => rfl | succ idx => cases idx with | zero => rfl | succ idx => cases idx with | zero => rfl | succ idx => cases idx with | zero => rfl | succ idx => cases idx with | zero => exact (hne rfl).elim | succ _ => rfl
        rw [heq1, heq2]
      let Pset := ZFSet.prod (u_v 0) (u_v 1)
      let pick : Pset → ZFSet.{u} := fun z =>
        open Classical in
        if h : ∃ π r σ, z.1 = ZFSet.pair π r ∧
            Sat Set.univ Fφ (cons σ (cons r (cons π (cons ∅ u_v)))) then
          Classical.choose (Classical.choose_spec (Classical.choose_spec h))
        else ∅
      let B : ZFSet.{u} := ZFSet.range pick
      refine ⟨B, trivial, ?_⟩
      rw [FmOps.sat_ball trans_univ trivial]; intro π hπ
      rw [FmOps.sat_ball trans_univ trivial]; intro r hr
      rw [FmOps.sat_imp, FmOps.sat_ex, FmOps.sat_bex trans_univ trivial]
      rintro ⟨σ, _, hsat⟩
      have hsat0 := (hFφ_indep σ r π B ∅).mp hsat
      let z : Pset := ⟨ZFSet.pair π r, ZFSet.pair_mem_prod.mpr ⟨hπ, hr⟩⟩
      have hex : ∃ π' r' σ', z.1 = ZFSet.pair π' r' ∧ Sat Set.univ Fφ (cons σ' (cons r' (cons π' (cons ∅ u_v)))) :=
        ⟨π, r, σ, rfl, hsat0⟩
      refine ⟨pick z, ZFSet.mem_range_self z, ?_⟩
      have hpick : pick z = Classical.choose (Classical.choose_spec (Classical.choose_spec hex)) := by
        dsimp only [pick]; rw [dif_pos hex]
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp hspec.1
      rw [hpick]
      exact (hFφ_indep _ r π B ∅).mpr (by rw [e1, e2]; exact hspec.2)
    let wB : ℕ → ZFSet.{u} := cons dom (cons Eβ (cons β (cons qstar (interleave vdot af.params))))
    have hwBM : ∀ n, wB n ∈ em.M := fun n => by
      cases n with | zero => exact hdomM | succ n => cases n with | zero => exact hEβM | succ n => cases n with | zero => exact hβM | succ n => cases n with | zero => exact hqstarM | succ m =>
        dsimp only [wB, cons, interleave]; split_ifs <;> [exact hvdotM _; exact af.params_mem _]
    have hBm := em.sat_of_univ hwBM huniv_bound
    dsimp only [qBound] at hBm
    rw [FmOps.sat_ex] at hBm
    rcases hBm with ⟨B, hBM, hBsat⟩
    have hrenB2_eq : ∀ c σ r π,
        (cons c (cons σ (cons r (cons π (cons B wB)))) ∘ renB2) =
        cons c (interleave (cons σ (cons π vdot)) af.params) := by
      intro c σ r π
      funext k
      cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => simp [Function.comp, renB2, cons, wB, interleave] | succ k => cases k with | zero => rfl | succ k => cases k with | zero => simp [Function.comp, renB2, cons, wB, interleave] | succ m =>
        simp only [Function.comp, renB2]
        by_cases hm : m % 2 = 0
        · have h1 : (m + 4) % 2 = 0 := by omega
          have h2 : (m + 4) / 2 = m / 2 + 2 := by omega
          simp [hm, h1, h2, cons, wB, interleave]
        · have h1 : (m + 4) % 2 ≠ 0 := by omega
          have h2 : (m + 4) / 2 = m / 2 + 2 := by omega
          have h4 : (m + 13) = (m + 4) + 9 := by omega
          simp only [hm, ↓reduceIte, h4]
          simp [cons, wB, interleave, h1, h2]
    let fmPairEmpty : Fm := FmOps.inst3 0 1 2 FmOps.fmIsOPair
    obtain ⟨repName, hrepM, hrep_spec⟩ := em.zfc.replacement fmPairEmpty (fun _ => ∅) (fun _ => em.empty_mem) B hBM (by
      intro σ hσ
      have hσM := em.zfc.trans B hBM σ hσ
      refine ⟨ZFSet.pair σ ∅, ⟨em.pair_mem hσM em.empty_mem, ?_⟩, ?_⟩
      · dsimp only [fmPairEmpty]; rw [FmOps.inst3, FmOps.sat_rename,
          FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, em.pair_mem hσM em.empty_mem])]; rfl
      · rintro y ⟨hyM, hs⟩
        dsimp only [fmPairEmpty] at hs
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hyM])] at hs
        exact hs)
    have hsub_rep : ∀ y ∈ extModel em.M G, (∃ x ∈ val G τ, Sat (extModel em.M G) φ (cons y (cons x v))) →
        y ∈ val G repName := by
      rintro y ⟨σ', hσ'M, rfl⟩ ⟨x, hxτ, hsat⟩
      obtain ⟨π, s, _, hmem, rfl⟩ := mem_val.mp hxτ
      have hπdom := pair_fst_mem_sUnion_sUnion hmem
      have hπM := em.zfc.trans _ hdomM _ hπdom
      have heq_v : cons (val G σ') (cons (val G π) v) = fun n => val G (cons σ' (cons π vdot) n) := by
        funext n; cases n with | zero => rfl | succ n => cases n with | zero => rfl | succ k => simp [cons, hvdot_val]
      rw [heq_v] at hsat
      obtain ⟨p, hpG, hfp⟩ := (af.truth_lemma φ (fun n => by cases n with | zero => exact hσ'M | succ n => cases n <;> simp [cons, hπM, hvdotM])).mp hsat
      obtain ⟨p', hp'G, hp'p, hp'q⟩ := hG.compat p hpG qstar hqstarG
      obtain ⟨op', hop'M, hop', hp'op⟩ := hG.sub p' hp'G
      let r := truncE β p'
      have hrEβ : r ∈ Eβ := truncE_mem_stageE em hβM hβ hop'M hop' hp'op
      have hrM := em.zfc.trans Eβ hEβM r hrEβ
      have hrG : r ∈ G := hG.up p' hp'G r ⟨β, hβM, hβ, hrEβ⟩ (leE_truncE_self β p')
      have hr_dom := stageE_dom_subset em hβM hβ hrEβ
      let q' := zeroBelow β p'
      obtain ⟨hq'E, hq't, _⟩ := zeroBelow_mem_classE em hβM hβ (hG.sub p' hp'G)
      have hq'le : leE q' qstar := by
        intro ξ a hqa ha
        by_cases hξ : ξ ∈ β
        · exact (ha (hqstart ξ hξ a hqa)).elim
        · obtain ⟨b, hbp', hab⟩ := hp'q ξ a hqa ha
          have h0_dom : ∀ η b, ZFSet.pair η b ∈ (∅ : ZFSet.{u}) → η ∈ β := fun _ _ h => (ZFSet.notMem_empty _ h).elim
          exact ⟨b, (pair_mem_combineE h0_dom).mpr (Or.inr (Or.inr ⟨hξ, hbp'⟩)), hab⟩
      have hcomb'_le_p' : leE (combineE β r q') p' := by
        intro ξ a hpa ha
        by_cases hξ : ξ ∈ β
        · exact ⟨a, (pair_mem_combineE hr_dom).mpr (Or.inl ⟨hξ, pair_mem_truncE.mpr ⟨hpa, hξ⟩⟩), subset_rfl⟩
        · have h0_dom : ∀ η b, ZFSet.pair η b ∈ (∅ : ZFSet.{u}) → η ∈ β := fun _ _ h => (ZFSet.notMem_empty _ h).elim
          exact ⟨a, (pair_mem_combineE hr_dom).mpr (Or.inr (Or.inr ⟨hξ, (pair_mem_combineE h0_dom).mpr (Or.inr (Or.inr ⟨hξ, hpa⟩))⟩)), subset_rfl⟩
      have hfc' : af.Forces (combineE β r q') φ (cons σ' (cons π vdot)) :=
        af.forces_mono (hG.sub p hpG) (hcomb_class hβM hβ hrEβ hq'E) (leE_trans hcomb'_le_p' hp'p) φ
          (fun n => by cases n with | zero => exact hσ'M | succ n => cases n <;> simp [cons, hπM, hvdotM]) hfp
      have hprS : ZFSet.pair π r ∈ S := ZFSet.pair_mem_prod.mpr ⟨hπdom, hrEβ⟩
      have hsat_star : Sat em.M φR (cons (ZFSet.pair π r) (cons qstar wR)) := by
        rcases hdec_star (ZFSet.pair π r) hprS with hl | hr
        · exact hl
        · exact (hr q' hq'E hq't hq'le ((hsat_φR _ hprS q' hq'E hq't).mpr ⟨π, hπdom, r, hrEβ, rfl, σ', hσ'M, hfc'⟩)).elim
      obtain ⟨π', _, r', _, heq', σ1, hσ1M, hf1⟩ := (hsat_φR _ hprS qstar hqstarE hqstart).mp hsat_star
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq'
      have hcombE : combineE β r qstar ∈ classE em := hcomb_class hβM hβ hrEβ hqstarE
      have hcombM := af.P_sub hcombE
      rw [FmOps.sat_ball em.zfc.trans (by simp [cons, wB, hdomM])] at hBsat
      have h1 := hBsat π hπdom
      rw [FmOps.sat_ball em.zfc.trans (by simpa [cons, wB] using hEβM)] at h1
      have h2 := h1 r hrEβ
      rw [FmOps.sat_imp, FmOps.sat_ex, FmOps.sat_bex em.zfc.trans (by simp [cons, wB, hBM])] at h2
      have hpre : ∃ σ ∈ em.M, Sat em.M Fφ (cons σ (cons r (cons π (cons B wB)))) := by
        refine ⟨σ1, hσ1M, ?_⟩
        dsimp only [Fφ]; rw [FmOps.sat_ex]
        refine ⟨combineE β r qstar, hcombM, ?_, ?_⟩
        · rw [FmOps.inst4, FmOps.sat_rename]
          have hc : (cons (combineE β r qstar) (cons σ1 (cons r (cons π (cons B wB)))) ∘ fun k => match k with | 0 => 0 | 1 => 7 | 2 => 2 | _ => 8) =
              (fun k => match k with | 0 => combineE β r qstar | 1 => β | 2 => r | _ => qstar) := by
            funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
          rw [hc, sat_fmCombineE em.zfc.trans em.empty_mem hcombM hβM hrM hqstarM hr_dom]
        · rw [FmOps.sat_rename, hrenB2_eq,
            af.sat_forcesFm φ hcombM (fun n => by cases n with | zero => exact hσ1M | succ n => cases n <;> simp [cons, hπM, hvdotM])]
          exact ⟨hcombE, hf1⟩
      obtain ⟨σ, hσB, hFσ⟩ := h2 hpre
      have hσM := em.zfc.trans B hBM σ hσB
      dsimp only [Fφ] at hFσ; rw [FmOps.sat_ex] at hFσ
      rcases hFσ with ⟨c, hcM, hceq, hfc⟩
      rw [FmOps.inst4, FmOps.sat_rename] at hceq
      have hc : (cons c (cons σ (cons r (cons π (cons B wB)))) ∘ fun k => match k with | 0 => 0 | 1 => 7 | 2 => 2 | _ => 8) =
          (fun k => match k with | 0 => c | 1 => β | 2 => r | _ => qstar) := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
      rw [hc, sat_fmCombineE em.zfc.trans em.empty_mem hcM hβM hrM hqstarM hr_dom] at hceq
      subst hceq
      rw [FmOps.sat_rename, hrenB2_eq,
        af.sat_forcesFm φ hcM (fun n => by cases n with | zero => exact hσM | succ n => cases n <;> simp [cons, hπM, hvdotM])] at hfc
      obtain ⟨p_com, hp_comG, hcr, hcq⟩ := hG.compat r hrG qstar hqstarG
      have hpc_comb : leE p_com (combineE β r qstar) := by
        intro ξ a hca ha
        rcases (pair_mem_combineE hr_dom).mp hca with ⟨_, har⟩ | ⟨_, _, _, rfl⟩ | ⟨_, haq⟩
        · exact hcr ξ a har ha
        · exact (ha rfl).elim
        · exact hcq ξ a haq ha
      have hcombG : combineE β r qstar ∈ G := hG.up p_com hp_comG _ hcombE hpc_comb
      have hsatσ := (af.truth_lemma φ (fun n => by cases n with | zero => exact hσM | succ n => cases n <;> simp [cons, hπM, hvdotM])).mpr ⟨_, hcombG, hfc.2⟩
      change Sat (extModel em.M G) φ (fun n => val G (cons σ (cons π vdot) n)) at hsatσ
      have heq_v2 : (fun n => val G (cons σ (cons π vdot) n)) = cons (val G σ) (cons (val G π) v) := by
        funext n; cases n with | zero => rfl | succ n => cases n with | zero => rfl | succ k => simp [cons, hvdot_val]
      rw [heq_v2] at hsatσ
      have hyeq : val G σ' = val G σ := by
        obtain ⟨y0, _, hyu⟩ := huniq (val G π) hxτ
        exact (hyu (val G σ') ⟨⟨σ', hσ'M, rfl⟩, heq_v ▸ hsat⟩).trans (hyu (val G σ) ⟨⟨σ, hσM, rfl⟩, hsatσ⟩).symm
      rw [hyeq]
      refine mem_val.mpr ⟨σ, ∅, hG.one_mem, (hrep_spec _).mpr ⟨em.pair_mem hσM em.empty_mem, σ, hσB, ?_⟩, rfl⟩
      dsimp only [fmPairEmpty]
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, em.pair_mem hσM em.empty_mem])]
      rfl
    let fmImg : Fm := FmOps.bex 1 (FmOps.rename (fun k => match k with | 0 => 1 | 1 => 0 | n + 2 => n + 3) φ)
    obtain ⟨b, hbM, hb_spec⟩ := hsep fmImg (cons (val G τ) v)
      (fun n => by cases n with | zero => exact ⟨τ, hτM, rfl⟩ | succ k => exact hv k)
      (val G repName) ⟨repName, hrepM, rfl⟩
    refine ⟨b, hbM, fun y => ?_⟩
    rw [hb_spec y]
    have himg : Sat (extModel em.M G) fmImg (cons y (cons (val G τ) v)) ↔
        ∃ x ∈ val G τ, Sat (extModel em.M G) φ (cons y (cons x v)) := by
      dsimp only [fmImg]
      rw [FmOps.sat_bex htrans (by simp [cons]; exact ⟨τ, hτM, rfl⟩)]
      refine exists_congr fun x => and_congr_right fun _ => ?_
      rw [FmOps.sat_rename]
      have hc : (cons x (cons y (cons (val G τ) v)) ∘ fun k => match k with | 0 => 1 | 1 => 0 | n + 2 => n + 3) =
          cons y (cons x v) := by
        funext n; cases n with | zero => rfl | succ n => cases n <;> rfl
      rw [hc]
    rw [himg]
    exact ⟨fun ⟨hyb, hex⟩ => ⟨htrans _ ⟨repName, hrepM, rfl⟩ _ hyb, hex⟩,
      fun ⟨hyG, hex⟩ => ⟨hsub_rep y hyG hex, hex⟩⟩
  · -- Choice (reuses `isTransModelZFC_setForcing.choice` on `stageE em o`!)
    rintro a ⟨τ, hτM, rfl⟩ hne hdisj
    obtain ⟨o, hoM, ho, hτV⟩ := em.exists_ord_bound hτM
    have hτr := le_of_lt ((mem_stageV_iff em hoM ho τ).mp hτV).2
    have hZ := isTransModelZFC_setForcing em (stage_mem em hoM ho).2.1 (leE_set_mem em (stage_mem em hoM ho).2.1)
      (isPreorder_stageE em hoM ho) (isSetGeneric_trunc em hG hoM ho)
    rw [val_eq_val_trunc' em hG hoM ho τ hτr] at hne hdisj ⊢
    obtain ⟨c, hcGo, hc_spec⟩ := hZ.choice (val (G.sep (· ∈ stageE em o)) τ) ⟨τ, hτM, rfl⟩ hne hdisj
    exact ⟨c, hext_Go_sub hoM ho hcGo, hc_spec⟩

/-! ## Section 5: Endgame Construction and Disproof of `OMA.S_mo_93067.main` -/

/-! ### 5A. Relativization, Hereditarily Countable Sets, Rasiowa-Sikorski, and Atomlessness -/

def relativize (mIdx : ℕ) : Fm → Fm
  | .mem i j => .mem i j
  | .eq i j => .eq i j
  | .neg p => .neg (relativize mIdx p)
  | .and p q => .and (relativize mIdx p) (relativize mIdx q)
  | .all p => .all (FmOps.imp (.mem 0 (mIdx + 1)) (relativize (mIdx + 1) p))

theorem sat_relativize {W : Set ZFSet.{u}} (hWT : ∀ x ∈ W, ∀ y ∈ x, y ∈ W)
    {M0_set : ZFSet.{u}} (hM0W : M0_set ∈ W) :
    ∀ (p : Fm) (mIdx : ℕ) (v : ℕ → ZFSet.{u}), v mIdx = M0_set →
      (Sat W (relativize mIdx p) v ↔ Sat {z : ZFSet.{u} | z ∈ M0_set} p v) := by
  intro p
  induction p with
  | mem i j => intro _ _ _; rfl
  | eq i j => intro _ _ _; rfl
  | neg p ih => intro mIdx v hm; exact not_congr (ih mIdx v hm)
  | and p q ihp ihq => intro mIdx v hm; exact and_congr (ihp mIdx v hm) (ihq mIdx v hm)
  | all p ih =>
    intro mIdx v hm
    simp only [relativize, Sat, FmOps.sat_imp, cons, hm]
    constructor
    · intro h x hx
      exact (ih (mIdx + 1) (cons x v) (by simp [cons, hm])).mp (h x (hWT M0_set hM0W x hx) hx)
    · intro h x _ hx
      exact (ih (mIdx + 1) (cons x v) (by simp [cons, hm])).mpr (h x hx)

inductive HCount : ZFSet.{u} → Prop
  | intro {z : ZFSet.{u}} : ({y : ZFSet.{u} | y ∈ z}).Countable → (∀ y ∈ z, HCount y) → HCount z

theorem hcount_mem_countable {z : ZFSet.{u}} (hz : HCount z) : ({y : ZFSet.{u} | y ∈ z}).Countable := by
  cases hz with | intro hc _ => exact hc

theorem hcount_of_mem {z y : ZFSet.{u}} (hz : HCount z) (hy : y ∈ z) : HCount y := by
  cases hz with | intro _ hm => exact hm y hy

theorem hcount_of_mem_em (em : ElemTransModel.{u}) {z : ZFSet.{u}} (hz : z ∈ em.M) : HCount z := by
  induction z using ZFSet.mem_wf.induction with
  | h z ih =>
    exact HCount.intro (em.M_countable.mono fun y hy => em.zfc.trans z hz y hy)
      fun y hy => ih y hy (em.zfc.trans z hz y hy)

theorem hcount_of_sub_em (em : ElemTransModel.{u}) {z : ZFSet.{u}} (hsub : ∀ y ∈ z, y ∈ em.M) : HCount z :=
  HCount.intro (em.M_countable.mono hsub) fun y hy => hcount_of_mem_em em (hsub y hy)

theorem hcount_empty : HCount (∅ : ZFSet.{u}) :=
  HCount.intro (by
    have : ({y : ZFSet.{u} | y ∈ (∅ : ZFSet.{u})}) = ∅ := by ext y; simp
    rw [this]; exact Set.countable_empty) fun _ h => (ZFSet.notMem_empty _ h).elim

theorem hcount_pair_set {a b : ZFSet.{u}} (ha : HCount a) (hb : HCount b) : HCount ({a, b} : ZFSet.{u}) :=
  HCount.intro (by
    have : ({y : ZFSet.{u} | y ∈ ({a, b} : ZFSet.{u})}) = {a, b} := by ext y; simp
    rw [this]; exact (Set.countable_singleton b).insert a)
    (fun y hy => by rcases ZFSet.mem_pair.mp hy with rfl | rfl <;> assumption)

theorem hcount_singleton {a : ZFSet.{u}} (ha : HCount a) : HCount ({a} : ZFSet.{u}) := by
  rw [← ZFSet.pair_eq_singleton]; exact hcount_pair_set ha ha

theorem hcount_pair {a b : ZFSet.{u}} (ha : HCount a) (hb : HCount b) : HCount (ZFSet.pair a b) :=
  hcount_pair_set (hcount_singleton ha) (hcount_pair_set ha hb)

theorem hcount_sep {z : ZFSet.{u}} (hz : HCount z) (P : ZFSet.{u} → Prop) : HCount (z.sep P) :=
  HCount.intro ((hcount_mem_countable hz).mono fun _ h => (ZFSet.mem_sep.mp h).1)
    fun _ h => hcount_of_mem hz (ZFSet.mem_sep.mp h).1

theorem hcount_range {ι : Type*} [Countable ι] [Small.{u} ι] (f : ι → ZFSet.{u}) (hf : ∀ i, HCount (f i)) :
    HCount (ZFSet.range f) :=
  HCount.intro (by
    have : ({y : ZFSet.{u} | y ∈ ZFSet.range f}) = Set.range f := by ext y; simp [ZFSet.mem_range]
    rw [this]; exact Set.countable_range f)
    (fun y hy => by obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hy; exact hf i)

theorem hcount_iUnion {ι : Type*} [Countable ι] [Small.{u} ι] (f : ι → ZFSet.{u}) (hf : ∀ i, HCount (f i)) :
    HCount (ZFSet.iUnion f) :=
  HCount.intro (by
    have : ({y : ZFSet.{u} | y ∈ ZFSet.iUnion f}) = ⋃ i : ι, {y : ZFSet.{u} | y ∈ f i} := by
      ext y; simp [ZFSet.mem_iUnion]
    rw [this]; exact Set.countable_iUnion fun i => hcount_mem_countable (hf i))
    (fun y hy => by obtain ⟨i, hi⟩ := ZFSet.mem_iUnion.mp hy; exact hcount_of_mem (hf i) hi)

theorem exists_elemTransModel_containing (S : Set ZFSet.{u}) (hSc : S.Countable)
    (hSh : ∀ z ∈ S, HCount z) :
    ∃ em : ElemTransModel.{u}, S ⊆ em.M := by
  let step (A : Set ZFSet.{u}) : Set ZFSet.{u} := A ∪ ⋃ z ∈ A, {y : ZFSet.{u} | y ∈ z}
  have hstep : ∀ n : ℕ, (step^[n] S).Countable ∧ ∀ z ∈ step^[n] S, HCount z := by
    intro n
    induction n with
    | zero => exact ⟨hSc, hSh⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ih.1.union (ih.1.biUnion fun z hz => hcount_mem_countable (ih.2 z hz)), ?_⟩
      rintro y (hy | hy)
      · exact ih.2 y hy
      · simp only [Set.mem_iUnion] at hy
        rcases hy with ⟨z, hz, hyz⟩
        exact hcount_of_mem (ih.2 z hz) hyz
  let T : Set ZFSet.{u} := ⋃ n : ℕ, step^[n] S
  have hTc : T.Countable := Set.countable_iUnion fun n => (hstep n).1
  have hST : S ⊆ T := fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩
  have hTtr : ∀ x ∈ T, ∀ y ∈ x, y ∈ T := by
    intro x hx y hy
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inr (Set.mem_biUnion hxn hy)
  obtain ⟨em, hTE⟩ := exists_elemTransModel T hTc
  refine ⟨em, fun x hx => ?_⟩
  have heq := em.pi_eq_self_of_trans_subset hTtr hTE x (hST hx)
  exact heq ▸ (em.pi ⟨x, hTE (hST hx)⟩).2

/-- Rasiowa-Sikorski Lemma: over any countable `W`, every preorder `(P, le, one)` has a `W`-generic filter `G`. -/
theorem exists_setGeneric_of_countable {W : Set ZFSet.{u}} (hWc : W.Countable)
    {P le one : ZFSet.{u}} (hP : IsPreorder P le one) :
    ∃ G : ZFSet.{u}, IsSetGeneric W P le one G := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ZFSet.{u}, W ⊆ Set.range f :=
    Set.countable_iff_exists_subset_range.mp hWc
  let pSeq : ℕ → {p : ZFSet.{u} // p ∈ P} :=
    Nat.rec ⟨one, hP.one_mem⟩ fun n cur =>
      open Classical in
      if h : f n ⊆ P ∧ ∀ p ∈ P, ∃ q ∈ f n, ZFSet.pair q p ∈ le then
        let hex := h.2 cur.1 cur.2
        ⟨Classical.choose hex, h.1 (Classical.choose_spec hex).1⟩
      else cur
  have hp_step : ∀ n : ℕ, ZFSet.pair (pSeq (n + 1)).1 (pSeq n).1 ∈ le := by
    intro n
    dsimp only [pSeq]
    split_ifs with h
    · exact (Classical.choose_spec (h.2 (pSeq n).1 (pSeq n).2)).2
    · exact hP.refl _ (pSeq n).2
  have hp_mono : ∀ m n : ℕ, m ≤ n → ZFSet.pair (pSeq n).1 (pSeq m).1 ∈ le := by
    intro m n hmn
    induction hmn with
    | refl => exact hP.refl _ (pSeq m).2
    | @step k _ ih => exact hP.trans _ (pSeq (k + 1)).2 _ (pSeq k).2 _ (pSeq m).2 (hp_step k) ih
  let G : ZFSet.{u} := P.sep fun q => ∃ n : ℕ, ZFSet.pair (pSeq n).1 q ∈ le
  refine ⟨G, ⟨fun q hq => (ZFSet.mem_sep.mp hq).1,
    ZFSet.mem_sep.mpr ⟨hP.one_mem, 0, hP.refl one hP.one_mem⟩, ?_, ?_⟩, ?_⟩
  · intro p hp q hq hle
    obtain ⟨hpP, n, hnp⟩ := ZFSet.mem_sep.mp hp
    exact ZFSet.mem_sep.mpr ⟨hq, n, hP.trans _ (pSeq n).2 _ hpP _ hq hnp hle⟩
  · intro p hp q hq
    obtain ⟨hpP, n, hnp⟩ := ZFSet.mem_sep.mp hp
    obtain ⟨hqP, m, hmq⟩ := ZFSet.mem_sep.mp hq
    let k := max n m
    have hkG : (pSeq k).1 ∈ G := ZFSet.mem_sep.mpr ⟨(pSeq k).2, k, hP.refl _ (pSeq k).2⟩
    exact ⟨(pSeq k).1, hkG,
      hP.trans _ (pSeq k).2 _ (pSeq n).2 _ hpP (hp_mono n k (le_max_left n m)) hnp,
      hP.trans _ (pSeq k).2 _ (pSeq m).2 _ hqP (hp_mono m k (le_max_right n m)) hmq⟩
  · intro D hDW hDsub hDdense
    obtain ⟨n, hn⟩ := hf hDW
    have hd : f n ⊆ P ∧ ∀ p ∈ P, ∃ q ∈ f n, ZFSet.pair q p ∈ le := ⟨hn.symm ▸ hDsub, hn.symm ▸ hDdense⟩
    have hmem_D : (pSeq (n + 1)).1 ∈ D := by
      have h1 : (pSeq (n + 1)).1 = Classical.choose (hd.2 (pSeq n).1 (pSeq n).2) := by
        dsimp only [pSeq]; rw [dif_pos hd]
      rw [h1, ← hn]
      exact (Classical.choose_spec (hd.2 (pSeq n).1 (pSeq n).2)).1
    exact ⟨(pSeq (n + 1)).1, ZFSet.mem_sep.mpr ⟨(pSeq (n + 1)).2, n + 1, hP.refl _ (pSeq (n + 1)).2⟩, hmem_D⟩

/-! ### Atomlessness of `stageA em ξ` -/

theorem stageL_u_succ_mem (o : Ordinal.{u}) {γ : ZFSet.{u}} (hγ : γ ∈ stageL_u o) :
    insert γ γ ∈ stageL_u o := by
  rw [stageL_u_eq] at hγ ⊢
  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hγ
  rw [← Ordinal.toZFSet_add_one, Ordinal.toZFSet_mem_toZFSet_iff, Cardinal.lt_ord, Order.lt_succ_iff]
  rw [Cardinal.lt_ord, Order.lt_succ_iff] at ha
  let Yo : ZFSet.{u} := omegaZF ∪ stageE_u o ∪ stageV_u o
  have hY_inf : Cardinal.aleph0 ≤ Cardinal.mk (Shrink.{u} Yo) := by
    have hle : Cardinal.mk (Shrink.{u} omegaZF) ≤ Cardinal.mk (Shrink.{u} Yo) := by
      refine Cardinal.mk_le_of_injective (f := fun x => equivShrink Yo ⟨((equivShrink omegaZF).symm x).1, by
        simp [Yo, ((equivShrink omegaZF).symm x).2]⟩) ?_
      intro a1 b1 hab
      have h1 : ((equivShrink omegaZF).symm a1).1 = ((equivShrink omegaZF).symm b1).1 :=
        congrArg (Subtype.val : Yo → ZFSet.{u}) ((equivShrink Yo).injective hab)
      exact (equivShrink omegaZF).symm.injective (Subtype.ext h1)
    have hinf : Infinite (Shrink.{u} omegaZF) :=
      Infinite.of_injective (fun n : ℕ => equivShrink omegaZF
        ⟨(n : Ordinal.{u}).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)⟩) fun m n hmn => by
          exact_mod_cast Ordinal.toZFSet_injective (congrArg Subtype.val ((equivShrink omegaZF).injective hmn))
    exact (Cardinal.aleph0_le_mk (Shrink.{u} omegaZF)).trans hle
  rw [Ordinal.card_add, Ordinal.card_one]
  calc a.card + 1 ≤ Cardinal.mk (Shrink.{u} Yo) + 1 := add_le_add ha le_rfl
    _ = Cardinal.mk (Shrink.{u} Yo) := Cardinal.add_eq_left hY_inf ((Cardinal.one_lt_aleph0.le).trans hY_inf)

theorem stageL_succ_mem (em : ElemTransModel.{u}) {ξ γ : ZFSet.{u}}
    (hξM : ξ ∈ em.M) (hξ : ξ.IsOrdinal) (hγ : γ ∈ stageL em ξ) :
    insert γ γ ∈ stageL em ξ := by
  -- Params: 0 = ξ, 1 = ω, 2 = two
  -- Inside 6 universal quantifiers (5=s, 4=FV, 3=FE, 2=FL, 1=FA, 0=L, 6=ξ, 7=ω, 8=two):
  let q : Fm := FmOps.imp
    (.and (FmOps.inst1 0 FmOps.fmIsOrd) (.and (FmOps.inst1 1 FmOps.fmIsOmega) (FmOps.inst1 2 fmIsTwo)))
    (.all (.all (.all (.all (.all (.all (FmOps.imp
      (.and (FmOps.inst2 5 6 FmOps.fmIsSucc)
        (.and (FmOps.rename (fun k => match k with | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 5 | 5 => 7 | _ => 8) fmStageSeq)
          (FmOps.inst3 2 6 0 FmOps.fmApp)))
      (FmOps.ball 0 (FmOps.ex (.and (FmOps.inst2 0 1 FmOps.fmIsSucc) (.mem 0 2)))))))))))
  have huniv : ∀ w : ℕ → ZFSet.{u}, Sat Set.univ q w := by
    intro w; dsimp only [q]; rw [FmOps.sat_imp]; rintro ⟨hord, hω, h2⟩
    rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOrd trans_univ trivial] at hord
    rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOmega trans_univ trivial] at hω
    rw [FmOps.inst1, FmOps.sat_rename, sat_fmIsTwo trans_univ trivial trivial trivial] at h2
    simp only [Function.comp] at hord hω h2
    intro s _ FV _ FE _ FL _ FA _ L _
    rw [FmOps.sat_imp]; rintro ⟨hs_eq, hst, hLapp⟩
    rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsSucc trans_univ trivial trivial] at hs_eq
    simp only [Function.comp, cons] at hs_eq
    rw [FmOps.sat_rename] at hst
    have hc : (cons L (cons FA (cons FL (cons FE (cons FV (cons s w))))) ∘
        fun k => match k with | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 5 | 5 => 7 | _ => 8) =
        (fun k => match k with | 0 => FV | 1 => FE | 2 => FL | 3 => FA | 4 => s | 5 => omegaZF | _ => twoZF) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => exact hω | succ _ => exact h2
    rw [hc, sat_fmStageSeq trans_univ trivial trivial trivial trivial trivial trivial] at hst
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp trans_univ trivial] at hLapp
    simp only [Function.comp, cons] at hLapp
    have hs_ord : s = ((w 0).rank + 1).toZFSet := by rw [Ordinal.toZFSet_add_one, hord.toZFSet_rank_eq]; exact hs_eq
    have hw0_in : w 0 ∈ ((w 0).rank + 1).toZFSet := by
      rw [← hord.toZFSet_rank_eq, Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.rank_toZFSet, ← Order.succ_eq_add_one]
      exact Order.lt_succ (w 0).rank
    obtain ⟨_, _, eL, _⟩ := isStageSeq_unique trans_univ trivial trivial trivial trivial trivial trivial trivial trivial
      (hs_ord ▸ hst) (isStageSeq_univ ((w 0).rank + 1)) (w 0) hw0_in hw0_in
    have hLeq : L = stageL_u (w 0).rank := eL L (stageL_u (w 0).rank) hLapp (ZFSet.mem_range.mpr ⟨⟨w 0, hw0_in⟩, rfl⟩)
    rw [FmOps.sat_ball trans_univ trivial]
    intro g hg
    rw [FmOps.sat_ex]
    refine ⟨insert g g, trivial, ?_, ?_⟩
    · rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsSucc trans_univ trivial trivial]; rfl
    · simp only [Sat, cons]; rw [hLeq] at hg ⊢; exact stageL_u_succ_mem (w 0).rank hg
  have h1M : ({∅} : ZFSet.{u}) ∈ em.M := by rw [← ZFSet.pair_eq_singleton]; exact em.zfc.pairing _ em.empty_mem _ em.empty_mem
  have hm := em.sat_of_univ (v := fun k => match k with | 0 => ξ | 1 => omegaZF | _ => twoZF)
    (fun k => by cases k with | zero => exact hξM | succ k => cases k with | zero => exact em.zfc.infinity | succ _ => exact twoZF_mem em) huniv
  dsimp only [q] at hm; rw [FmOps.sat_imp] at hm
  have hpre : Sat em.M ((FmOps.inst1 0 FmOps.fmIsOrd).and ((FmOps.inst1 1 FmOps.fmIsOmega).and (FmOps.inst1 2 fmIsTwo)))
      (fun k => match k with | 0 => ξ | 1 => omegaZF | _ => twoZF) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOrd em.zfc.trans (by simp [Function.comp, hξM])]; exact hξ
    · rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsOmega em.zfc.trans (by dsimp only [Function.comp]; exact em.zfc.infinity)]; rfl
    · rw [FmOps.inst1, FmOps.sat_rename, sat_fmIsTwo em.zfc.trans em.empty_mem h1M (by simp [Function.comp, twoZF_mem em])]; rfl
  obtain ⟨FV, hFV, FE, hFE, FL, hFL, FA, hFA, hst⟩ := em.exists_stageSeq' (em.succ_mem hξM) (ZFSet.isOrdinal_succ hξ)
  obtain ⟨_, _, hL0, _⟩ := stageData_spec em hξM hξ hFV hFE hFL hFA hst (mem_succ_self ξ)
  have hstep := hm hpre (insert ξ ξ) (em.succ_mem hξM) FV hFV FE hFE FL hFL FA hFA (stageL em ξ) (stage_mem em hξM hξ).2.2.1
  rw [FmOps.sat_imp] at hstep
  have hball := hstep ⟨?_, ?_, ?_⟩
  · rw [FmOps.sat_ball em.zfc.trans (by simpa [cons] using (stage_mem em hξM hξ).2.2.1)] at hball
    have hex := hball γ hγ
    rw [FmOps.sat_ex] at hex; rcases hex with ⟨g', hg'M, hsucc, hg'L⟩
    rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsSucc em.zfc.trans (by simp [Function.comp, cons, hg'M])
      (by simp [Function.comp, cons, em.zfc.trans _ (stage_mem em hξM hξ).2.2.1 γ hγ])] at hsucc
    simp only [Function.comp, cons] at hsucc hg'L
    exact hsucc ▸ hg'L
  · rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsSucc em.zfc.trans (by simp [Function.comp, cons, em.succ_mem hξM]) (by simp [Function.comp, cons, hξM])]; rfl
  · rw [FmOps.sat_rename]
    have hc : (cons (stageL em ξ) (cons FA (cons FL (cons FE (cons FV (cons (insert ξ ξ) fun k => match k with | 0 => ξ | 1 => omegaZF | _ => twoZF))))) ∘
        fun k => match k with | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 5 | 5 => 7 | _ => 8) =
        (fun k => match k with | 0 => FV | 1 => FE | 2 => FL | 3 => FA | 4 => insert ξ ξ | 5 => omegaZF | _ => twoZF) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc, sat_fmStageSeq em.zfc.trans hFV hFE hFL hFA (em.succ_mem hξM) (twoZF_mem em)]
    exact hst
  · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hFL])]; exact hL0

theorem stageA_split (em : ElemTransModel.{u}) {ξ f : ZFSet.{u}}
    (hξM : ξ ∈ em.M) (hξ : ξ.IsOrdinal) (hf : f ∈ stageA em ξ) :
    ∃ f0 ∈ stageA em ξ, ∃ f1 ∈ stageA em ξ,
      f ⊆ f0 ∧ f ⊆ f1 ∧ f0 ≠ ∅ ∧ f1 ≠ ∅ ∧ ∀ g ∈ stageA em ξ, ¬ (f0 ⊆ g ∧ f1 ⊆ g) := by
  obtain ⟨hfM, γ, hγL, hfunc⟩ := (mem_stageA_iff em hξM hξ f).mp hf
  have hγ'L : insert γ γ ∈ stageL em ξ := stageL_succ_mem em hξM hξ hγL
  have hLM := (stage_mem em hξM hξ).2.2.1
  have hγM := em.zfc.trans _ hLM γ hγL
  have h1M : ({∅} : ZFSet.{u}) ∈ em.M := by rw [← ZFSet.pair_eq_singleton]; exact em.zfc.pairing _ em.empty_mem _ em.empty_mem
  have h0_two : (∅ : ZFSet.{u}) ∈ twoZF := mem_twoZF.mpr (Or.inl rfl)
  have h1_two : ({∅} : ZFSet.{u}) ∈ twoZF := mem_twoZF.mpr (Or.inr rfl)
  have hins_mem : ∀ {x y : ZFSet.{u}}, x ∈ em.M → y ∈ em.M → insert x y ∈ em.M := fun {x y} hx hy => by
    have hs : ({x} : ZFSet.{u}) ∈ em.M := by rw [← ZFSet.pair_eq_singleton]; exact em.zfc.pairing _ hx _ hx
    have heq : insert x y = ({x} : ZFSet.{u}) ∪ y := by ext z; simp [ZFSet.mem_insert_iff]
    exact heq ▸ em.union2_mem hs hy
  have hmk : ∀ b ∈ twoZF, b ∈ em.M → insert (ZFSet.pair γ b) f ∈ stageA em ξ := fun b hb hbM => by
    refine (mem_stageA_iff em hξM hξ _).mpr ⟨hins_mem (em.pair_mem hγM hbM) hfM, insert γ γ, hγ'L, ?_, ?_⟩
    · intro p hp
      rcases ZFSet.mem_insert_iff.mp hp with rfl | hpf
      · exact ZFSet.pair_mem_prod.mpr ⟨mem_succ_self γ, hb⟩
      · obtain ⟨a, ha, c, hc, rfl⟩ := ZFSet.mem_prod.mp (hfunc.1 hpf)
        exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_insert_iff.mpr (Or.inr ha), hc⟩
    · intro a ha
      rcases ZFSet.mem_insert_iff.mp ha with rfl | haγ
      · refine ⟨b, ZFSet.mem_insert_iff.mpr (Or.inl rfl), fun c hc => ?_⟩
        rcases ZFSet.mem_insert_iff.mp hc with heq | hcf
        · exact (ZFSet.pair_inj.mp heq).2
        · exact (ZFSet.mem_irrefl _ (ZFSet.pair_mem_prod.mp (hfunc.1 hcf)).1).elim
      · obtain ⟨c, hcf, hcu⟩ := hfunc.2 a haγ
        refine ⟨c, ZFSet.mem_insert_iff.mpr (Or.inr hcf), fun d hd => ?_⟩
        rcases ZFSet.mem_insert_iff.mp hd with heq | hdf
        · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp heq
          exact (ZFSet.mem_irrefl _ haγ).elim
        · exact hcu d hdf
  let f0 := insert (ZFSet.pair γ ∅) f
  let f1 := insert (ZFSet.pair γ {∅}) f
  refine ⟨f0, hmk ∅ h0_two em.empty_mem, f1, hmk {∅} h1_two h1M,
    fun z hz => ZFSet.mem_insert_iff.mpr (Or.inr hz),
    fun z hz => ZFSet.mem_insert_iff.mpr (Or.inr hz),
    fun h => by have h0 : ZFSet.pair γ ∅ ∈ f0 := ZFSet.mem_insert_iff.mpr (Or.inl rfl); rw [h] at h0; exact ZFSet.notMem_empty _ h0,
    fun h => by have h1 : ZFSet.pair γ {∅} ∈ f1 := ZFSet.mem_insert_iff.mpr (Or.inl rfl); rw [h] at h1; exact ZFSet.notMem_empty _ h1,
    fun g hg ⟨h0g, h1g⟩ => ?_⟩
  obtain ⟨_, δ, _, hgf⟩ := (mem_stageA_iff em hξM hξ g).mp hg
  have h0in : ZFSet.pair γ ∅ ∈ g := h0g (ZFSet.mem_insert_iff.mpr (Or.inl rfl))
  have h1in : ZFSet.pair γ {∅} ∈ g := h1g (ZFSet.mem_insert_iff.mpr (Or.inl rfl))
  obtain ⟨c, _, hcu⟩ := hgf.2 γ (ZFSet.pair_mem_prod.mp (hgf.1 h0in)).1
  have heq : (∅ : ZFSet.{u}) = ({∅} : ZFSet.{u}) := (hcu ∅ h0in).trans (hcu {∅} h1in).symm
  have h0 : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
  rw [← heq] at h0
  exact ZFSet.notMem_empty ∅ h0

/-- For any `Q ∈ em.M`, the canonical name `Gdot Q = { pair (check ∅ a) a | a ∈ Q }` belongs to `em.M`. -/
theorem ElemTransModel.gdot_mem (em : ElemTransModel.{u}) {Q : ZFSet.{u}} (hQM : Q ∈ em.M) :
    (ZFSet.range fun a : Q => ZFSet.pair (check ∅ a.1) a.1) ∈ em.M := by
  let q : Fm := FmOps.ex (FmOps.ex (.and (.mem 3 0) (FmOps.inst3 1 0 2 fmCheckTable)))
  have huniv : ∀ w : ℕ → ZFSet.{u}, Sat Set.univ q w := by
    intro w; dsimp only [q]
    let T := ZFSet.vonNeumann (Order.succ (w 1).rank)
    let F := ZFSet.range fun y : T => ZFSet.pair y.1 (check (w 0) y.1)
    rw [FmOps.sat_ex]; refine ⟨F, trivial, ?_⟩
    rw [FmOps.sat_ex]; refine ⟨T, trivial, ZFSet.mem_vonNeumann_succ (w 1), ?_⟩
    rw [FmOps.inst3, FmOps.sat_rename]
    have hc : (cons T (cons F w) ∘ fun k => match k with | 0 => 1 | 1 => 0 | _ => 2) =
        (fun k => match k with | 0 => F | 1 => T | _ => w 0) := by funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc, sat_fmCheckTable trans_univ trivial trivial]
    refine ⟨fun a ha b hb => by rw [ZFSet.mem_vonNeumann] at ha ⊢; exact (ZFSet.rank_lt_of_mem hb).trans ha,
      ⟨fun p hp => by obtain ⟨⟨y, hy⟩, rfl⟩ := ZFSet.mem_range.mp hp; exact ⟨y, hy, check (w 0) y, rfl⟩,
       fun y hy => ⟨check (w 0) y, ZFSet.mem_range.mpr ⟨⟨y, hy⟩, rfl⟩, fun c hc => by
         obtain ⟨⟨y', _⟩, he⟩ := ZFSet.mem_range.mp hc; obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he; subst e1; exact e2.symm⟩⟩,
      fun y hy c _ hyc => by
        obtain ⟨⟨y', _⟩, he⟩ := ZFSet.mem_range.mp hyc; obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he; subst e1; subst e2
        refine ⟨fun u hu => ?_, fun z hzy cz _ hzcz => ?_⟩
        · obtain ⟨z, hzy, rfl⟩ := mem_check.mp hu
          have hzT : z ∈ T := by rw [ZFSet.mem_vonNeumann] at hy ⊢; exact (ZFSet.rank_lt_of_mem hzy).trans hy
          exact ⟨z, hzy, check (w 0) z, trivial, ZFSet.mem_range.mpr ⟨⟨z, hzT⟩, rfl⟩, rfl⟩
        · obtain ⟨⟨z', _⟩, he'⟩ := ZFSet.mem_range.mp hzcz; obtain ⟨e1', e2'⟩ := ZFSet.pair_inj.mp he'; subst e1'; subst e2'
          exact mem_check.mpr ⟨z', hzy, rfl⟩⟩
  have hm := em.sat_of_univ (v := fun k => match k with | 0 => ∅ | _ => Q)
    (fun k => by cases k with | zero => exact em.empty_mem | succ _ => exact hQM) huniv
  dsimp only [q] at hm
  rw [FmOps.sat_ex] at hm; rcases hm with ⟨F, hFM, hm⟩
  rw [FmOps.sat_ex] at hm; rcases hm with ⟨T, hTM, hQT, htab⟩
  rw [FmOps.inst3, FmOps.sat_rename] at htab
  have hc : (cons T (cons F fun k => match k with | 0 => ∅ | _ => Q) ∘ fun k => match k with | 0 => 1 | 1 => 0 | _ => 2) =
      (fun k => match k with | 0 => F | 1 => T | _ => ∅) := by funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
  rw [hc, sat_fmCheckTable em.zfc.trans hFM hTM] at htab
  have hFcheck : ∀ a ∈ Q, ZFSet.pair a (check ∅ a) ∈ F ∧ ∀ c, ZFSet.pair a c ∈ F → c = check ∅ a := by
    intro a haQ
    have haT : a ∈ T := htab.1.mem_trans haQ hQT
    obtain ⟨c0, ha0, hcu⟩ := htab.2.1.2 a haT
    have hc0eq : c0 = check ∅ a := checkTable_unique em.zfc.trans hFM hTM htab a haT c0 ha0
    exact ⟨hc0eq ▸ ha0, fun c hc => (hcu c hc).trans hc0eq⟩
  let fmG : Fm := FmOps.ex (.and (FmOps.inst3 3 2 0 FmOps.fmApp) (FmOps.inst3 1 0 2 FmOps.fmIsOPair))
  obtain ⟨gset, hgM, hg_spec⟩ := em.zfc.replacement fmG (fun _ => F) (fun _ => hFM) Q hQM (by
    intro a haQ
    have haM := em.zfc.trans Q hQM a haQ
    have hcaM := em.check_mem em.empty_mem haM
    refine ⟨ZFSet.pair (check ∅ a) a, ⟨em.pair_mem hcaM haM, ?_⟩, fun y ⟨hyM, hs⟩ => ?_⟩
    · dsimp only [fmG]; rw [FmOps.sat_ex]; refine ⟨check ∅ a, hcaM, ?_, ?_⟩
      · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hFM])]; exact (hFcheck a haQ).1
      · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, em.pair_mem hcaM haM])]; rfl
    · dsimp only [fmG] at hs; rw [FmOps.sat_ex] at hs; rcases hs with ⟨c, _, hac, hyc⟩
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hFM])] at hac
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hyM])] at hyc
      simp only [Function.comp, cons] at hac hyc
      rw [(hFcheck a haQ).2 c hac] at hyc; exact hyc)
  have hgeq : gset = ZFSet.range fun a : Q => ZFSet.pair (check ∅ a.1) a.1 := by
    ext y; rw [hg_spec y, ZFSet.mem_range]
    constructor
    · rintro ⟨hyM, a, haQ, hs⟩
      dsimp only [fmG] at hs; rw [FmOps.sat_ex] at hs; rcases hs with ⟨c, _, hac, hyc⟩
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hFM])] at hac
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hyM])] at hyc
      simp only [Function.comp, cons] at hac hyc
      rw [(hFcheck a haQ).2 c hac] at hyc; exact ⟨⟨a, haQ⟩, hyc.symm⟩
    · rintro ⟨⟨a, haQ⟩, rfl⟩
      have haM := em.zfc.trans Q hQM a haQ
      have hcaM := em.check_mem em.empty_mem haM
      refine ⟨em.pair_mem hcaM haM, a, haQ, ?_⟩
      dsimp only [fmG]; rw [FmOps.sat_ex]; refine ⟨check ∅ a, hcaM, ?_, ?_⟩
      · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hFM])]; exact (hFcheck a haQ).1
      · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, em.pair_mem hcaM haM])]; rfl
  exact hgeq ▸ hgM

/-! ### Natural numbers in `ZFSet`, finite sets in `em.M`, `swapP`, and `fmLeProj` -/

noncomputable def natZF (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet
def oneZF : ZFSet.{u} := ({∅} : ZFSet.{u})

theorem zero_ne_oneZF : (∅ : ZFSet.{u}) ≠ oneZF := fun h => by
  have h0 : (∅ : ZFSet.{u}) ∈ oneZF := ZFSet.mem_singleton.mpr rfl
  rw [← h] at h0
  exact ZFSet.notMem_empty ∅ h0

theorem natZF_zero : natZF 0 = (∅ : ZFSet.{u}) := by
  dsimp only [natZF]; rw [Nat.cast_zero, Ordinal.toZFSet_zero]

theorem natZF_mem_omega (n : ℕ) : natZF n ∈ omegaZF :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)

theorem natZF_mem_natZF {m n : ℕ} : natZF m ∈ natZF n ↔ m < n := by
  dsimp only [natZF]; rw [Ordinal.toZFSet_mem_toZFSet_iff]; exact_mod_cast Iff.rfl

theorem natZF_inj {m n : ℕ} : natZF m = natZF n ↔ m = n := by
  dsimp only [natZF]
  exact ⟨fun h => by exact_mod_cast Ordinal.toZFSet_injective h, fun h => h ▸ rfl⟩

theorem mem_natZF_iff {n : ℕ} {z : ZFSet.{u}} : z ∈ natZF n ↔ ∃ k : ℕ, k < n ∧ z = natZF k := by
  dsimp only [natZF]; rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (ha.trans (Ordinal.natCast_lt_omega0 n))
    exact ⟨k, by exact_mod_cast ha, rfl⟩
  · rintro ⟨k, hkn, rfl⟩
    exact ⟨k, by exact_mod_cast hkn, rfl⟩

theorem natZF_succ (n : ℕ) : natZF (n + 1) = insert (natZF n) (natZF n) := by
  dsimp only [natZF]; rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]

theorem natZF_mem_em (em : ElemTransModel.{u}) (n : ℕ) : natZF n ∈ em.M :=
  em.zfc.trans omegaZF em.zfc.infinity _ (natZF_mem_omega n)

theorem oneZF_mem_em (em : ElemTransModel.{u}) : oneZF ∈ em.M := by
  dsimp only [oneZF]; rw [← ZFSet.pair_eq_singleton]; exact em.zfc.pairing _ em.empty_mem _ em.empty_mem

theorem finRange_mem_em (em : ElemTransModel.{u}) : ∀ {n : ℕ} (f : Fin n → ZFSet.{u}),
    (∀ i, f i ∈ em.M) → ZFSet.range f ∈ em.M := by
  intro n
  induction n with
  | zero =>
    intro f _
    have : ZFSet.range f = ∅ := by ext z; simp [ZFSet.mem_range]
    exact this ▸ em.empty_mem
  | succ n ih =>
    intro f hf
    let g : Fin n → ZFSet.{u} := fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    have hgM : ZFSet.range g ∈ em.M := ih g fun i => hf _
    have hlM : ({f ⟨n, Nat.lt_succ_self n⟩} : ZFSet.{u}) ∈ em.M := by
      rw [← ZFSet.pair_eq_singleton]; exact em.zfc.pairing _ (hf _) _ (hf _)
    have heq : ZFSet.range f = ({f ⟨n, Nat.lt_succ_self n⟩} : ZFSet.{u}) ∪ ZFSet.range g := by
      ext z; simp only [ZFSet.mem_union, ZFSet.mem_singleton, ZFSet.mem_range]
      constructor
      · rintro ⟨⟨i, hi⟩, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inr ⟨⟨i, hlt⟩, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨⟨i, hi⟩, rfl⟩)
        · exact ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩
        · exact ⟨⟨i, Nat.lt_succ_of_lt hi⟩, rfl⟩
    exact heq ▸ em.union2_mem hlM hgM

/-- `swapP s p h`: keeps coordinate `s(k)` from `p(k)` and takes coordinate `!s(k)` from `h(k)`. -/
noncomputable def swapP (s p h : ZFSet.{u}) : ZFSet.{u} :=
  let U4 := ⋃₀ ⋃₀ ⋃₀ ⋃₀ (p ∪ h)
  (ZFSet.prod omegaZF (ZFSet.prod U4 U4)).sep fun z =>
    ∃ k a0 a1 b0 b1,
      ZFSet.pair k (ZFSet.pair a0 a1) ∈ p ∧
      ZFSet.pair k (ZFSet.pair b0 b1) ∈ h ∧
      ((ZFSet.pair k ∅ ∈ s ∧ z = ZFSet.pair k (ZFSet.pair a0 b1)) ∨
       (ZFSet.pair k oneZF ∈ s ∧ z = ZFSet.pair k (ZFSet.pair b0 a1)))

theorem mem_swapP {s p h z : ZFSet.{u}}
    (hpω : ∀ k v, ZFSet.pair k v ∈ p → k ∈ omegaZF) :
    z ∈ swapP s p h ↔
      ∃ k a0 a1 b0 b1,
        ZFSet.pair k (ZFSet.pair a0 a1) ∈ p ∧
        ZFSet.pair k (ZFSet.pair b0 b1) ∈ h ∧
        ((ZFSet.pair k ∅ ∈ s ∧ z = ZFSet.pair k (ZFSet.pair a0 b1)) ∨
         (ZFSet.pair k oneZF ∈ s ∧ z = ZFSet.pair k (ZFSet.pair b0 a1))) := by
  have hmem4 : ∀ {A k x y : ZFSet.{u}}, ZFSet.pair k (ZFSet.pair x y) ∈ A →
      x ∈ ⋃₀ ⋃₀ ⋃₀ ⋃₀ A ∧ y ∈ ⋃₀ ⋃₀ ⋃₀ ⋃₀ A := fun {A k x y} hmem => by
    have hxy : ZFSet.pair x y ∈ ⋃₀ ⋃₀ A :=
      ZFSet.mem_sUnion.mpr ⟨{k, ZFSet.pair x y}, ZFSet.mem_sUnion.mpr ⟨_, hmem, by simp [ZFSet.pair]⟩, by simp⟩
    exact ⟨ZFSet.mem_sUnion.mpr ⟨{x}, ZFSet.mem_sUnion.mpr ⟨_, hxy, by simp [ZFSet.pair]⟩, by simp⟩,
      ZFSet.mem_sUnion.mpr ⟨{x, y}, ZFSet.mem_sUnion.mpr ⟨_, hxy, by simp [ZFSet.pair]⟩, by simp⟩⟩
  dsimp only [swapP]; rw [ZFSet.mem_sep]
  constructor
  · exact fun H => H.2
  · rintro ⟨k, a0, a1, b0, b1, hp, hh, hcases⟩
    have ha := hmem4 (ZFSet.mem_union.mpr (Or.inl hp) : ZFSet.pair k (ZFSet.pair a0 a1) ∈ p ∪ h)
    have hb := hmem4 (ZFSet.mem_union.mpr (Or.inr hh) : ZFSet.pair k (ZFSet.pair b0 b1) ∈ p ∪ h)
    refine ⟨?_, k, a0, a1, b0, b1, hp, hh, hcases⟩
    rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ZFSet.pair_mem_prod.mpr ⟨hpω k _ hp, ZFSet.pair_mem_prod.mpr ⟨ha.1, hb.2⟩⟩
    · exact ZFSet.pair_mem_prod.mpr ⟨hpω k _ hp, ZFSet.pair_mem_prod.mpr ⟨hb.1, ha.2⟩⟩

/-- Formula `fmIsSwap`: vars 0 = q, 1 = s, 2 = p, 3 = h, 4 = ∅, 5 = oneZF.
Says `q = swapP s p h` (when every first coord in `p` is in `omegaZF`). -/
def fmIsSwap : Fm :=
  -- `fmTripleSwap` inside `ball 0` (0 = z, 1 = q, 2 = s, 3 = p, 4 = h, 5 = ∅, 6 = oneZF):
  -- `∃ k a0 a1 b0 b1 pa pb pc, pa = pair a0 a1 ∧ pb = pair b0 b1 ∧ pair k pa ∈ p ∧ pair k pb ∈ h ∧
  --   ((pair k ∅ ∈ s ∧ pc = pair a0 b1 ∧ z = pair k pc) ∨ (pair k oneZF ∈ s ∧ pc = pair b0 a1 ∧ z = pair k pc))`
  let fwd : Fm := FmOps.ball 0 (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex
    -- 0=pc, 1=pb, 2=pa, 3=b1, 4=b0, 5=a1, 6=a0, 7=k, 8=z, 9=q, 10=s, 11=p, 12=h, 13=∅, 14=oneZF
    (.and (FmOps.inst3 2 6 5 FmOps.fmIsOPair)
      (.and (FmOps.inst3 1 4 3 FmOps.fmIsOPair)
        (.and (FmOps.inst3 11 7 2 FmOps.fmApp)
          (.and (FmOps.inst3 12 7 1 FmOps.fmApp)
            (.and (FmOps.inst3 8 7 0 FmOps.fmIsOPair)
              (FmOps.or
                (.and (FmOps.inst3 10 7 13 FmOps.fmApp) (FmOps.inst3 0 6 3 FmOps.fmIsOPair))
                (.and (FmOps.inst3 10 7 14 FmOps.fmApp) (FmOps.inst3 0 4 5 FmOps.fmIsOPair))))))))))))))))
  -- `bwd`: `∀ k pa pb a0 a1 b0 b1 pc, pa = pair a0 a1 → pb = pair b0 b1 → pair k pa ∈ p → pair k pb ∈ h →
  --   ((pair k ∅ ∈ s ∧ pc = pair a0 b1) ∨ (pair k oneZF ∈ s ∧ pc = pair b0 a1)) → pair k pc ∈ q`
  -- Under 8 `all`: 0=pc, 1=b1, 2=b0, 3=a1, 4=a0, 5=pb, 6=pa, 7=k, 8=q, 9=s, 10=p, 11=h, 12=∅, 13=oneZF
  let bwd : Fm := .all (.all (.all (.all (.all (.all (.all (.all
    (FmOps.imp
      (.and (FmOps.inst3 6 4 3 FmOps.fmIsOPair)
        (.and (FmOps.inst3 5 2 1 FmOps.fmIsOPair)
          (.and (FmOps.inst3 10 7 6 FmOps.fmApp)
            (.and (FmOps.inst3 11 7 5 FmOps.fmApp)
              (FmOps.or
                (.and (FmOps.inst3 9 7 12 FmOps.fmApp) (FmOps.inst3 0 4 1 FmOps.fmIsOPair))
                (.and (FmOps.inst3 9 7 13 FmOps.fmApp) (FmOps.inst3 0 2 3 FmOps.fmIsOPair)))))))
      (FmOps.inst3 8 7 0 FmOps.fmApp)))))))))
  .and fwd bwd

theorem sat_fmIsSwap (em : ElemTransModel.{u}) {q s p h : ZFSet.{u}}
    (hqM : q ∈ em.M) (hsM : s ∈ em.M) (hpM : p ∈ em.M) (hhM : h ∈ em.M)
    (hpω : ∀ k v, ZFSet.pair k v ∈ p → k ∈ omegaZF) :
    Sat em.M fmIsSwap (fun k => match k with | 0 => q | 1 => s | 2 => p | 3 => h | 4 => ∅ | _ => oneZF) ↔
      q = swapP s p h := by
  have hpf : ∀ {A x y : ZFSet.{u}}, A ∈ em.M → ZFSet.pair x y ∈ A → x ∈ em.M ∧ y ∈ em.M := fun {A x y} hA hxy =>
    ⟨em.zfc.trans _ (em.zfc.trans _ (em.zfc.trans A hA _ hxy) ({x} : ZFSet.{u}) (by simp [ZFSet.pair])) x (by simp),
     em.zfc.trans _ (em.zfc.trans _ (em.zfc.trans A hA _ hxy) ({x, y} : ZFSet.{u}) (by simp [ZFSet.pair])) y (by simp)⟩
  dsimp only [fmIsSwap]
  simp only [Sat]
  rw [FmOps.sat_ball em.zfc.trans hqM]
  constructor
  · rintro ⟨hfwd, hbwd⟩
    ext z; rw [mem_swapP hpω]
    constructor
    · intro hzq
      have hzM := em.zfc.trans q hqM z hzq
      have H := hfwd z hzq
      simp only [FmOps.sat_ex] at H
      rcases H with ⟨k, _, a0, _, a1, _, b0, _, b1, _, pa, hpaM, pb, hpbM, pc, hpcM, hpa, hpb, hp, hh, hz, hor⟩
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpaM])] at hpa
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpbM])] at hpb
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hpM])] at hp
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hhM])] at hh
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])] at hz
      simp only [Function.comp, cons] at hpa hpb hp hh hz
      subst hpa; subst hpb
      rw [FmOps.sat_or] at hor
      refine ⟨k, a0, a1, b0, b1, hp, hh, ?_⟩
      rcases hor with ⟨hs0, hpc⟩ | ⟨hs1, hpc⟩
      · left
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hsM])] at hs0
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpcM])] at hpc
        simp only [Function.comp, cons] at hs0 hpc; exact ⟨hs0, hpc ▸ hz⟩
      · right
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hsM])] at hs1
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpcM])] at hpc
        simp only [Function.comp, cons] at hs1 hpc; exact ⟨hs1, hpc ▸ hz⟩
    · rintro ⟨k, a0, a1, b0, b1, hp, hh, hcases⟩
      obtain ⟨hkM, hpaM⟩ := hpf hpM hp
      obtain ⟨_, hpbM⟩ := hpf hhM hh
      have ha0M' : a0 ∈ em.M := em.zfc.trans _ (em.zfc.trans _ hpaM ({a0} : ZFSet.{u}) (by simp [ZFSet.pair])) a0 (by simp)
      have ha1M' : a1 ∈ em.M := em.zfc.trans _ (em.zfc.trans _ hpaM ({a0, a1} : ZFSet.{u}) (by simp [ZFSet.pair])) a1 (by simp)
      have hb0M' : b0 ∈ em.M := em.zfc.trans _ (em.zfc.trans _ hpbM ({b0} : ZFSet.{u}) (by simp [ZFSet.pair])) b0 (by simp)
      have hb1M' : b1 ∈ em.M := em.zfc.trans _ (em.zfc.trans _ hpbM ({b0, b1} : ZFSet.{u}) (by simp [ZFSet.pair])) b1 (by simp)
      rcases hcases with ⟨hs0, rfl⟩ | ⟨hs1, rfl⟩
      · have hpcM := em.pair_mem ha0M' hb1M'
        have H := hbwd k hkM (ZFSet.pair a0 a1) hpaM (ZFSet.pair b0 b1) hpbM a0 ha0M' a1 ha1M' b0 hb0M' b1 hb1M' (ZFSet.pair a0 b1) hpcM
        rw [FmOps.sat_imp] at H
        have hres := H ⟨by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpaM])]; rfl,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpbM])]; rfl,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hpM])]; exact hp,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hhM])]; exact hh,
          (FmOps.sat_or _ _ _ _).mpr (Or.inl ⟨by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hsM])]; exact hs0,
            by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpcM])]; rfl⟩)⟩
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hqM])] at hres
        exact hres
      · have hpcM := em.pair_mem hb0M' ha1M'
        have H := hbwd k hkM (ZFSet.pair a0 a1) hpaM (ZFSet.pair b0 b1) hpbM a0 ha0M' a1 ha1M' b0 hb0M' b1 hb1M' (ZFSet.pair b0 a1) hpcM
        rw [FmOps.sat_imp] at H
        have hres := H ⟨by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpaM])]; rfl,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpbM])]; rfl,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hpM])]; exact hp,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hhM])]; exact hh,
          (FmOps.sat_or _ _ _ _).mpr (Or.inr ⟨by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hsM])]; exact hs1,
            by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpcM])]; rfl⟩)⟩
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hqM])] at hres
        exact hres
  · rintro rfl
    refine ⟨fun z hz => ?_, fun k hkM pa hpaM pb hpbM a0 ha0M a1 ha1M b0 hb0M b1 hb1M pc hpcM => ?_⟩
    · have hzM := em.zfc.trans _ hqM z hz
      obtain ⟨k, a0, a1, b0, b1, hp, hh, hcases⟩ := (mem_swapP hpω).mp hz
      obtain ⟨hkM, hpaM⟩ := hpf hpM hp
      obtain ⟨_, hpbM⟩ := hpf hhM hh
      have ha0M : a0 ∈ em.M := em.zfc.trans _ (em.zfc.trans _ hpaM ({a0} : ZFSet.{u}) (by simp [ZFSet.pair])) a0 (by simp)
      have ha1M : a1 ∈ em.M := em.zfc.trans _ (em.zfc.trans _ hpaM ({a0, a1} : ZFSet.{u}) (by simp [ZFSet.pair])) a1 (by simp)
      have hb0M : b0 ∈ em.M := em.zfc.trans _ (em.zfc.trans _ hpbM ({b0} : ZFSet.{u}) (by simp [ZFSet.pair])) b0 (by simp)
      have hb1M : b1 ∈ em.M := em.zfc.trans _ (em.zfc.trans _ hpbM ({b0, b1} : ZFSet.{u}) (by simp [ZFSet.pair])) b1 (by simp)
      simp only [FmOps.sat_ex]
      rcases hcases with ⟨hs0, rfl⟩ | ⟨hs1, rfl⟩
      · refine ⟨k, hkM, a0, ha0M, a1, ha1M, b0, hb0M, b1, hb1M, ZFSet.pair a0 a1, hpaM, ZFSet.pair b0 b1, hpbM, ZFSet.pair a0 b1, em.pair_mem ha0M hb1M,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpaM])]; rfl,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpbM])]; rfl,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hpM])]; exact hp,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hhM])]; exact hh,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])]; rfl,
          (FmOps.sat_or _ _ _ _).mpr (Or.inl ⟨by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hsM])]; exact hs0,
            by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, em.pair_mem ha0M hb1M])]; rfl⟩)⟩
      · refine ⟨k, hkM, a0, ha0M, a1, ha1M, b0, hb0M, b1, hb1M, ZFSet.pair a0 a1, hpaM, ZFSet.pair b0 b1, hpbM, ZFSet.pair b0 a1, em.pair_mem hb0M ha1M,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpaM])]; rfl,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpbM])]; rfl,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hpM])]; exact hp,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hhM])]; exact hh,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hzM])]; rfl,
          (FmOps.sat_or _ _ _ _).mpr (Or.inr ⟨by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hsM])]; exact hs1,
            by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, em.pair_mem hb0M ha1M])]; rfl⟩)⟩
    · rw [FmOps.sat_imp]
      rintro ⟨hpa, hpb, hp, hh, hor⟩
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpaM])] at hpa
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpbM])] at hpb
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hpM])] at hp
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hhM])] at hh
      simp only [Function.comp, cons] at hpa hpb hp hh
      subst hpa; subst hpb
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hqM])]
      simp only [Function.comp, cons]
      rw [mem_swapP hpω]
      rw [FmOps.sat_or] at hor
      rcases hor with ⟨hs0, hpc⟩ | ⟨hs1, hpc⟩
      · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hsM])] at hs0
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpcM])] at hpc
        simp only [Function.comp, cons] at hs0 hpc; subst hpc
        exact ⟨k, a0, a1, b0, b1, hp, hh, Or.inl ⟨hs0, rfl⟩⟩
      · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hsM])] at hs1
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpcM])] at hpc
        simp only [Function.comp, cons] at hs1 hpc; subst hpc
        exact ⟨k, a0, a1, b0, b1, hp, hh, Or.inr ⟨hs1, rfl⟩⟩

/-- `fmLeProj`: vars `0 = s, 1 = p, 2 = q, 3 = δ_fn, 4 = ∅, 5 = oneZF`.
Checks coordinatewise `leE (projE s p n) q` without recursion. -/
def fmLeProj : Fm :=
  .all (.all (FmOps.imp (.and (FmOps.inst3 4 1 0 FmOps.fmApp) (.neg (FmOps.inst1 0 FmOps.fmIsEmpty)))
    (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex
      -- 0=a1, 1=a0, 2=pa, 3=dk1, 4=dk, 5=k1, 6=k, 7=a, 8=ξ, 9=s, 10=p, 11=q, 12=δ_fn, 13=∅, 14=oneZF
      (.and (FmOps.inst2 5 6 FmOps.fmIsSucc)
        (.and (FmOps.inst3 12 6 4 FmOps.fmApp)
          (.and (FmOps.inst3 12 5 3 FmOps.fmApp)
            (.and (FmOps.inst3 2 1 0 FmOps.fmIsOPair)
              (.and (FmOps.inst3 10 6 2 FmOps.fmApp)
                (.and (.mem 8 3)
                  (.and (.neg (.mem 8 4))
                    (FmOps.or
                      (.and (FmOps.inst3 9 6 13 FmOps.fmApp)
                        (FmOps.ex (.and (FmOps.inst3 2 9 0 FmOps.fmApp) (FmOps.inst2 8 0 FmOps.fmSubset))))
                      (.and (FmOps.inst3 9 6 14 FmOps.fmApp)
                        (FmOps.ex (.and (FmOps.inst3 1 9 0 FmOps.fmApp) (FmOps.inst2 8 0 FmOps.fmSubset)))))))))))))))))))))

theorem sat_fmLeProj (em : ElemTransModel.{u}) {s p q δ_fn : ZFSet.{u}}
    (hsM : s ∈ em.M) (hpM : p ∈ em.M) (hqM : q ∈ em.M) (hδM : δ_fn ∈ em.M) :
    Sat em.M fmLeProj (fun k => match k with | 0 => s | 1 => p | 2 => q | 3 => δ_fn | 4 => ∅ | _ => oneZF) ↔
      ∀ ξ a, ZFSet.pair ξ a ∈ q → a ≠ ∅ →
        ∃ k dk dk1 a0 a1,
          ZFSet.pair k dk ∈ δ_fn ∧ ZFSet.pair (insert k k) dk1 ∈ δ_fn ∧
          ZFSet.pair k (ZFSet.pair a0 a1) ∈ p ∧ ξ ∈ dk1 ∧ ξ ∉ dk ∧
          ((ZFSet.pair k ∅ ∈ s ∧ ∃ b, ZFSet.pair ξ b ∈ a0 ∧ a ⊆ b) ∨
           (ZFSet.pair k oneZF ∈ s ∧ ∃ b, ZFSet.pair ξ b ∈ a1 ∧ a ⊆ b)) := by
  have hpf : ∀ {A x y : ZFSet.{u}}, A ∈ em.M → ZFSet.pair x y ∈ A → x ∈ em.M ∧ y ∈ em.M := fun {A x y} hA hxy =>
    ⟨em.zfc.trans _ (em.zfc.trans _ (em.zfc.trans A hA _ hxy) ({x} : ZFSet.{u}) (by simp [ZFSet.pair])) x (by simp),
     em.zfc.trans _ (em.zfc.trans _ (em.zfc.trans A hA _ hxy) ({x, y} : ZFSet.{u}) (by simp [ZFSet.pair])) y (by simp)⟩
  dsimp only [fmLeProj]
  constructor
  · intro H ξ a hqa ha
    obtain ⟨hξM, haM⟩ := hpf hqM hqa
    have h1 := H ξ hξM a haM
    rw [FmOps.sat_imp] at h1
    have hpre : Sat em.M ((FmOps.inst3 4 1 0 FmOps.fmApp).and (FmOps.inst1 0 FmOps.fmIsEmpty).neg)
        (cons a (cons ξ fun k => match k with | 0 => s | 1 => p | 2 => q | 3 => δ_fn | 4 => ∅ | _ => oneZF)) := by
      refine ⟨?_, ?_⟩
      · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hqM])]; exact hqa
      · change ¬ Sat em.M (FmOps.inst1 0 FmOps.fmIsEmpty) _
        rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsEmpty em.zfc.trans (by simp [Function.comp, cons, haM])]; exact ha
    have hex := h1 hpre
    simp only [FmOps.sat_ex] at hex
    rcases hex with ⟨k, hkM, k1, hk1M, dk, _, dk1, _, pa, hpaM, a0, ha0M, a1, ha1M,
      hsucc, hdk, hdk1, hpa, hp, hξ1, hξ0, hor⟩
    rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsSucc em.zfc.trans (by simp [Function.comp, cons, hk1M]) (by simp [Function.comp, cons, hkM])] at hsucc
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hδM])] at hdk hdk1
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpaM])] at hpa
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hpM])] at hp
    simp only [Function.comp, cons] at hsucc hdk hdk1 hpa hp hξ1 hξ0
    subst hsucc; subst hpa
    refine ⟨k, dk, dk1, a0, a1, hdk, hdk1, hp, hξ1, hξ0, ?_⟩
    rw [FmOps.sat_or] at hor
    rcases hor with ⟨hs0, hb⟩ | ⟨hs1, hb⟩
    · left
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hsM])] at hs0
      rw [FmOps.sat_ex] at hb; rcases hb with ⟨b, _, hba0, hab⟩
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, ha0M])] at hba0
      rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmSubset em.zfc.trans (by simp [Function.comp, cons, haM])] at hab
      exact ⟨hs0, b, hba0, hab⟩
    · right
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hsM])] at hs1
      rw [FmOps.sat_ex] at hb; rcases hb with ⟨b, _, hba1, hab⟩
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, ha1M])] at hba1
      rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmSubset em.zfc.trans (by simp [Function.comp, cons, haM])] at hab
      exact ⟨hs1, b, hba1, hab⟩
  · intro H ξ hξM a haM
    rw [FmOps.sat_imp]
    rintro ⟨hqa, ha⟩
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hqM])] at hqa
    change ¬ Sat em.M (FmOps.inst1 0 FmOps.fmIsEmpty) _ at ha
    rw [FmOps.inst1, FmOps.sat_rename, FmOps.sat_fmIsEmpty em.zfc.trans (by simp [Function.comp, cons, haM])] at ha
    obtain ⟨k, dk, dk1, a0, a1, hdk, hdk1, hp, hξ1, hξ0, hor⟩ := H ξ a hqa ha
    obtain ⟨hkM, hdkM⟩ := hpf hδM hdk
    obtain ⟨hk1M, hdk1M⟩ := hpf hδM hdk1
    obtain ⟨_, hpaM⟩ := hpf hpM hp
    have ha0M : a0 ∈ em.M := em.zfc.trans _ (em.zfc.trans _ hpaM ({a0} : ZFSet.{u}) (by simp [ZFSet.pair])) a0 (by simp)
    have ha1M : a1 ∈ em.M := em.zfc.trans _ (em.zfc.trans _ hpaM ({a0, a1} : ZFSet.{u}) (by simp [ZFSet.pair])) a1 (by simp)
    simp only [FmOps.sat_ex]
    refine ⟨k, hkM, insert k k, hk1M, dk, hdkM, dk1, hdk1M, ZFSet.pair a0 a1, hpaM, a0, ha0M, a1, ha1M,
      by rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmIsSucc em.zfc.trans (by simp [Function.comp, cons, hk1M]) (by simp [Function.comp, cons, hkM])]; rfl,
      by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hδM])]; exact hdk,
      by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hδM])]; exact hdk1,
      by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair em.zfc.trans (by simp [Function.comp, cons, hpaM])]; rfl,
      by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hpM])]; exact hp,
      hξ1, hξ0, ?_⟩
    rw [FmOps.sat_or]
    rcases hor with ⟨hs0, b, hba0, hab⟩ | ⟨hs1, b, hba1, hab⟩
    · left
      refine ⟨by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hsM])]; exact hs0, ?_⟩
      rw [FmOps.sat_ex]
      refine ⟨b, (hpf ha0M hba0).2,
        by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, ha0M])]; exact hba0,
        by rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmSubset em.zfc.trans (by simp [Function.comp, cons, haM])]; exact hab⟩
    · right
      refine ⟨by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, hsM])]; exact hs1, ?_⟩
      rw [FmOps.sat_ex]
      refine ⟨b, (hpf ha1M hba1).2,
        by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em.zfc.trans (by simp [Function.comp, cons, ha1M])]; exact hba1,
        by rw [FmOps.inst2, FmOps.sat_rename, FmOps.sat_fmSubset em.zfc.trans (by simp [Function.comp, cons, haM])]; exact hab⟩

/-! ### 5B. Full Counterexample Construction and Final Disproof -/

namespace Counterexample

-- Step 1: Ground model `em0`, set `M0_set`, ordinal height `α`, enumeration `e`, coding real `x`, cofinal `δ`.
noncomputable def em0 : ElemTransModel.{u} :=
  Classical.choose (exists_elemTransModel (∅ : Set ZFSet.{u}) Set.countable_empty)
instance instCountableEm0M : Countable em0.{u}.M := em0.M_countable.to_subtype
noncomputable def M0_set : ZFSet.{u} := ZFSet.range (fun z : em0.M => z.1)
theorem hmem_M0_set : ∀ z, z ∈ M0_set.{u} ↔ z ∈ em0.M := fun z => by
  dsimp only [M0_set]; rw [ZFSet.mem_range]
  exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
noncomputable def α_set : ZFSet.{u} := M0_set.sep ZFSet.IsOrdinal
theorem hmem_α_set : ∀ o, o ∈ α_set.{u} ↔ o ∈ em0.M ∧ o.IsOrdinal := fun o => by
  dsimp only [α_set]; rw [ZFSet.mem_sep, hmem_M0_set]
theorem hα_ord : α_set.{u}.IsOrdinal := ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr
  ⟨fun o ho y hy => (hmem_α_set y).mpr ⟨em0.zfc.trans o ((hmem_α_set o).mp ho).1 y hy,
      ((hmem_α_set o).mp ho).2.mem hy⟩,
   fun o ho => ((hmem_α_set o).mp ho).2.isTransitive⟩
noncomputable def α : Ordinal.{u} := α_set.rank
theorem hα_eq : α.{u}.toZFSet = α_set := hα_ord.toZFSet_rank_eq
theorem hrank_lt_α : ∀ z ∈ em0.{u}.M, z.rank < α := by
  intro z hzM
  obtain ⟨o, hoM, ho, hzV⟩ := em0.exists_ord_bound hzM
  have hzr : z.rank < o.rank := ((mem_stageV_iff em0 hoM ho z).mp hzV).2
  have hoα : o ∈ α.toZFSet := hα_eq ▸ (hmem_α_set o).mpr ⟨hoM, ho⟩
  exact hzr.trans ((ord_rank_lt_iff_mem ho (ZFSet.isOrdinal_toZFSet α)).mpr hoα |> fun h => by rwa [Ordinal.rank_toZFSet] at h)
instance instCountableAlpha : Countable {ξ : ZFSet.{u} // ξ ∈ α.toZFSet} :=
  (em0.M_countable.mono fun ξ hξ => ((hmem_α_set ξ).mp (hα_eq ▸ hξ)).1).to_subtype
instance instInfiniteAlpha : Infinite {ξ : ZFSet.{u} // ξ ∈ α.toZFSet} :=
  Infinite.of_injective (fun n : ℕ => ⟨natZF n, hα_eq ▸ (hmem_α_set _).mpr ⟨natZF_mem_em em0 n, ZFSet.isOrdinal_toZFSet _⟩⟩)
    fun m n hmn => natZF_inj.mp (congrArg Subtype.val hmn)
noncomputable instance instEncodableAlpha : Encodable {ξ : ZFSet.{u} // ξ ∈ α.toZFSet} := Encodable.ofCountable _
noncomputable instance instDenumerableAlpha : Denumerable {ξ : ZFSet.{u} // ξ ∈ α.toZFSet} := Denumerable.ofEncodableOfInfinite _
noncomputable def e : ℕ ≃ {ξ : ZFSet.{u} // ξ ∈ α.toZFSet} := (Denumerable.eqv _).symm
noncomputable def x : ZFSet.{u} := (ZFSet.prod omegaZF omegaZF).sep fun p =>
  ∃ m n : ℕ, p = ZFSet.pair (natZF m) (natZF n) ∧ (e.{u} m).1 ∈ (e.{u} n).1
theorem hcode : ∀ m n : ℕ, ZFSet.pair (natZF m) (natZF n) ∈ x.{u} ↔ (e.{u} m).1 ∈ (e.{u} n).1 := fun m n => by
  dsimp only [x]; rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, m', n', heq, h⟩
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp heq
    rw [natZF_inj.mp e1, natZF_inj.mp e2]; exact h
  · intro h; exact ⟨ZFSet.pair_mem_prod.mpr ⟨natZF_mem_omega m, natZF_mem_omega n⟩, m, n, rfl, h⟩
noncomputable def δ : ℕ → ZFSet.{u} :=
  Nat.rec ∅ fun k cur => insert (ordMax cur (e k).1) (ordMax cur (e k).1)
theorem hδ_props : ∀ k : ℕ, δ.{u} k ∈ em0.M ∧ (δ.{u} k).IsOrdinal := by
  intro k; induction k with
  | zero => exact ⟨em0.empty_mem, ZFSet.isOrdinal_empty⟩
  | succ k ih =>
    have hek := (hmem_α_set (e k).1).mp (hα_eq ▸ (e k).2)
    exact ⟨em0.succ_mem (ordMax_mem em0 ih.1 hek.1), ZFSet.isOrdinal_succ (ordMax_isOrdinal ih.2 hek.2)⟩
theorem hδ_step : ∀ k : ℕ, δ.{u} k ∈ δ (k + 1) := fun k => by
  have hek := (hmem_α_set (e k).1).mp (hα_eq ▸ (e k).2)
  have hsub : δ k ⊆ ordMax (δ k) (e k).1 := subset_ordMax_left _ _
  rcases ((hδ_props k).2.subset_iff_eq_or_mem (ordMax_isOrdinal (hδ_props k).2 hek.2)).mp hsub with heq | hmem
  · exact ZFSet.mem_insert_iff.mpr (Or.inl heq)
  · exact ZFSet.mem_insert_iff.mpr (Or.inr hmem)
theorem hδ_mono : ∀ {m n : ℕ}, m ≤ n → δ.{u} m ⊆ δ n := by
  intro m n hmn; induction hmn with
  | refl => exact subset_rfl
  | @step k _ ih => exact ih.trans ((hδ_props (k + 1)).2.subset_of_mem (hδ_step k))
theorem hδ_lt : ∀ {m n : ℕ}, m < n → δ.{u} m ∈ δ n := fun {m n} hmn =>
  hδ_mono (Nat.succ_le_of_lt hmn) (hδ_step m)
theorem hδ_cofinal : ∀ o ∈ em0.{u}.M, o.IsOrdinal → ∃ k : ℕ, o ∈ δ k := by
  intro o hoM ho
  obtain ⟨k, hk⟩ := e.surjective ⟨o, hα_eq ▸ (hmem_α_set o).mpr ⟨hoM, ho⟩⟩
  have hok : (e k).1 = o := congrArg Subtype.val hk
  refine ⟨k + 1, ?_⟩
  have hsub : (e k).1 ⊆ ordMax (δ k) (e k).1 := subset_ordMax_right _ _
  have hm_ord := ordMax_isOrdinal (hδ_props k).2 (hok ▸ ho)
  rw [← hok]
  rcases ((hok ▸ ho).subset_iff_eq_or_mem hm_ord).mp hsub with heq | hmem
  · exact ZFSet.mem_insert_iff.mpr (Or.inl heq)
  · exact ZFSet.mem_insert_iff.mpr (Or.inr hmem)
-- Step 2: Block posets `Q k ∈ em0.M`, top elements `oneQ k`, `blk`, and atomlessness!
noncomputable def Q (k : ℕ) : ZFSet.{u} :=
  (stageE em0 (δ (k + 1))).sep fun q =>
    (∀ ξ ∈ δ (k + 1), ∃ a, ZFSet.pair ξ a ∈ q) ∧
    (∀ ξ ∈ δ k, ∀ a, ZFSet.pair ξ a ∈ q → a = ∅)
theorem hQ_mem : ∀ k : ℕ, Q.{u} k ∈ em0.M := by
  intro k
  let fmQ : Fm := .and
    (FmOps.ball 1 (FmOps.ex (FmOps.inst3 2 1 0 FmOps.fmApp)))
    (FmOps.ball 2 (.all (FmOps.imp (FmOps.inst3 2 1 0 FmOps.fmApp) (FmOps.inst1 0 FmOps.fmIsEmpty))))
  obtain ⟨Qk, hQkM, hQk_spec⟩ := em0.zfc.separation fmQ
    (fun j => match j with | 0 => δ (k + 1) | _ => δ k)
    (fun j => by cases j with | zero => exact (hδ_props (k + 1)).1 | succ _ => exact (hδ_props k).1)
    (stageE em0 (δ (k + 1))) (stage_mem em0 (hδ_props (k + 1)).1 (hδ_props (k + 1)).2).2.1
  have heq : Qk = Q k := by
    ext q; dsimp only [Q]; rw [hQk_spec q, ZFSet.mem_sep]
    refine and_congr_right fun hqE => ?_
    have hqM := em0.zfc.trans _ (stage_mem em0 (hδ_props (k + 1)).1 (hδ_props (k + 1)).2).2.1 q hqE
    dsimp only [fmQ]; simp only [Sat]
    refine and_congr ?_ ?_
    · rw [FmOps.sat_ball em0.zfc.trans (by simp [cons, (hδ_props (k + 1)).1])]
      refine forall₂_congr fun ξ hξ => ?_
      rw [FmOps.sat_ex]
      constructor
      · rintro ⟨a, _, ha⟩
        rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em0.zfc.trans (by simp [Function.comp, cons, hqM])] at ha
        exact ⟨a, ha⟩
      · rintro ⟨a, ha⟩
        have haM := em0.zfc.trans _ (em0.zfc.trans _ (em0.zfc.trans q hqM _ ha) ({ξ, a} : ZFSet.{u}) (by simp [ZFSet.pair])) a (by simp)
        exact ⟨a, haM, by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp em0.zfc.trans (by simp [Function.comp, cons, hqM])]; exact ha⟩
    · rw [FmOps.sat_ball em0.zfc.trans (by simp [cons, (hδ_props k).1])]
      refine forall₂_congr fun ξ hξ => ?_
      constructor
      · intro h a ha
        have haM := em0.zfc.trans _ (em0.zfc.trans _ (em0.zfc.trans q hqM _ ha) ({ξ, a} : ZFSet.{u}) (by simp [ZFSet.pair])) a (by simp)
        have h1 := h a haM
        rw [FmOps.sat_imp, FmOps.inst3, FmOps.inst1, FmOps.sat_rename, FmOps.sat_rename,
          FmOps.sat_fmApp em0.zfc.trans (by simp [Function.comp, cons, hqM]),
          FmOps.sat_fmIsEmpty em0.zfc.trans (by simp [Function.comp, cons, haM])] at h1
        exact h1 ha
      · intro h a haM
        rw [FmOps.sat_imp, FmOps.inst3, FmOps.inst1, FmOps.sat_rename, FmOps.sat_rename,
          FmOps.sat_fmApp em0.zfc.trans (by simp [Function.comp, cons, hqM]),
          FmOps.sat_fmIsEmpty em0.zfc.trans (by simp [Function.comp, cons, haM])]
        exact h a
  exact heq ▸ hQkM
noncomputable def oneQ (k : ℕ) : ZFSet.{u} := ZFSet.range fun ξ : δ (k + 1) => ZFSet.pair ξ.1 ∅
theorem honeQ_mem : ∀ k : ℕ, oneQ.{u} k ∈ Q k := by
  intro k
  let fmP0 : Fm := FmOps.inst3 0 1 2 FmOps.fmIsOPair
  obtain ⟨oSet, hoM, ho_spec⟩ := em0.zfc.replacement fmP0 (fun _ => ∅) (fun _ => em0.empty_mem)
    (δ (k + 1)) (hδ_props (k + 1)).1 (by
      intro ξ hξ
      have hξM := em0.zfc.trans _ (hδ_props (k + 1)).1 ξ hξ
      refine ⟨ZFSet.pair ξ ∅, ⟨em0.pair_mem hξM em0.empty_mem, ?_⟩, fun y ⟨hyM, hs⟩ => ?_⟩
      · dsimp only [fmP0]; rw [FmOps.inst3, FmOps.sat_rename,
          FmOps.sat_fmIsOPair em0.zfc.trans (by simp [Function.comp, cons, em0.pair_mem hξM em0.empty_mem])]; rfl
      · dsimp only [fmP0] at hs; rw [FmOps.inst3, FmOps.sat_rename,
          FmOps.sat_fmIsOPair em0.zfc.trans (by simp [Function.comp, cons, hyM])] at hs; exact hs)
  have ho_eq : oSet = oneQ k := by
    ext z; dsimp only [oneQ]; rw [ho_spec z, ZFSet.mem_range]
    constructor
    · rintro ⟨hzM, ξ, hξ, hs⟩
      dsimp only [fmP0] at hs; rw [FmOps.inst3, FmOps.sat_rename,
        FmOps.sat_fmIsOPair em0.zfc.trans (by simp [Function.comp, cons, hzM])] at hs
      exact ⟨⟨ξ, hξ⟩, hs.symm⟩
    · rintro ⟨⟨ξ, hξ⟩, rfl⟩
      have hξM := em0.zfc.trans _ (hδ_props (k + 1)).1 ξ hξ
      refine ⟨em0.pair_mem hξM em0.empty_mem, ξ, hξ, ?_⟩
      dsimp only [fmP0]; rw [FmOps.inst3, FmOps.sat_rename,
        FmOps.sat_fmIsOPair em0.zfc.trans (by simp [Function.comp, cons, em0.pair_mem hξM em0.empty_mem])]; rfl
  refine ZFSet.mem_sep.mpr ⟨(mem_stageE_iff em0 (hδ_props (k + 1)).1 (hδ_props (k + 1)).2 _).mpr
    ⟨ho_eq ▸ hoM, δ (k + 1), Or.inr rfl, ⟨fun p hp => by
      obtain ⟨⟨ξ, hξ⟩, rfl⟩ := ZFSet.mem_range.mp hp; exact ⟨ξ, hξ, ∅, rfl⟩,
      fun ξ hξ => ⟨∅, ZFSet.mem_range.mpr ⟨⟨ξ, hξ⟩, rfl⟩, fun b hb => by
        obtain ⟨⟨ξ', _⟩, he⟩ := ZFSet.mem_range.mp hb; obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he; subst e1; exact e2.symm⟩⟩,
      fun ξ hξ a hξa => by
        obtain ⟨⟨ξ', _⟩, he⟩ := ZFSet.mem_range.mp hξa; obtain ⟨_, e2⟩ := ZFSet.pair_inj.mp he; subst e2
        exact empty_mem_stageA em0 (em0.zfc.trans _ (hδ_props (k + 1)).1 ξ hξ) ((hδ_props (k + 1)).2.mem hξ)⟩,
    fun ξ hξ => ⟨∅, ZFSet.mem_range.mpr ⟨⟨ξ, hξ⟩, rfl⟩⟩,
    fun ξ _ a hξa => by obtain ⟨⟨_, _⟩, he⟩ := ZFSet.mem_range.mp hξa; exact (ZFSet.pair_inj.mp he).2.symm⟩
theorem hle_oneQ : ∀ k q, leE q (oneQ.{u} k) := fun k q ξ a hξa ha => by
  obtain ⟨⟨_, _⟩, he⟩ := ZFSet.mem_range.mp hξa
  exact (ha (ZFSet.pair_inj.mp he).2.symm).elim
-- Atomlessness of `Q k`:
theorem hQ_atomless : ∀ k, ∀ q ∈ Q.{u} k, ∃ q0 ∈ Q k, ∃ q1 ∈ Q k,
    leE q0 q ∧ leE q1 q ∧ ∀ r ∈ Q k, ¬ (leE r q0 ∧ leE r q1) := by
  intro k q hq
  obtain ⟨hqE, hqdom, hq0⟩ := ZFSet.mem_sep.mp hq
  obtain ⟨hqM, δq, hδq, hfunc, hval⟩ := (mem_stageE_iff em0 (hδ_props (k + 1)).1 (hδ_props (k + 1)).2 q).mp hqE
  have hδq_eq : δq = δ (k + 1) := by
    rcases hδq with hlt | rfl
    · obtain ⟨a, ha⟩ := hqdom δq hlt
      obtain ⟨ξ', hξ', _, he⟩ := hfunc.1 _ ha
      obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he
      exact (ZFSet.mem_irrefl _ hξ').elim
    · rfl
  subst hδq_eq
  let ξ0 := δ k
  have hξ0_in : ξ0 ∈ δ (k + 1) := hδ_step k
  obtain ⟨f, hfq, hfu⟩ := hfunc.2 ξ0 hξ0_in
  have hfA : f ∈ stageA em0 ξ0 := hval ξ0 hξ0_in f hfq
  obtain ⟨f0, hf0A, f1, hf1A, hff0, hff1, hf0ne, hf1ne, hincomp⟩ :=
    stageA_split em0 (hδ_props k).1 (hδ_props k).2 hfA
  -- Build `q_del := q.sep (· ≠ pair ξ0 f) ∈ em0.M`
  have hpairM := em0.zfc.trans q hqM _ hfq
  obtain ⟨qDel, hqDelM, hqDel_spec⟩ := em0.zfc.separation (.neg (.eq 0 1)) (fun _ => ZFSet.pair ξ0 f)
    (fun _ => hpairM) q hqM
  have hqDel_iff : ∀ z, z ∈ qDel ↔ z ∈ q ∧ z ≠ ZFSet.pair ξ0 f := fun z => by
    rw [hqDel_spec z]; rfl
  have hins_mem : ∀ {x y : ZFSet.{u}}, x ∈ em0.M → y ∈ em0.M → insert x y ∈ em0.M := fun {x y} hx hy => by
    have hs : ({x} : ZFSet.{u}) ∈ em0.M := by rw [← ZFSet.pair_eq_singleton]; exact em0.zfc.pairing _ hx _ hx
    have heq : insert x y = ({x} : ZFSet.{u}) ∪ y := by ext z; simp [ZFSet.mem_insert_iff]
    exact heq ▸ em0.union2_mem hs hy
  have hmkQ : ∀ fi, fi ∈ stageA em0 ξ0 → f ⊆ fi →
      insert (ZFSet.pair ξ0 fi) qDel ∈ Q k ∧ leE (insert (ZFSet.pair ξ0 fi) qDel) q := by
    intro fi hfiA hffi
    have hfiM := em0.zfc.trans _ (stage_mem em0 (hδ_props k).1 (hδ_props k).2).2.2.2 fi hfiA
    have hqiM := hins_mem (em0.pair_mem (hδ_props k).1 hfiM) hqDelM
    have hqi_mem : ∀ ξ a, ZFSet.pair ξ a ∈ insert (ZFSet.pair ξ0 fi) qDel ↔
        (ξ = ξ0 ∧ a = fi) ∨ (ξ ≠ ξ0 ∧ ZFSet.pair ξ a ∈ q) := fun ξ a => by
      rw [ZFSet.mem_insert_iff, hqDel_iff, ZFSet.pair_inj]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hmem, hne⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · refine Or.inr ⟨fun hξ => hne ?_, hmem⟩
          subst hξ; exact congrArg (ZFSet.pair ξ0) (hfu a hmem)
      · rintro (⟨rfl, rfl⟩ | ⟨hne, hmem⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hmem, fun he => hne (ZFSet.pair_inj.mp he).1⟩
    refine ⟨ZFSet.mem_sep.mpr ⟨(mem_stageE_iff em0 (hδ_props (k + 1)).1 (hδ_props (k + 1)).2 _).mpr
      ⟨hqiM, δ (k + 1), Or.inr rfl, ⟨fun p hp => by
        rcases ZFSet.mem_insert_iff.mp hp with rfl | hpd
        · exact ⟨ξ0, hξ0_in, fi, rfl⟩
        · exact hfunc.1 p ((hqDel_iff p).mp hpd).1,
      fun ξ hξ => by
        by_cases hξeq : ξ = ξ0
        · subst hξeq
          refine ⟨fi, (hqi_mem ξ0 fi).mpr (Or.inl ⟨rfl, rfl⟩), fun b hb => ?_⟩
          rcases (hqi_mem ξ0 b).mp hb with ⟨_, rfl⟩ | ⟨hne, _⟩
          · rfl
          · exact (hne rfl).elim
        · obtain ⟨a, haq, hau⟩ := hfunc.2 ξ hξ
          refine ⟨a, (hqi_mem ξ a).mpr (Or.inr ⟨hξeq, haq⟩), fun b hb => ?_⟩
          rcases (hqi_mem ξ b).mp hb with ⟨h, _⟩ | ⟨_, hbq⟩
          · exact (hξeq h).elim
          · exact hau b hbq⟩,
      fun ξ hξ a hξa => by
        rcases (hqi_mem ξ a).mp hξa with ⟨rfl, rfl⟩ | ⟨_, haq⟩
        · exact hfiA
        · exact hval ξ hξ a haq⟩,
      fun ξ hξ => by
        by_cases hξeq : ξ = ξ0
        · subst hξeq; exact ⟨fi, (hqi_mem ξ0 fi).mpr (Or.inl ⟨rfl, rfl⟩)⟩
        · obtain ⟨a, haq, _⟩ := hfunc.2 ξ hξ; exact ⟨a, (hqi_mem ξ a).mpr (Or.inr ⟨hξeq, haq⟩)⟩,
      fun ξ hξ a hξa => by
        rcases (hqi_mem ξ a).mp hξa with ⟨rfl, _⟩ | ⟨_, haq⟩
        · exact (ZFSet.mem_irrefl _ hξ).elim
        · exact hq0 ξ hξ a haq⟩,
      fun ξ a hqa _ => by
        by_cases hξeq : ξ = ξ0
        · subst hξeq
          have haeq : a = f := hfu a hqa
          exact ⟨fi, (hqi_mem ξ0 fi).mpr (Or.inl ⟨rfl, rfl⟩), haeq ▸ hffi⟩
        · exact ⟨a, (hqi_mem ξ a).mpr (Or.inr ⟨hξeq, hqa⟩), subset_rfl⟩⟩
  obtain ⟨hq0Q, hq0q⟩ := hmkQ f0 hf0A hff0
  obtain ⟨hq1Q, hq1q⟩ := hmkQ f1 hf1A hff1
  refine ⟨insert (ZFSet.pair ξ0 f0) qDel, hq0Q, insert (ZFSet.pair ξ0 f1) qDel, hq1Q, hq0q, hq1q, ?_⟩
  rintro r hrQ ⟨hr0, hr1⟩
  obtain ⟨hrE, _, _⟩ := ZFSet.mem_sep.mp hrQ
  obtain ⟨_, δr, hδr, hfuncr, hvalr⟩ := (mem_stageE_iff em0 (hδ_props (k + 1)).1 (hδ_props (k + 1)).2 r).mp hrE
  obtain ⟨b0, hb0r, hf0b0⟩ := hr0 ξ0 f0 (ZFSet.mem_insert_iff.mpr (Or.inl rfl)) hf0ne
  obtain ⟨b1, hb1r, hf1b1⟩ := hr1 ξ0 f1 (ZFSet.mem_insert_iff.mpr (Or.inl rfl)) hf1ne
  obtain ⟨ξ', hξ'r, _, he⟩ := hfuncr.1 _ hb0r
  obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he
  obtain ⟨b, _, hbu⟩ := hfuncr.2 ξ0 hξ'r
  have hb_eq : b0 = b1 := (hbu b0 hb0r).trans (hbu b1 hb1r).symm
  exact hincomp b0 (hvalr ξ0 hξ'r b0 hb0r) ⟨hf0b0, hb_eq ▸ hf1b1⟩
-- Step 3: `blk a k ∈ Q k`, `projE s p n ∈ stageE em0 (δ n)`, `ℂ_at`, `ℙ_at`, `ℝ_poset`!
noncomputable def blk (a : ZFSet.{u}) (k : ℕ) : ZFSet.{u} :=
  zeroBelow (δ k) (combineE (δ (k + 1)) (truncE (δ (k + 1)) a) (oneQ k))
theorem hblk_props : ∀ {m k : ℕ} {a : ZFSet.{u}}, a ∈ stageE em0 (δ m) →
    blk a k ∈ Q k ∧
    (∀ ξ ∈ δ (k + 1), ξ ∉ δ k → ∀ v, ZFSet.pair ξ v ∈ blk a k ↔
      ZFSet.pair ξ v ∈ a ∨ ((∀ u, ZFSet.pair ξ u ∉ a) ∧ v = ∅)) := by
  intro m k a ha
  have htr : truncE (δ (k + 1)) a ∈ stageE em0 (δ (k + 1)) :=
    truncE_mem_stageE em0 (hδ_props (k + 1)).1 (hδ_props (k + 1)).2 (hδ_props m).1 (hδ_props m).2 ha
  have htr_dom := stageE_dom_subset em0 (hδ_props (k + 1)).1 (hδ_props (k + 1)).2 htr
  have h1E : oneQ k ∈ stageE em0 (δ (k + 1)) := (ZFSet.mem_sep.mp (honeQ_mem k)).1
  let c1 := combineE (δ (k + 1)) (truncE (δ (k + 1)) a) (oneQ k)
  have hc1E : c1 ∈ stageE em0 (δ (k + 1)) :=
    combineE_mem_stageE em0 (hδ_props (k + 1)).1 (hδ_props (k + 1)).2
      (hδ_props (k + 1)).1 (hδ_props (k + 1)).2 subset_rfl htr h1E
  have h0_dom : ∀ η b, ZFSet.pair η b ∈ (∅ : ZFSet.{u}) → η ∈ δ k := fun _ _ h => (ZFSet.notMem_empty _ h).elim
  have hblkE : blk a k ∈ stageE em0 (δ (k + 1)) :=
    combineE_mem_stageE em0 (hδ_props k).1 (hδ_props k).2 (hδ_props (k + 1)).1 (hδ_props (k + 1)).2
      ((hδ_props (k + 1)).2.subset_of_mem (hδ_step k)) (empty_mem_stageE em0 (hδ_props k).1 (hδ_props k).2) hc1E
  have hc1_mem : ∀ ξ ∈ δ (k + 1), ∀ v, ZFSet.pair ξ v ∈ c1 ↔
      ZFSet.pair ξ v ∈ a ∨ ((∀ u, ZFSet.pair ξ u ∉ a) ∧ v = ∅) := by
    intro ξ hξ v
    rw [pair_mem_combineE htr_dom]
    constructor
    · rintro (⟨_, hv⟩ | ⟨_, hnu, _, rfl⟩ | ⟨hno, _⟩)
      · exact Or.inl (pair_mem_truncE.mp hv).1
      · exact Or.inr ⟨fun u hu => hnu u (pair_mem_truncE.mpr ⟨hu, hξ⟩), rfl⟩
      · exact (hno hξ).elim
    · rintro (hv | ⟨hnu, rfl⟩)
      · exact Or.inl ⟨hξ, pair_mem_truncE.mpr ⟨hv, hξ⟩⟩
      · exact Or.inr (Or.inl ⟨hξ, fun u hu => hnu u (pair_mem_truncE.mp hu).1,
          ⟨∅, ZFSet.mem_range.mpr ⟨⟨ξ, hξ⟩, rfl⟩⟩, rfl⟩)
  have hblk_hi : ∀ ξ ∈ δ (k + 1), ξ ∉ δ k → ∀ v, ZFSet.pair ξ v ∈ blk a k ↔
      ZFSet.pair ξ v ∈ a ∨ ((∀ u, ZFSet.pair ξ u ∉ a) ∧ v = ∅) := by
    intro ξ hξ hnot v
    dsimp only [blk, zeroBelow]; rw [pair_mem_combineE h0_dom]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hc1v⟩)
      · exact (hnot h).elim
      · exact (hnot h).elim
      · exact (hc1_mem ξ hξ v).mp hc1v
    · intro h; exact Or.inr (Or.inr ⟨hnot, (hc1_mem ξ hξ v).mpr h⟩)
  refine ⟨ZFSet.mem_sep.mpr ⟨hblkE, fun ξ hξ => ?_, fun ξ hξ v hξv => ?_⟩, hblk_hi⟩
  · by_cases hξk : ξ ∈ δ k
    · refine ⟨∅, ?_⟩
      dsimp only [blk, zeroBelow]; rw [pair_mem_combineE h0_dom]
      refine Or.inr (Or.inl ⟨hξk, fun _ h => ZFSet.notMem_empty _ h, ?_, rfl⟩)
      by_cases hex : ∃ u, ZFSet.pair ξ u ∈ a
      · obtain ⟨u, hu⟩ := hex; exact ⟨u, (hc1_mem ξ hξ u).mpr (Or.inl hu)⟩
      · push Not at hex; exact ⟨∅, (hc1_mem ξ hξ ∅).mpr (Or.inr ⟨hex, rfl⟩)⟩
    · by_cases hex : ∃ u, ZFSet.pair ξ u ∈ a
      · obtain ⟨u, hu⟩ := hex; exact ⟨u, (hblk_hi ξ hξ hξk u).mpr (Or.inl hu)⟩
      · push Not at hex; exact ⟨∅, (hblk_hi ξ hξ hξk ∅).mpr (Or.inr ⟨hex, rfl⟩)⟩
  · dsimp only [blk, zeroBelow] at hξv; rw [pair_mem_combineE h0_dom] at hξv
    rcases hξv with ⟨_, h0⟩ | ⟨_, _, _, rfl⟩ | ⟨hno, _⟩
    · exact (ZFSet.notMem_empty _ h0).elim
    · rfl
    · exact (hno hξ).elim
-- Define `ℂ_at n`, `ℙ_at n`, `ℂ_poset`, `ℙ_poset`, `leP`, `leP_set`, `ℝ_poset`, `leR_set`, `oneR`:
noncomputable def C_at (n : ℕ) : ZFSet.{u} :=
  (ZFSet.powerset (ZFSet.prod (natZF n) twoZF)).sep fun s => ZFSet.IsFunc (natZF n) twoZF s
noncomputable def P_at (n : ℕ) : ZFSet.{u} :=
  (ZFSet.powerset (ZFSet.prod (natZF.{u} n) (ZFSet.iUnion fun k : Fin n => ZFSet.prod (Q.{u} k.1) (Q.{u} k.1)))).sep fun p =>
    FmOps.IsFuncOn (natZF.{u} n) p ∧ ∀ k : Fin n, ∀ z, ZFSet.pair (natZF.{u} k.1) z ∈ p → z ∈ ZFSet.prod (Q.{u} k.1) (Q.{u} k.1)
theorem hmem_C_at : ∀ n s, s ∈ C_at.{u} n ↔ ZFSet.IsFunc (natZF n) twoZF s := fun n s => by
  dsimp only [C_at]; rw [ZFSet.mem_sep, ZFSet.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
theorem hmem_P_at : ∀ n p, p ∈ P_at.{u} n ↔
    FmOps.IsFuncOn (natZF n) p ∧ ∀ k : Fin n, ∀ z, ZFSet.pair (natZF k.1) z ∈ p → z ∈ ZFSet.prod (Q k.1) (Q k.1) := by
  intro n p; dsimp only [P_at]; rw [ZFSet.mem_sep, ZFSet.mem_powerset]
  refine ⟨fun h => h.2, fun ⟨hf, hv⟩ => ⟨fun z hz => ?_, hf, hv⟩⟩
  obtain ⟨x0, hx0, y0, rfl⟩ := hf.1 z hz
  obtain ⟨k, hkn, rfl⟩ := mem_natZF_iff.mp hx0
  exact ZFSet.pair_mem_prod.mpr ⟨hx0, ZFSet.mem_iUnion.mpr ⟨⟨k, hkn⟩, hv ⟨k, hkn⟩ y0 hz⟩⟩
theorem hC_at_sub_em0 : ∀ n s, s ∈ C_at.{u} n → s ∈ em0.M := by
  intro n s hs
  have hfunc := (hmem_C_at n s).mp hs
  let f : Fin n → ZFSet.{u} := fun k =>
    ZFSet.pair (natZF k.1) (Classical.choose (hfunc.2 (natZF k.1) (natZF_mem_natZF.mpr k.2)))
  have hseq : s = ZFSet.range f := by
    ext z; rw [ZFSet.mem_range]
    constructor
    · intro hz
      obtain ⟨a, ha, b, _, rfl⟩ := ZFSet.mem_prod.mp (hfunc.1 hz)
      obtain ⟨k, hkn, rfl⟩ := mem_natZF_iff.mp ha
      refine ⟨⟨k, hkn⟩, ?_⟩
      have hsp := Classical.choose_spec (hfunc.2 (natZF k) (natZF_mem_natZF.mpr hkn))
      exact congrArg (ZFSet.pair (natZF k)) (hsp.2 b hz).symm
    · rintro ⟨⟨k, hkn⟩, rfl⟩
      exact (Classical.choose_spec (hfunc.2 (natZF k) (natZF_mem_natZF.mpr hkn))).1
  rw [hseq]
  refine finRange_mem_em em0 f fun k => em0.pair_mem (natZF_mem_em em0 k.1) ?_
  have hmem := (Classical.choose_spec (hfunc.2 (natZF k.1) (natZF_mem_natZF.mpr k.2))).1
  exact em0.zfc.trans twoZF (twoZF_mem em0) _ (ZFSet.pair_mem_prod.mp (hfunc.1 hmem)).2
theorem hP_at_sub_em0 : ∀ n p, p ∈ P_at.{u} n → p ∈ em0.M := by
  intro n p hp
  obtain ⟨hfunc, hval⟩ := (hmem_P_at n p).mp hp
  let f : Fin n → ZFSet.{u} := fun k =>
    ZFSet.pair (natZF k.1) (Classical.choose (hfunc.2 (natZF k.1) (natZF_mem_natZF.mpr k.2)))
  have hpeq : p = ZFSet.range f := by
    ext z; rw [ZFSet.mem_range]
    constructor
    · intro hz
      obtain ⟨a, ha, b, rfl⟩ := hfunc.1 z hz
      obtain ⟨k, hkn, rfl⟩ := mem_natZF_iff.mp ha
      refine ⟨⟨k, hkn⟩, ?_⟩
      have hsp := Classical.choose_spec (hfunc.2 (natZF k) (natZF_mem_natZF.mpr hkn))
      exact congrArg (ZFSet.pair (natZF k)) (hsp.2 b hz).symm
    · rintro ⟨⟨k, hkn⟩, rfl⟩
      exact (Classical.choose_spec (hfunc.2 (natZF k) (natZF_mem_natZF.mpr hkn))).1
  rw [hpeq]
  refine finRange_mem_em em0 f fun k => em0.pair_mem (natZF_mem_em em0 k.1) ?_
  have hmem := (Classical.choose_spec (hfunc.2 (natZF k.1) (natZF_mem_natZF.mpr k.2))).1
  exact em0.zfc.trans _ (em0.prod_mem (hQ_mem k.1) (hQ_mem k.1)) _ (hval k _ hmem)
noncomputable def C_poset : ZFSet.{u} := ZFSet.iUnion C_at
noncomputable def P_poset : ZFSet.{u} := ZFSet.iUnion P_at
noncomputable def leP (p' p : ZFSet.{u}) : Prop :=
  ∀ k : ℕ, ∀ a0 a1, ZFSet.pair (natZF k) (ZFSet.pair a0 a1) ∈ p →
    ∃ b0 b1, ZFSet.pair (natZF k) (ZFSet.pair b0 b1) ∈ p' ∧ leE b0 a0 ∧ leE b1 a1
noncomputable def leP_set : ZFSet.{u} := (ZFSet.prod P_poset P_poset).sep fun z =>
  ∃ p' ∈ P_poset, ∃ p ∈ P_poset, z = ZFSet.pair p' p ∧ leP p' p
theorem hmem_leP_set : ∀ {p' p}, ZFSet.pair p' p ∈ leP_set.{u} ↔ p' ∈ P_poset ∧ p ∈ P_poset ∧ leP p' p := fun {p' p} => by
  dsimp only [leP_set]; rw [ZFSet.mem_sep]
  exact ⟨fun ⟨_, a, ha, b, hb, he, hle⟩ => by obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he; exact ⟨ha, hb, hle⟩,
    fun ⟨ha, hb, hle⟩ => ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩, p', ha, p, hb, rfl, hle⟩⟩
theorem h0_C_at : (∅ : ZFSet.{u}) ∈ C_at 0 := (hmem_C_at 0 ∅).mpr
  ⟨fun _ h => (ZFSet.notMem_empty _ h).elim, fun _ h => (ZFSet.notMem_empty _ (natZF_zero ▸ h)).elim⟩
theorem h0_P_at : (∅ : ZFSet.{u}) ∈ P_at 0 := (hmem_P_at 0 ∅).mpr
  ⟨⟨fun _ h => (ZFSet.notMem_empty _ h).elim, fun _ h => (ZFSet.notMem_empty _ (natZF_zero ▸ h)).elim⟩,
   fun k => Fin.elim0 k⟩
theorem hPreP : IsPreorder P_poset.{u} leP_set ∅ := by
  refine ⟨ZFSet.sep_subset, ZFSet.mem_iUnion.mpr ⟨0, h0_P_at⟩,
    fun p hp => hmem_leP_set.mpr ⟨hp, hp, fun k a0 a1 h => ⟨a0, a1, h, leE_refl _, leE_refl _⟩⟩,
    fun r hr q hq p hp hrq hqp => hmem_leP_set.mpr ⟨hr, hp, fun k a0 a1 ha => by
      obtain ⟨b0, b1, hb, hba0, hba1⟩ := (hmem_leP_set.mp hqp).2.2 k a0 a1 ha
      obtain ⟨c0, c1, hc, hcb0, hcb1⟩ := (hmem_leP_set.mp hrq).2.2 k b0 b1 hb
      exact ⟨c0, c1, hc, leE_trans hcb0 hba0, leE_trans hcb1 hba1⟩⟩,
    fun p hp => hmem_leP_set.mpr ⟨hp, ZFSet.mem_iUnion.mpr ⟨0, h0_P_at⟩, fun _ _ _ h => (ZFSet.notMem_empty _ h).elim⟩⟩
theorem hP_at_len_le : ∀ {m n p' p}, p' ∈ P_at.{u} m → p ∈ P_at n → leP p' p → n ≤ m := by
  intro m n p' p hp' hp hle
  by_contra hlt; push Not at hlt
  obtain ⟨hf, hv⟩ := (hmem_P_at n p).mp hp
  obtain ⟨hf', _⟩ := (hmem_P_at m p').mp hp'
  obtain ⟨z, hz, _⟩ := hf.2 (natZF m) (natZF_mem_natZF.mpr hlt)
  obtain ⟨a0, _, a1, _, rfl⟩ := ZFSet.mem_prod.mp (hv ⟨m, hlt⟩ z hz)
  obtain ⟨b0, b1, hb, _, _⟩ := hle m a0 a1 hz
  obtain ⟨x0, hx0, _, he⟩ := hf'.1 _ hb
  obtain ⟨e1, _⟩ := ZFSet.pair_inj.mp he
  rw [← e1] at hx0
  exact Nat.lt_irrefl m (natZF_mem_natZF.mp hx0)
theorem hC_at_len_le : ∀ {m n s' s}, s' ∈ C_at.{u} m → s ∈ C_at n → s ⊆ s' → n ≤ m := by
  intro m n s' s hs' hs hsub
  by_contra hlt; push Not at hlt
  have hf := (hmem_C_at n s).mp hs
  have hf' := (hmem_C_at m s').mp hs'
  obtain ⟨b, hb, _⟩ := hf.2 (natZF m) (natZF_mem_natZF.mpr hlt)
  have hbm := (ZFSet.pair_mem_prod.mp (hf'.1 (hsub hb))).1
  exact Nat.lt_irrefl m (natZF_mem_natZF.mp hbm)
theorem hC_at_len_uniq : ∀ {m n s}, s ∈ C_at.{u} m → s ∈ C_at n → m = n := fun h1 h2 =>
  le_antisymm (hC_at_len_le h2 h1 subset_rfl) (hC_at_len_le h1 h2 subset_rfl)
theorem hP_at_len_uniq : ∀ {m n p}, p ∈ P_at.{u} m → p ∈ P_at n → m = n := fun h1 h2 =>
  le_antisymm (hP_at_len_le h2 h1 (fun _ a0 a1 h => ⟨a0, a1, h, leE_refl _, leE_refl _⟩))
    (hP_at_len_le h1 h2 (fun _ a0 a1 h => ⟨a0, a1, h, leE_refl _, leE_refl _⟩))
-- Helper: pad `s ∈ C_at n` to `C_at m` (`n ≤ m`), and pad `p ∈ P_at n` to `P_at m` (`n ≤ m`)!
noncomputable def padC (s : ZFSet.{u}) (n m : ℕ) (b : ZFSet.{u}) : ZFSet.{u} :=
  s ∪ ZFSet.range fun k : {k : ℕ // n ≤ k ∧ k < m} => ZFSet.pair (natZF k.1) b
theorem hpadC : ∀ {n m : ℕ} {s b : ZFSet.{u}}, n ≤ m → s ∈ C_at n → b ∈ twoZF →
    padC s n m b ∈ C_at m ∧ s ⊆ padC s n m b ∧
    (∀ k : ℕ, n ≤ k → k < m → ZFSet.pair (natZF k) b ∈ padC s n m b) := by
  intro n m s b hnm hs hb
  have hf := (hmem_C_at n s).mp hs
  refine ⟨(hmem_C_at m _).mpr ⟨fun z hz => ?_, fun a ha => ?_⟩,
    fun _ h => ZFSet.mem_union.mpr (Or.inl h),
    fun k hnk hkm => ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_range.mpr ⟨⟨k, hnk, hkm⟩, rfl⟩))⟩
  · rcases ZFSet.mem_union.mp hz with h1 | h2
    · obtain ⟨x0, hx0, y0, hy0, rfl⟩ := ZFSet.mem_prod.mp (hf.1 h1)
      obtain ⟨k, hkn, rfl⟩ := mem_natZF_iff.mp hx0
      exact ZFSet.pair_mem_prod.mpr ⟨natZF_mem_natZF.mpr (lt_of_lt_of_le hkn hnm), hy0⟩
    · obtain ⟨⟨k, _, hkm⟩, rfl⟩ := ZFSet.mem_range.mp h2
      exact ZFSet.pair_mem_prod.mpr ⟨natZF_mem_natZF.mpr hkm, hb⟩
  · obtain ⟨k, hkm, rfl⟩ := mem_natZF_iff.mp ha
    by_cases hkn : k < n
    · obtain ⟨y, hys, hyu⟩ := hf.2 (natZF k) (natZF_mem_natZF.mpr hkn)
      refine ⟨y, ZFSet.mem_union.mpr (Or.inl hys), fun y' hy' => ?_⟩
      rcases ZFSet.mem_union.mp hy' with h1 | h2
      · exact hyu y' h1
      · obtain ⟨⟨k', hnk', _⟩, he⟩ := ZFSet.mem_range.mp h2
        have hkk : k' = k := natZF_inj.mp (ZFSet.pair_inj.mp he).1; omega
    · refine ⟨b, ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_range.mpr ⟨⟨k, Nat.le_of_not_lt hkn, hkm⟩, rfl⟩)), fun y' hy' => ?_⟩
      rcases ZFSet.mem_union.mp hy' with h1 | h2
      · have hkn' : k < n := natZF_mem_natZF.mp (ZFSet.pair_mem_prod.mp (hf.1 h1)).1; omega
      · obtain ⟨⟨k', _, _⟩, he⟩ := ZFSet.mem_range.mp h2
        exact (ZFSet.pair_inj.mp he).2.symm
noncomputable def padP (p : ZFSet.{u}) (n m : ℕ) : ZFSet.{u} :=
  p ∪ ZFSet.range fun k : {k : ℕ // n ≤ k ∧ k < m} => ZFSet.pair (natZF k.1) (ZFSet.pair (oneQ k.1) (oneQ k.1))
theorem hpadP : ∀ {n m : ℕ} {p : ZFSet.{u}}, n ≤ m → p ∈ P_at n →
    padP p n m ∈ P_at m ∧ leP (padP p n m) p := by
  intro n m p hnm hp
  obtain ⟨hf, hv⟩ := (hmem_P_at n p).mp hp
  refine ⟨(hmem_P_at m _).mpr ⟨⟨fun z hz => ?_, fun a ha => ?_⟩, fun ⟨k, hkm⟩ z hz => ?_⟩,
    fun k a0 a1 ha => ⟨a0, a1, ZFSet.mem_union.mpr (Or.inl ha), leE_refl _, leE_refl _⟩⟩
  · rcases ZFSet.mem_union.mp hz with h1 | h2
    · obtain ⟨x0, hx0, y0, rfl⟩ := hf.1 z h1
      obtain ⟨k, hkn, rfl⟩ := mem_natZF_iff.mp hx0
      exact ⟨natZF k, natZF_mem_natZF.mpr (lt_of_lt_of_le hkn hnm), y0, rfl⟩
    · obtain ⟨⟨k, _, hkm⟩, rfl⟩ := ZFSet.mem_range.mp h2
      exact ⟨natZF k, natZF_mem_natZF.mpr hkm, ZFSet.pair (oneQ k) (oneQ k), rfl⟩
  · obtain ⟨k, hkm, rfl⟩ := mem_natZF_iff.mp ha
    by_cases hkn : k < n
    · obtain ⟨y, hyp, hyu⟩ := hf.2 (natZF k) (natZF_mem_natZF.mpr hkn)
      refine ⟨y, ZFSet.mem_union.mpr (Or.inl hyp), fun y' hy' => ?_⟩
      rcases ZFSet.mem_union.mp hy' with h1 | h2
      · exact hyu y' h1
      · obtain ⟨⟨k', hnk', _⟩, he⟩ := ZFSet.mem_range.mp h2
        have hkk : k' = k := natZF_inj.mp (ZFSet.pair_inj.mp he).1; omega
    · refine ⟨ZFSet.pair (oneQ k) (oneQ k),
        ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_range.mpr ⟨⟨k, Nat.le_of_not_lt hkn, hkm⟩, rfl⟩)), fun y' hy' => ?_⟩
      rcases ZFSet.mem_union.mp hy' with h1 | h2
      · obtain ⟨x0, hx0, _, he⟩ := hf.1 _ h1
        have hkn' : k < n := natZF_mem_natZF.mp ((ZFSet.pair_inj.mp he).1 ▸ hx0); omega
      · obtain ⟨⟨k', _, _⟩, he⟩ := ZFSet.mem_range.mp h2
        have hkk : k' = k := natZF_inj.mp (ZFSet.pair_inj.mp he).1
        subst hkk; exact (ZFSet.pair_inj.mp he).2.symm
  · rcases ZFSet.mem_union.mp hz with h1 | h2
    · obtain ⟨x0, hx0, _, he⟩ := hf.1 _ h1
      have hkn : k < n := natZF_mem_natZF.mp ((ZFSet.pair_inj.mp he).1 ▸ hx0)
      exact hv ⟨k, hkn⟩ z h1
    · obtain ⟨⟨k', _, _⟩, he⟩ := ZFSet.mem_range.mp h2
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
      have hkk : k' = k := natZF_inj.mp e1; subst hkk; subst e2
      exact ZFSet.pair_mem_prod.mpr ⟨honeQ_mem k', honeQ_mem k'⟩
noncomputable def R_at (n : ℕ) : ZFSet.{u} := ZFSet.prod (C_at n) (ZFSet.prod (P_at n) (P_at n))
noncomputable def R_poset : ZFSet.{u} := ZFSet.iUnion R_at
noncomputable def leR_set : ZFSet.{u} := (ZFSet.prod R_poset R_poset).sep fun z =>
  ∃ s' p' h' s p h,
    ZFSet.pair s' (ZFSet.pair p' h') ∈ R_poset ∧
    ZFSet.pair s (ZFSet.pair p h) ∈ R_poset ∧
    z = ZFSet.pair (ZFSet.pair s' (ZFSet.pair p' h')) (ZFSet.pair s (ZFSet.pair p h)) ∧
    s ⊆ s' ∧ leP p' p ∧ leP h' h
noncomputable def oneR : ZFSet.{u} := ZFSet.pair ∅ (ZFSet.pair ∅ ∅)
theorem hmem_R_poset : ∀ {r}, r ∈ R_poset.{u} ↔ ∃ n s p h, s ∈ C_at n ∧ p ∈ P_at n ∧ h ∈ P_at n ∧ r = ZFSet.pair s (ZFSet.pair p h) := by
  intro r; dsimp only [R_poset, R_at]; rw [ZFSet.mem_iUnion]
  constructor
  · rintro ⟨n, hr⟩
    obtain ⟨s, hs, ph, hph, rfl⟩ := ZFSet.mem_prod.mp hr
    obtain ⟨p, hp, h, hh, rfl⟩ := ZFSet.mem_prod.mp hph
    exact ⟨n, s, p, h, hs, hp, hh, rfl⟩
  · rintro ⟨n, s, p, h, hs, hp, hh, rfl⟩
    exact ⟨n, ZFSet.pair_mem_prod.mpr ⟨hs, ZFSet.pair_mem_prod.mpr ⟨hp, hh⟩⟩⟩
theorem hmem_leR_set : ∀ {s' p' h' s p h},
    ZFSet.pair (ZFSet.pair s' (ZFSet.pair p' h')) (ZFSet.pair s (ZFSet.pair p h)) ∈ leR_set.{u} ↔
      ZFSet.pair s' (ZFSet.pair p' h') ∈ R_poset ∧ ZFSet.pair s (ZFSet.pair p h) ∈ R_poset ∧
      s ⊆ s' ∧ leP p' p ∧ leP h' h := by
  intro s' p' h' s p h; dsimp only [leR_set]; rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, s1, p1, h1, s2, p2, h2, hr1, hr2, heq, hsub, hlp, hlh⟩
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp heq
    obtain ⟨rfl, e1'⟩ := ZFSet.pair_inj.mp e1; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e1'
    obtain ⟨rfl, e2'⟩ := ZFSet.pair_inj.mp e2; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2'
    exact ⟨hr1, hr2, hsub, hlp, hlh⟩
  · rintro ⟨hr1, hr2, hsub, hlp, hlh⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hr1, hr2⟩, s', p', h', s, p, h, hr1, hr2, rfl, hsub, hlp, hlh⟩
theorem hPreR : IsPreorder R_poset.{u} leR_set oneR := by
  refine ⟨ZFSet.sep_subset, hmem_R_poset.mpr ⟨0, ∅, ∅, ∅, h0_C_at, h0_P_at, h0_P_at, rfl⟩,
    fun r hr => by
      obtain ⟨n, s, p, h, hs, hp, hh, rfl⟩ := hmem_R_poset.mp hr
      exact hmem_leR_set.mpr ⟨hr, hr, subset_rfl, fun _ a0 a1 ha => ⟨a0, a1, ha, leE_refl _, leE_refl _⟩,
        fun _ a0 a1 ha => ⟨a0, a1, ha, leE_refl _, leE_refl _⟩⟩,
    fun r1 hr1 r2 hr2 r3 hr3 h12 h23 => by
      obtain ⟨_, s1, p1, h1, _, _, _, rfl⟩ := hmem_R_poset.mp hr1
      obtain ⟨_, s2, p2, h2, _, _, _, rfl⟩ := hmem_R_poset.mp hr2
      obtain ⟨_, s3, p3, h3, _, _, _, rfl⟩ := hmem_R_poset.mp hr3
      obtain ⟨_, _, hs12, hp12, hh12⟩ := hmem_leR_set.mp h12
      obtain ⟨_, _, hs23, hp23, hh23⟩ := hmem_leR_set.mp h23
      exact hmem_leR_set.mpr ⟨hr1, hr3, hs23.trans hs12,
        fun k a0 a1 ha => let ⟨b0, b1, hb, h1, h2⟩ := hp23 k a0 a1 ha; let ⟨c0, c1, hc, h3, h4⟩ := hp12 k b0 b1 hb; ⟨c0, c1, hc, leE_trans h3 h1, leE_trans h4 h2⟩,
        fun k a0 a1 ha => let ⟨b0, b1, hb, h1, h2⟩ := hh23 k a0 a1 ha; let ⟨c0, c1, hc, h3, h4⟩ := hh12 k b0 b1 hb; ⟨c0, c1, hc, leE_trans h3 h1, leE_trans h4 h2⟩⟩,
    fun r hr => by
      obtain ⟨_, s, p, h, _, _, _, rfl⟩ := hmem_R_poset.mp hr
      exact hmem_leR_set.mpr ⟨hr, hmem_R_poset.mpr ⟨0, ∅, ∅, ∅, h0_C_at, h0_P_at, h0_P_at, rfl⟩,
        fun _ hz => (ZFSet.notMem_empty _ hz).elim,
        fun _ _ _ hz => (ZFSet.notMem_empty _ hz).elim,
        fun _ _ _ hz => (ZFSet.notMem_empty _ hz).elim⟩⟩
-- Step 4: `pickCoord`, `projE`, `embedP`, `transName`, `R1_dot`, `δ_fn`, `checkSeq`, `checkQSeq`!
noncomputable def pickCoord (s p : ZFSet.{u}) (k : ℕ) : ZFSet.{u} :=
  open Classical in
  if h : ∃ a0 a1, ZFSet.pair (natZF k) (ZFSet.pair a0 a1) ∈ p then
    if ZFSet.pair (natZF k) oneZF ∈ s then Classical.choose (Classical.choose_spec h) else Classical.choose h
  else oneQ k
theorem hpickCoord_spec : ∀ {n s p} (k : Fin n), s ∈ C_at.{u} n → p ∈ P_at n →
    ∀ a0 a1, ZFSet.pair (natZF k.1) (ZFSet.pair a0 a1) ∈ p →
      (ZFSet.pair (natZF k.1) ∅ ∈ s → pickCoord s p k.1 = a0) ∧
      (ZFSet.pair (natZF k.1) oneZF ∈ s → pickCoord s p k.1 = a1) ∧
      pickCoord s p k.1 ∈ Q k.1 := by
  intro n s p k hs hp a0 a1 hpa
  obtain ⟨hfp, hvp⟩ := (hmem_P_at n p).mp hp
  have hfs := (hmem_C_at n s).mp hs
  have hex : ∃ x0 x1, ZFSet.pair (natZF k.1) (ZFSet.pair x0 x1) ∈ p := ⟨a0, a1, hpa⟩
  have hsp := Classical.choose_spec (Classical.choose_spec hex)
  obtain ⟨z0, _, hzu⟩ := hfp.2 (natZF k.1) (natZF_mem_natZF.mpr k.2)
  have hpeq : ZFSet.pair (Classical.choose hex) (Classical.choose (Classical.choose_spec hex)) = ZFSet.pair a0 a1 :=
    (hzu _ hsp).trans (hzu _ hpa).symm
  obtain ⟨e0, e1⟩ := ZFSet.pair_inj.mp hpeq
  obtain ⟨ha0Q, ha1Q⟩ := ZFSet.pair_mem_prod.mp (hvp k _ hpa)
  refine ⟨fun hs0 => ?_, fun hs1 => ?_, ?_⟩
  · have hnot1 : ZFSet.pair (natZF k.1) oneZF ∉ s := fun hs1 => by
      obtain ⟨b0, _, hbu⟩ := hfs.2 (natZF k.1) (natZF_mem_natZF.mpr k.2)
      exact zero_ne_oneZF ((hbu ∅ hs0).trans (hbu oneZF hs1).symm)
    dsimp only [pickCoord]; rw [dif_pos hex, if_neg hnot1, e0]
  · dsimp only [pickCoord]; rw [dif_pos hex, if_pos hs1, e1]
  · dsimp only [pickCoord]; rw [dif_pos hex]; split_ifs <;> [exact e1 ▸ ha1Q; exact e0 ▸ ha0Q]
noncomputable def projE (s p : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => combineE (δ n) (projE s p n) (pickCoord s p n)
theorem hprojE_props : ∀ {n s p}, s ∈ C_at.{u} n → p ∈ P_at n →
    ∀ m ≤ n, projE s p m ∈ stageE em0 (δ m) ∧
    (∀ k : ℕ, k < m → ∀ ξ ∈ δ (k + 1), ξ ∉ δ k → ∀ v,
      ZFSet.pair ξ v ∈ projE s p m ↔ ZFSet.pair ξ v ∈ pickCoord s p k) := by
  intro n s p hs hp m
  induction m with
  | zero =>
    intro _; exact ⟨empty_mem_stageE em0 (hδ_props 0).1 (hδ_props 0).2, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ m ih =>
    intro hm
    obtain ⟨hpmE, hpm_hi⟩ := ih (Nat.le_of_succ_le hm)
    have hdom_m := stageE_dom_subset em0 (hδ_props m).1 (hδ_props m).2 hpmE
    obtain ⟨hfp, hvp⟩ := (hmem_P_at n p).mp hp
    obtain ⟨z, hz, _⟩ := hfp.2 (natZF m) (natZF_mem_natZF.mpr hm)
    obtain ⟨a0, _, a1, _, rfl⟩ := ZFSet.mem_prod.mp (hvp ⟨m, hm⟩ z hz)
    have hpcQ : pickCoord s p m ∈ Q m := (hpickCoord_spec ⟨m, hm⟩ hs hp a0 a1 hz).2.2
    have hpcE : pickCoord s p m ∈ stageE em0 (δ (m + 1)) := (ZFSet.mem_sep.mp hpcQ).1
    have hcombE : projE s p (m + 1) ∈ stageE em0 (δ (m + 1)) :=
      combineE_mem_stageE em0 (hδ_props m).1 (hδ_props m).2 (hδ_props (m + 1)).1 (hδ_props (m + 1)).2
        ((hδ_props (m + 1)).2.subset_of_mem (hδ_step m)) hpmE hpcE
    refine ⟨hcombE, fun k hkm ξ hξ1 hξ0 v => ?_⟩
    dsimp only [projE]; rw [pair_mem_combineE hdom_m]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
    · have hξm : ξ ∈ δ m := hδ_mono (Nat.succ_le_of_lt hlt) hξ1
      have hdef_m : ∃ u, ZFSet.pair ξ u ∈ projE s p m := by
        obtain ⟨z', hz', _⟩ := hfp.2 (natZF k) (natZF_mem_natZF.mpr (lt_trans hlt hm))
        obtain ⟨b0, _, b1, _, rfl⟩ := ZFSet.mem_prod.mp (hvp ⟨k, lt_trans hlt hm⟩ z' hz')
        obtain ⟨_, hdomk, _⟩ := ZFSet.mem_sep.mp (hpickCoord_spec ⟨k, lt_trans hlt hm⟩ hs hp b0 b1 hz').2.2
        obtain ⟨u, hu⟩ := hdomk ξ hξ1
        exact ⟨u, (hpm_hi k hlt ξ hξ1 hξ0 u).mpr hu⟩
      constructor
      · rintro (⟨_, hv⟩ | ⟨_, hnu, _, _⟩ | ⟨hno, _⟩)
        · exact (hpm_hi k hlt ξ hξ1 hξ0 v).mp hv
        · obtain ⟨u, hu⟩ := hdef_m; exact (hnu u hu).elim
        · exact (hno hξm).elim
      · intro hv; exact Or.inl ⟨hξm, (hpm_hi k hlt ξ hξ1 hξ0 v).mpr hv⟩
    · constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hv⟩)
        · exact (hξ0 h).elim
        · exact (hξ0 h).elim
        · exact hv
      · intro hv; exact Or.inr (Or.inr ⟨hξ0, hv⟩)
theorem hleE_projE_iff : ∀ {n s p q}, s ∈ C_at.{u} n → p ∈ P_at n → q ∈ classE em0 →
    (leE (projE s p n) q ↔
      ∀ ξ a, ZFSet.pair ξ a ∈ q → a ≠ ∅ →
        ∃ k : Fin n, ξ ∈ δ (k.1 + 1) ∧ ξ ∉ δ k.1 ∧ ∃ b, ZFSet.pair ξ b ∈ pickCoord s p k.1 ∧ a ⊆ b) := by
  intro n s p q hs hp _
  obtain ⟨hpnE, hpn_hi⟩ := hprojE_props hs hp n le_rfl
  have hdom := stageE_dom_subset em0 (hδ_props n).1 (hδ_props n).2 hpnE
  have hfind_blk : ∀ {ξ}, ξ ∈ δ n → ∃ k : Fin n, ξ ∈ δ (k.1 + 1) ∧ ξ ∉ δ k.1 := by
    intro ξ hξ
    have hex : ∃ m : ℕ, ξ ∈ δ (m + 1) := by
      cases n with | zero => exact (ZFSet.notMem_empty _ hξ).elim | succ n' => exact ⟨n', hξ⟩
    classical
    let k := Nat.find hex
    have hk1 : ξ ∈ δ (k + 1) := Nat.find_spec hex
    have hk0 : ξ ∉ δ k := by
      cases hk_eq : k with
      | zero => exact ZFSet.notMem_empty ξ
      | succ k' => exact Nat.find_min hex (by change k' < k; rw [hk_eq]; exact Nat.lt_succ_self k')
    have hkn : k < n := by
      by_contra hge; push Not at hge
      exact hk0 (hδ_mono hge hξ)
    exact ⟨⟨k, hkn⟩, hk1, hk0⟩
  constructor
  · intro hle ξ a hqa ha
    obtain ⟨b, hbp, hab⟩ := hle ξ a hqa ha
    obtain ⟨k, hk1, hk0⟩ := hfind_blk (hdom ξ b hbp)
    exact ⟨k, hk1, hk0, b, (hpn_hi k.1 k.2 ξ hk1 hk0 b).mp hbp, hab⟩
  · intro H ξ a hqa ha
    obtain ⟨k, hk1, hk0, b, hbk, hab⟩ := H ξ a hqa ha
    exact ⟨b, (hpn_hi k.1 k.2 ξ hk1 hk0 b).mpr hbk, hab⟩
-- `embedP s n a ∈ P_at n` for `s ∈ C_at n`, `a ∈ stageE em0 (δ n)`:
noncomputable def embedP (s : ZFSet.{u}) (n : ℕ) (a : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun k : Fin n =>
    open Classical in
    ZFSet.pair (natZF k.1) (if ZFSet.pair (natZF k.1) oneZF ∈ s
      then ZFSet.pair (oneQ k.1) (blk a k.1) else ZFSet.pair (blk a k.1) (oneQ k.1))
theorem hembedP_mem : ∀ {n s a}, s ∈ C_at.{u} n → a ∈ stageE em0 (δ n) → embedP s n a ∈ P_at n := by
  intro n s a _ ha
  refine (hmem_P_at n _).mpr ⟨⟨fun z hz => by
    obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hz; exact ⟨natZF k.1, natZF_mem_natZF.mpr k.2, _, rfl⟩,
    fun y hy => by
      obtain ⟨k, hkn, rfl⟩ := mem_natZF_iff.mp hy
      refine ⟨_, ZFSet.mem_range.mpr ⟨⟨k, hkn⟩, rfl⟩, fun w hw => ?_⟩
      obtain ⟨k', he⟩ := ZFSet.mem_range.mp hw
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
      have hk' : k' = ⟨k, hkn⟩ := Fin.ext (natZF_inj.mp e1)
      subst hk'; exact e2.symm⟩,
    fun k z hz => by
      obtain ⟨k', he⟩ := ZFSet.mem_range.mp hz
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
      have hk' : k' = k := Fin.ext (natZF_inj.mp e1); subst hk'; subst e2
      split_ifs
      · exact ZFSet.pair_mem_prod.mpr ⟨honeQ_mem k'.1, (hblk_props ha).1⟩
      · exact ZFSet.pair_mem_prod.mpr ⟨(hblk_props ha).1, honeQ_mem k'.1⟩⟩
-- `transName s n σ` translates `stageE em0 (δ n)`-names into `P_poset`-names!
noncomputable def transName (s : ZFSet.{u}) (n : ℕ) : ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank wellFounded_lt) fun σ rec =>
    ZFSet.range fun z : σ.sep (fun z => ∃ π a, z = ZFSet.pair π a ∧ a ∈ stageE em0 (δ n)) =>
      let π := Classical.choose (ZFSet.mem_sep.mp z.2).2
      let hπ := Classical.choose_spec (ZFSet.mem_sep.mp z.2).2
      let a := Classical.choose hπ
      let ha := Classical.choose_spec hπ
      ZFSet.pair (rec π (pair_fst_rank_lt (ha.1 ▸ (ZFSet.mem_sep.mp z.2).1))) (embedP s n a)
theorem hmem_transName : ∀ s n σ w, w ∈ transName.{u} s n σ ↔
    ∃ π a, ZFSet.pair π a ∈ σ ∧ a ∈ stageE em0 (δ n) ∧ ZFSet.pair (transName s n π) (embedP s n a) = w := by
  intro s n σ w
  dsimp only [transName]; rw [WellFounded.fix_eq, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨z, hz⟩, rfl⟩
    obtain ⟨hzσ, hex⟩ := ZFSet.mem_sep.mp hz
    let π := Classical.choose hex
    let hπ := Classical.choose_spec hex
    let a := Classical.choose hπ
    let ha := Classical.choose_spec hπ
    exact ⟨π, a, ha.1 ▸ hzσ, ha.2, rfl⟩
  · rintro ⟨π, a, hmem, haE, rfl⟩
    have hz : ZFSet.pair π a ∈ σ.sep (fun z => ∃ π' a', z = ZFSet.pair π' a' ∧ a' ∈ stageE em0 (δ n)) :=
      ZFSet.mem_sep.mpr ⟨hmem, π, a, rfl, haE⟩
    refine ⟨⟨ZFSet.pair π a, hz⟩, ?_⟩
    have hsp := Classical.choose_spec (Classical.choose_spec (ZFSet.mem_sep.mp hz).2)
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp hsp.1
    exact ZFSet.pair_inj.mpr ⟨congrArg (transName s n) e1.symm, congrArg (embedP s n) e2.symm⟩
-- `R1_k_dot`, `opName`, `R1_dot`, `δ_fn`, `checkSeq`, `checkQSeq`:
noncomputable def R1_k_dot (k : ℕ) : ZFSet.{u} :=
  (ZFSet.prod (ZFSet.range fun a : Q k => check ∅ a.1) P_poset).sep fun z =>
    ∃ a ∈ Q k, ∃ p ∈ P_poset, z = ZFSet.pair (check ∅ a) p ∧
      ∃ b0 b1, ZFSet.pair (natZF k) (ZFSet.pair b0 b1) ∈ p ∧ leE b1 a
noncomputable def opName (σ τ : ZFSet.{u}) : ZFSet.{u} :=
  ({ZFSet.pair ({ZFSet.pair σ ∅} : ZFSet.{u}) ∅,
    ZFSet.pair ({ZFSet.pair σ ∅, ZFSet.pair τ ∅} : ZFSet.{u}) ∅} : ZFSet.{u})
noncomputable def R1_dot : ZFSet.{u} :=
  ZFSet.range fun k : ℕ => ZFSet.pair (opName (check ∅ (natZF k)) (R1_k_dot k)) ∅
noncomputable def δ_fn : ZFSet.{u} := ZFSet.range fun k : ℕ => ZFSet.pair (natZF k) (δ k)
noncomputable def checkSeq : ZFSet.{u} := ZFSet.range fun k : ℕ => ZFSet.pair (natZF k) (check ∅ (natZF k))
noncomputable def bigQ : ZFSet.{u} := ZFSet.iUnion Q
noncomputable def checkQSeq : ZFSet.{u} := ZFSet.range fun a : bigQ => ZFSet.pair a.1 (check ∅ a.1)
noncomputable def E_set : ZFSet.{u} := M0_set.sep (· ∈ classE em0)
theorem hmem_E_set : ∀ q, q ∈ E_set.{u} ↔ q ∈ em0.M ∧ q ∈ classE em0 := fun q => by
  dsimp only [E_set]; rw [ZFSet.mem_sep, hmem_M0_set]
-- Step 5: Prove `HCount` for all seed sets and build `emW : ElemTransModel`!
theorem hC_sub_em0 : ∀ s ∈ C_poset.{u}, s ∈ em0.M := fun s hs => by
  obtain ⟨n, hsn⟩ := ZFSet.mem_iUnion.mp hs; exact hC_at_sub_em0 n s hsn
theorem hP_sub_em0 : ∀ p ∈ P_poset.{u}, p ∈ em0.M := fun p hp => by
  obtain ⟨n, hpn⟩ := ZFSet.mem_iUnion.mp hp; exact hP_at_sub_em0 n p hpn
theorem hR_sub_em0 : ∀ r ∈ R_poset.{u}, r ∈ em0.M := fun r hr => by
  obtain ⟨n, s, p, h, hs, hp, hh, rfl⟩ := hmem_R_poset.mp hr
  exact em0.pair_mem (hC_at_sub_em0 n s hs) (em0.pair_mem (hP_at_sub_em0 n p hp) (hP_at_sub_em0 n h hh))
theorem hhc_C : HCount C_poset.{u} := hcount_of_sub_em em0 hC_sub_em0
theorem hhc_P : HCount P_poset.{u} := hcount_of_sub_em em0 hP_sub_em0
theorem hhc_leP : HCount leP_set.{u} := hcount_of_sub_em em0 fun z hz => by
  obtain ⟨_, p', hp', p, hp, rfl, _⟩ := ZFSet.mem_sep.mp hz
  exact em0.pair_mem (hP_sub_em0 p' hp') (hP_sub_em0 p hp)
theorem hhc_R : HCount R_poset.{u} := hcount_of_sub_em em0 hR_sub_em0
theorem hhc_leR : HCount leR_set.{u} := hcount_of_sub_em em0 fun z hz => by
  obtain ⟨hprod, _⟩ := ZFSet.mem_sep.mp hz
  obtain ⟨r1, hr1, r2, hr2, rfl⟩ := ZFSet.mem_prod.mp hprod
  exact em0.pair_mem (hR_sub_em0 r1 hr1) (hR_sub_em0 r2 hr2)
theorem hhc_M0 : HCount M0_set.{u} := hcount_of_sub_em em0 fun z hz => (hmem_M0_set z).mp hz
theorem hhc_Eset : HCount E_set.{u} := hcount_of_sub_em em0 fun z hz => ((hmem_E_set z).mp hz).1
theorem hhc_α : HCount α.{u}.toZFSet := hcount_of_sub_em em0 fun z hz => ((hmem_α_set z).mp (hα_eq ▸ hz)).1
theorem hhc_x : HCount x.{u} := hcount_of_sub_em em0 fun z hz => by
  obtain ⟨_, m, n, rfl, _⟩ := ZFSet.mem_sep.mp hz
  exact em0.pair_mem (natZF_mem_em em0 m) (natZF_mem_em em0 n)
theorem hhc_δ : HCount δ_fn.{u} := hcount_of_sub_em em0 fun z hz => by
  obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hz; exact em0.pair_mem (natZF_mem_em em0 k) (hδ_props k).1
theorem hhc_ck : HCount checkSeq.{u} := hcount_of_sub_em em0 fun z hz => by
  obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hz
  exact em0.pair_mem (natZF_mem_em em0 k) (em0.check_mem em0.empty_mem (natZF_mem_em em0 k))
theorem hhc_ckQ : HCount checkQSeq.{u} := hcount_of_sub_em em0 fun z hz => by
  obtain ⟨⟨a, ha⟩, rfl⟩ := ZFSet.mem_range.mp hz
  obtain ⟨k, hak⟩ := ZFSet.mem_iUnion.mp ha
  have haM := em0.zfc.trans _ (hQ_mem k) a hak
  exact em0.pair_mem haM (em0.check_mem em0.empty_mem haM)
theorem hhc_R1k : ∀ k : ℕ, HCount (R1_k_dot.{u} k) := fun k => hcount_of_sub_em em0 fun z hz => by
  obtain ⟨_, a, ha, p, hp, rfl, _⟩ := ZFSet.mem_sep.mp hz
  exact em0.pair_mem (em0.check_mem em0.empty_mem (em0.zfc.trans _ (hQ_mem k) a ha)) (hP_sub_em0 p hp)
theorem hhc_opName : ∀ {σ τ}, HCount σ → HCount τ → HCount (opName σ τ) := fun hσ hτ =>
  hcount_pair_set
    (hcount_pair (hcount_singleton (hcount_pair hσ hcount_empty)) hcount_empty)
    (hcount_pair (hcount_pair_set (hcount_pair hσ hcount_empty) (hcount_pair hτ hcount_empty)) hcount_empty)
theorem hhc_R1 : HCount R1_dot.{u} := hcount_range _ fun k =>
  hcount_pair (hhc_opName (hcount_of_mem_em em0 (em0.check_mem em0.empty_mem (natZF_mem_em em0 k))) (hhc_R1k k)) hcount_empty
theorem hhc_transName : ∀ n s σ, s ∈ C_at.{u} n → σ ∈ em0.M → HCount (transName s n σ) := by
  intro n s σ hs hσM
  induction σ using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h σ ih =>
    refine HCount.intro ?_ ?_
    · have hsub_set : {w : ZFSet.{u} | w ∈ transName s n σ} ⊆
          Set.range (fun p : em0.M × em0.M => ZFSet.pair (transName s n p.1.1) (embedP s n p.2.1)) := by
        intro w hw
        obtain ⟨π, a, hmem, haE, rfl⟩ := (hmem_transName s n σ w).mp hw
        have hπM := em0.zfc.trans _ (em0.zfc.trans _ (em0.zfc.trans σ hσM _ hmem) ({π} : ZFSet.{u}) (by simp [ZFSet.pair])) π (by simp)
        have haM := em0.zfc.trans _ (stage_mem em0 (hδ_props n).1 (hδ_props n).2).2.1 a haE
        exact ⟨(⟨π, hπM⟩, ⟨a, haM⟩), rfl⟩
      exact (Set.countable_range _).mono hsub_set
    · intro w hw
      obtain ⟨π, a, hmem, haE, rfl⟩ := (hmem_transName s n σ w).mp hw
      have hπM := em0.zfc.trans _ (em0.zfc.trans _ (em0.zfc.trans σ hσM _ hmem) ({π} : ZFSet.{u}) (by simp [ZFSet.pair])) π (by simp)
      exact hcount_pair (ih π (pair_fst_rank_lt hmem) hπM)
        (hcount_of_mem_em em0 (hP_at_sub_em0 n _ (hembedP_mem hs haE)))
noncomputable def S_trans : Set ZFSet.{u} :=
  Set.range fun t : (Σ n : ℕ, {s : ZFSet.{u} // s ∈ C_at n}) × em0.M => transName t.1.2.1 t.1.1 t.2.1
instance instCountableCat (n : ℕ) : Countable {s : ZFSet.{u} // s ∈ C_at.{u} n} :=
  (em0.M_countable.mono fun s hs => hC_at_sub_em0 n s hs).to_subtype
theorem hS_trans_count : S_trans.{u}.Countable := Set.countable_range _
noncomputable def S_seed : Set ZFSet.{u} :=
  em0.M ∪ S_trans ∪ {M0_set, E_set, α.toZFSet, x, C_poset, P_poset, leP_set, R_poset, leR_set, R1_dot, δ_fn, checkSeq, checkQSeq}
theorem hS_seed_count : S_seed.{u}.Countable := by
  refine (em0.M_countable.union hS_trans_count).union ?_
  exact ((((((((((((Set.countable_singleton _).insert _).insert _).insert _).insert _).insert _).insert _).insert _).insert _).insert _).insert _).insert _).insert _
theorem hS_seed_hc : ∀ z ∈ S_seed.{u}, HCount z := by
  rintro z ((hz | hz) | hz)
  · exact hcount_of_mem_em em0 hz
  · obtain ⟨⟨⟨n, ⟨s, hs⟩⟩, ⟨σ, hσ⟩⟩, rfl⟩ := hz; exact hhc_transName n s σ hs hσ
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hhc_M0
    · exact hhc_Eset
    · exact hhc_α
    · exact hhc_x
    · exact hhc_C
    · exact hhc_P
    · exact hhc_leP
    · exact hhc_R
    · exact hhc_leR
    · exact hhc_R1
    · exact hhc_δ
    · exact hhc_ck
    · exact hhc_ckQ
noncomputable def emW : ElemTransModel.{u} :=
  Classical.choose (exists_elemTransModel_containing S_seed.{u} hS_seed_count.{u} hS_seed_hc.{u})
theorem hSW : S_seed.{u} ⊆ emW.{u}.M :=
  Classical.choose_spec (exists_elemTransModel_containing S_seed.{u} hS_seed_count.{u} hS_seed_hc.{u})
theorem hM0_sub_W : em0.{u}.M ⊆ emW.M := fun z hz => hSW (Or.inl (Or.inl hz))
theorem hM0W : M0_set.{u} ∈ emW.M := hSW (Or.inr (by simp))
theorem hEW : E_set.{u} ∈ emW.M := hSW (Or.inr (by simp))
theorem hxW : x.{u} ∈ emW.M := hSW (Or.inr (by simp))
theorem hPW : P_poset.{u} ∈ emW.M := hSW (Or.inr (by simp))
theorem hlePW : leP_set.{u} ∈ emW.M := hSW (Or.inr (by simp))
theorem hRW : R_poset.{u} ∈ emW.M := hSW (Or.inr (by simp))
theorem hR1W : R1_dot.{u} ∈ emW.M := hSW (Or.inr (by simp))
theorem hδW : δ_fn.{u} ∈ emW.M := hSW (Or.inr (by simp))
theorem hckW : checkSeq.{u} ∈ emW.M := hSW (Or.inr (by simp))
theorem hckQW : checkQSeq.{u} ∈ emW.M := hSW (Or.inr (by simp))
theorem htransW : ∀ n s σ, s ∈ C_at.{u} n → σ ∈ em0.M → transName s n σ ∈ emW.M := fun n s σ hs hσ =>
  hSW (Or.inl (Or.inr ⟨(⟨n, ⟨s, hs⟩⟩, ⟨σ, hσ⟩), rfl⟩))
-- Step 6: `emW.M`-generic filter `U` on `R_poset`, and projections `I_bool.{u}, I_set, G1, G2, G`!
noncomputable def U : ZFSet.{u} :=
  Classical.choose (exists_setGeneric_of_countable emW.{u}.M_countable hPreR.{u})
theorem hU : IsSetGeneric emW.{u}.M R_poset.{u} leR_set.{u} oneR.{u} U.{u} :=
  Classical.choose_spec (exists_setGeneric_of_countable emW.{u}.M_countable hPreR.{u})
-- `U` meets arbitrarily long conditions:
theorem hU_long : ∀ m : ℕ, ∃ n s p h, m ≤ n ∧ s ∈ C_at.{u} n ∧ p ∈ P_at n ∧ h ∈ P_at n ∧ ZFSet.pair s (ZFSet.pair p h) ∈ U := by
  intro m
  -- `D_m := { r ∈ R_poset | ∃ s p h, r = pair s (pair p h) ∧ ∀ k ∈ natZF m, ∃ b, pair k b ∈ s }` ∈ `emW.M`
  let fmDm : Fm := FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex
    (.and (FmOps.inst3 0 2 1 FmOps.fmIsOPair)
      (.and (FmOps.inst3 4 3 0 FmOps.fmIsOPair)
        (FmOps.ball 5 (FmOps.ex (FmOps.inst3 5 1 0 FmOps.fmApp))))))))
  obtain ⟨Dm, hDmM, hDm_spec⟩ := emW.zfc.separation fmDm (fun _ => natZF m) (fun _ => natZF_mem_em emW m) R_poset hRW
  have hDm_dense : ∀ r ∈ R_poset, ∃ r' ∈ Dm, ZFSet.pair r' r ∈ leR_set := by
    intro r hr
    obtain ⟨n, s, p, h, hs, hp, hh, rfl⟩ := hmem_R_poset.mp hr
    let n' := max n m
    obtain ⟨hs', hss', _⟩ := hpadC (le_max_left n m) hs (mem_twoZF.mpr (Or.inl rfl))
    have hp' := (hpadP (le_max_left n m) hp).1
    have hpp' := (hpadP (le_max_left n m) hp).2
    have hh' := (hpadP (le_max_left n m) hh).1
    have hhh' := (hpadP (le_max_left n m) hh).2
    let r' := ZFSet.pair (padC s n n' ∅) (ZFSet.pair (padP p n n') (padP h n n'))
    have hr'R : r' ∈ R_poset := hmem_R_poset.mpr ⟨n', _, _, _, hs', hp', hh', rfl⟩
    refine ⟨r', (hDm_spec r').mpr ⟨hr'R, ?_⟩, hmem_leR_set.mpr ⟨hr'R, hr, hss', hpp', hhh'⟩⟩
    have hs'M := hM0_sub_W (hC_at_sub_em0 n' _ hs')
    have hp'M := hM0_sub_W (hP_at_sub_em0 n' _ hp')
    have hh'M := hM0_sub_W (hP_at_sub_em0 n' _ hh')
    have hphM := emW.pair_mem hp'M hh'M
    have hr'M := emW.pair_mem hs'M hphM
    dsimp only [fmDm]; simp only [FmOps.sat_ex]
    refine ⟨padC s n n' ∅, hs'M, padP p n n', hp'M, padP h n n', hh'M, ZFSet.pair (padP p n n') (padP h n n'), hphM,
      by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hphM)]; rfl,
      by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hr'M)]; rfl, ?_⟩
    rw [FmOps.sat_ball emW.zfc.trans (by simp [cons, natZF_mem_em emW m])]
    intro k hk
    obtain ⟨j, hjm, rfl⟩ := mem_natZF_iff.mp hk
    obtain ⟨b, hb, _⟩ := ((hmem_C_at n' _).mp hs').2 (natZF j) (natZF_mem_natZF.mpr (lt_of_lt_of_le hjm (le_max_right n m)))
    rw [FmOps.sat_ex]
    refine ⟨b, emW.zfc.trans twoZF (twoZF_mem emW) b (ZFSet.pair_mem_prod.mp (((hmem_C_at n' _).mp hs').1 hb)).2,
      by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hs'M)]; exact hb⟩
  obtain ⟨r, hrU, hrDm⟩ := hU.meets Dm hDmM (fun z hz => (hDm_spec z).mp hz |>.1) hDm_dense
  obtain ⟨hrR, hsat⟩ := (hDm_spec r).mp hrDm
  obtain ⟨n, s, p, h, hs, hp, hh, rfl⟩ := hmem_R_poset.mp hrR
  have hrM := hM0_sub_W (hR_sub_em0 _ hrR)
  dsimp only [fmDm] at hsat; simp only [FmOps.sat_ex] at hsat
  rcases hsat with ⟨s1, hs1M, p1, _, h1, _, ph1, hph1M, hph1, hr1, hball⟩
  rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hph1M])] at hph1
  rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hrM])] at hr1
  simp only [Function.comp, cons] at hph1 hr1
  subst hph1; obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp hr1
  have hmn : m ≤ n := by
    by_contra hlt; push Not at hlt
    rw [FmOps.sat_ball emW.zfc.trans (by simp [cons, natZF_mem_em emW m])] at hball
    have hex := hball (natZF n) (natZF_mem_natZF.mpr hlt)
    rw [FmOps.sat_ex] at hex; rcases hex with ⟨b, _, hb⟩
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, hs1M])] at hb
    exact Nat.lt_irrefl n (natZF_mem_natZF.mp (ZFSet.pair_mem_prod.mp (((hmem_C_at n s).mp hs).1 hb)).1)
  exact ⟨n, s, p, h, hmn, hs, hp, hh, hrU⟩
-- Define `I_bool.{u}`, `I_set`, `G1`, `G2`, `G`, and `r1`:
noncomputable def I_bool (k : ℕ) : Bool :=
  open Classical in
  decide (∃ s p h, ZFSet.pair s (ZFSet.pair p h) ∈ U.{u} ∧ ZFSet.pair (natZF k) oneZF ∈ s)
theorem hI_iff : ∀ k s p h, ZFSet.pair s (ZFSet.pair p h) ∈ U.{u} →
    (ZFSet.pair (natZF k) oneZF ∈ s → I_bool.{u} k = true) ∧
    (ZFSet.pair (natZF k) ∅ ∈ s → I_bool.{u} k = false) := by
  intro k s p h hU1
  classical
  refine ⟨fun hs1 => by dsimp only [I_bool]; exact decide_eq_true ⟨s, p, h, hU1, hs1⟩, fun hs0 => ?_⟩
  dsimp only [I_bool]; rw [decide_eq_false_iff_not]
  rintro ⟨s', p', h', hU2, hs1'⟩
  obtain ⟨r, hrU, hr1, hr2⟩ := hU.filter.compat _ hU1 _ hU2
  obtain ⟨n, sr, pr, hr, hsr, _, _, rfl⟩ := hmem_R_poset.mp (hU.filter.sub hrU)
  have h0r := (hmem_leR_set.mp hr1).2.2.1 hs0
  have h1r := (hmem_leR_set.mp hr2).2.2.1 hs1'
  have hfsr := (hmem_C_at n sr).mp hsr
  obtain ⟨b, _, hbu⟩ := hfsr.2 (natZF k) (ZFSet.pair_mem_prod.mp (hfsr.1 h0r)).1
  exact zero_ne_oneZF ((hbu ∅ h0r).trans (hbu oneZF h1r).symm)
noncomputable def I_set : ZFSet.{u} := omegaZF.sep fun z => ∃ k : ℕ, z = natZF k ∧ I_bool.{u} k = true
theorem hmem_I_set : ∀ z, z ∈ I_set.{u} ↔ ∃ k : ℕ, z = natZF k ∧ I_bool.{u} k = true := by
  intro z; dsimp only [I_set]; rw [ZFSet.mem_sep]
  constructor
  · exact fun h => h.2
  · rintro ⟨k, rfl, hk⟩; exact ⟨natZF_mem_omega k, k, rfl, hk⟩
noncomputable def G1 : ZFSet.{u} := P_poset.sep fun p => ∃ s h, ZFSet.pair s (ZFSet.pair p h) ∈ U
noncomputable def G2 : ZFSet.{u} := P_poset.sep fun q => ∃ s p h, ZFSet.pair s (ZFSet.pair p h) ∈ U ∧ leP (swapP s p h) q
noncomputable def G : ZFSet.{u} := (M0_set.sep (· ∈ classE em0)).sep fun q =>
  ∃ n s p h, s ∈ C_at n ∧ p ∈ P_at n ∧ ZFSet.pair s (ZFSet.pair p h) ∈ U ∧ leE (projE s p n) q
-- Helper: `swapP` properties!
theorem hswapP_props : ∀ {n s p h}, s ∈ C_at.{u} n → p ∈ P_at n → h ∈ P_at n →
    swapP s p h ∈ P_at n ∧
    (∀ k : Fin n, ∀ a0 a1 b0 b1, ZFSet.pair (natZF k.1) (ZFSet.pair a0 a1) ∈ p → ZFSet.pair (natZF k.1) (ZFSet.pair b0 b1) ∈ h →
      (ZFSet.pair (natZF k.1) ∅ ∈ s → ZFSet.pair (natZF k.1) (ZFSet.pair a0 b1) ∈ swapP s p h) ∧
      (ZFSet.pair (natZF k.1) oneZF ∈ s → ZFSet.pair (natZF k.1) (ZFSet.pair b0 a1) ∈ swapP s p h)) := by
  intro n s p h hs hp hh
  have hfs := (hmem_C_at n s).mp hs
  obtain ⟨hfp, hvp⟩ := (hmem_P_at n p).mp hp
  obtain ⟨hfh, hvh⟩ := (hmem_P_at n h).mp hh
  have hpω : ∀ k v, ZFSet.pair k v ∈ p → k ∈ omegaZF := fun k v hkv => by
    obtain ⟨x0, hx0, _, he⟩ := hfp.1 _ hkv; obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he
    obtain ⟨j, _, rfl⟩ := mem_natZF_iff.mp hx0; exact natZF_mem_omega j
  refine ⟨(hmem_P_at n _).mpr ⟨⟨fun z hz => ?_, fun x0 hx0 => ?_⟩, fun k z hz => ?_⟩, fun k a0 a1 b0 b1 hpa hhb => ?_⟩
  · obtain ⟨k, a0, a1, b0, b1, hpa, _, hcases⟩ := (mem_swapP hpω).mp hz
    obtain ⟨x0, hx0, _, he⟩ := hfp.1 _ hpa; obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he
    rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨k, hx0, _, rfl⟩
  · obtain ⟨k, hkn, rfl⟩ := mem_natZF_iff.mp hx0
    obtain ⟨za, hza, hzu⟩ := hfp.2 (natZF k) (natZF_mem_natZF.mpr hkn)
    obtain ⟨a0, _, a1, _, rfl⟩ := ZFSet.mem_prod.mp (hvp ⟨k, hkn⟩ za hza)
    obtain ⟨zb, hzb, hzbu⟩ := hfh.2 (natZF k) (natZF_mem_natZF.mpr hkn)
    obtain ⟨b0, _, b1, _, rfl⟩ := ZFSet.mem_prod.mp (hvh ⟨k, hkn⟩ zb hzb)
    obtain ⟨bit, hbit, hbitu⟩ := hfs.2 (natZF k) (natZF_mem_natZF.mpr hkn)
    rcases mem_twoZF.mp (ZFSet.pair_mem_prod.mp (hfs.1 hbit)).2 with rfl | rfl
    · refine ⟨ZFSet.pair a0 b1, (mem_swapP hpω).mpr ⟨natZF k, a0, a1, b0, b1, hza, hzb, Or.inl ⟨hbit, rfl⟩⟩, fun y hy => ?_⟩
      obtain ⟨k', a0', a1', b0', b1', hpa', hhb', hc⟩ := (mem_swapP hpω).mp hy
      rcases hc with ⟨_, he⟩ | ⟨hs1, he⟩
      · obtain ⟨rfl, e2⟩ := ZFSet.pair_inj.mp he
        obtain ⟨ea0, _⟩ := ZFSet.pair_inj.mp ((hzu _ hpa').trans (hzu _ hza).symm)
        obtain ⟨_, eb1⟩ := ZFSet.pair_inj.mp ((hzbu _ hhb').trans (hzbu _ hzb).symm)
        rw [e2, ea0, eb1]
      · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he
        exact (zero_ne_oneZF ((hbitu ∅ hbit).trans (hbitu oneZF hs1).symm)).elim
    · refine ⟨ZFSet.pair b0 a1, (mem_swapP hpω).mpr ⟨natZF k, a0, a1, b0, b1, hza, hzb, Or.inr ⟨hbit, rfl⟩⟩, fun y hy => ?_⟩
      obtain ⟨k', a0', a1', b0', b1', hpa', hhb', hc⟩ := (mem_swapP hpω).mp hy
      rcases hc with ⟨hs0, he⟩ | ⟨_, he⟩
      · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he
        exact (zero_ne_oneZF ((hbitu ∅ hs0).trans (hbitu oneZF hbit).symm)).elim
      · obtain ⟨rfl, e2⟩ := ZFSet.pair_inj.mp he
        obtain ⟨_, ea1⟩ := ZFSet.pair_inj.mp ((hzu _ hpa').trans (hzu _ hza).symm)
        obtain ⟨eb0, _⟩ := ZFSet.pair_inj.mp ((hzbu _ hhb').trans (hzbu _ hzb).symm)
        rw [e2, eb0, ea1]
  · obtain ⟨k', a0, a1, b0, b1, hpa, hhb, hc⟩ := (mem_swapP hpω).mp hz
    rcases hc with ⟨_, he⟩ | ⟨_, he⟩
    · obtain ⟨rfl, e2⟩ := ZFSet.pair_inj.mp he
      obtain ⟨ha0, _⟩ := ZFSet.pair_mem_prod.mp (hvp k _ hpa)
      obtain ⟨_, hb1⟩ := ZFSet.pair_mem_prod.mp (hvh k _ hhb)
      exact e2 ▸ ZFSet.pair_mem_prod.mpr ⟨ha0, hb1⟩
    · obtain ⟨rfl, e2⟩ := ZFSet.pair_inj.mp he
      obtain ⟨_, ha1⟩ := ZFSet.pair_mem_prod.mp (hvp k _ hpa)
      obtain ⟨hb0, _⟩ := ZFSet.pair_mem_prod.mp (hvh k _ hhb)
      exact e2 ▸ ZFSet.pair_mem_prod.mpr ⟨hb0, ha1⟩
  · exact ⟨fun hs0 => (mem_swapP hpω).mpr ⟨natZF k.1, a0, a1, b0, b1, hpa, hhb, Or.inl ⟨hs0, rfl⟩⟩,
      fun hs1 => (mem_swapP hpω).mpr ⟨natZF k.1, a0, a1, b0, b1, hpa, hhb, Or.inr ⟨hs1, rfl⟩⟩⟩
theorem hswapP_mono : ∀ {n n' s s' p p' h h'}, s ∈ C_at.{u} n → p ∈ P_at n → h ∈ P_at n →
    s' ∈ C_at n' → p' ∈ P_at n' → h' ∈ P_at n' → s ⊆ s' → leP p' p → leP h' h →
    leP (swapP s' p' h') (swapP s p h) := by
  intro n n' s s' p p' h h' hs hp hh hs' hp' hh' hsub hlp hlh k c0 c1 hc
  have hpω : ∀ x v, ZFSet.pair x v ∈ p → x ∈ omegaZF := fun x v hxv => by
    obtain ⟨x0, hx0, _, he⟩ := ((hmem_P_at n p).mp hp).1.1 _ hxv; obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he
    obtain ⟨j, _, rfl⟩ := mem_natZF_iff.mp hx0; exact natZF_mem_omega j
  obtain ⟨k', a0, a1, b0, b1, hpa, hhb, hcases⟩ := (mem_swapP hpω).mp hc
  have hkn : k < n := by
    rcases hcases with ⟨_, he⟩ | ⟨_, he⟩
    · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he
      obtain ⟨x0, hx0, _, h1⟩ := ((hmem_P_at n p).mp hp).1.1 _ hpa
      exact natZF_mem_natZF.mp ((ZFSet.pair_inj.mp h1).1 ▸ hx0)
    · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he
      obtain ⟨x0, hx0, _, h1⟩ := ((hmem_P_at n p).mp hp).1.1 _ hpa
      exact natZF_mem_natZF.mp ((ZFSet.pair_inj.mp h1).1 ▸ hx0)
  have hkn' : k < n' := lt_of_lt_of_le hkn (hC_at_len_le hs' hs hsub)
  rcases hcases with ⟨hs0, he⟩ | ⟨hs1, he⟩
  · obtain ⟨rfl, e2⟩ := ZFSet.pair_inj.mp he; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2
    obtain ⟨a0', a1', hpa', ha0, _⟩ := hlp k c0 a1 hpa
    obtain ⟨b0', b1', hhb', _, hb1⟩ := hlh k b0 c1 hhb
    exact ⟨a0', b1', ((hswapP_props hs' hp' hh').2 ⟨k, hkn'⟩ a0' a1' b0' b1' hpa' hhb').1 (hsub hs0), ha0, hb1⟩
  · obtain ⟨rfl, e2⟩ := ZFSet.pair_inj.mp he; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2
    obtain ⟨a0', a1', hpa', _, ha1⟩ := hlp k a0 c1 hpa
    obtain ⟨b0', b1', hhb', hb0, _⟩ := hlh k c0 b1 hhb
    exact ⟨b0', a1', ((hswapP_props hs' hp' hh').2 ⟨k, hkn'⟩ a0' a1' b0' b1' hpa' hhb').2 (hsub hs1), hb0, ha1⟩
-- Helper: lift any `q' ∈ P_at n'` with `leP q' (swapP s p h)` back to `(s', p', h') ≤ (s, p, h)` with `swapP s' p' h' = q'`
-- AND freedom to replace the unselected component of `p'` at any ONE index `k0` (or keep all unselected components)!
theorem hlift_swap : ∀ {n n' s p h q'}, s ∈ C_at.{u} n → p ∈ P_at n → h ∈ P_at n →
    q' ∈ P_at n' → leP q' (swapP s p h) →
    ∀ (s' : ZFSet.{u}), s' ∈ C_at n' → s ⊆ s' →
    ∀ (u_override : ℕ → ZFSet.{u}),
      (∀ k : Fin n', u_override k.1 ∈ Q k.1) →
      (∀ k : Fin n, ∀ a0 a1, ZFSet.pair (natZF k.1) (ZFSet.pair a0 a1) ∈ p →
        (ZFSet.pair (natZF k.1) ∅ ∈ s → leE (u_override k.1) a1) ∧
        (ZFSet.pair (natZF k.1) oneZF ∈ s → leE (u_override k.1) a0)) →
    ∃ p' h', p' ∈ P_at n' ∧ h' ∈ P_at n' ∧ leP p' p ∧ leP h' h ∧ swapP s' p' h' = q' ∧
      ∀ k : Fin n', ∀ c0 c1, ZFSet.pair (natZF k.1) (ZFSet.pair c0 c1) ∈ p' →
        (ZFSet.pair (natZF k.1) ∅ ∈ s' → c1 = u_override k.1) ∧
        (ZFSet.pair (natZF k.1) oneZF ∈ s' → c0 = u_override k.1) := by
  intro n n' s p h q' hs hp hh hq' hle s' hs' hsub u_ov huQ hule
  have hnn' : n ≤ n' := hC_at_len_le hs' hs hsub
  obtain ⟨hfq', hvq'⟩ := (hmem_P_at n' q').mp hq'
  obtain ⟨hfp, hvp⟩ := (hmem_P_at n p).mp hp
  obtain ⟨hfh, hvh⟩ := (hmem_P_at n h).mp hh
  have hfs' := (hmem_C_at n' s').mp hs'
  let qAt (k : Fin n') : ZFSet.{u} × ZFSet.{u} :=
    let z := Classical.choose (hfq'.2 (natZF k.1) (natZF_mem_natZF.mpr k.2))
    have hz := (Classical.choose_spec (hfq'.2 (natZF k.1) (natZF_mem_natZF.mpr k.2))).1
    have hpr := ZFSet.mem_prod.mp (hvq' k z hz)
    (Classical.choose hpr, Classical.choose (Classical.choose_spec hpr).2)
  have hqAt_spec : ∀ k : Fin n', ZFSet.pair (natZF k.1) (ZFSet.pair (qAt k).1 (qAt k).2) ∈ q' ∧
      (qAt k).1 ∈ Q k.1 ∧ (qAt k).2 ∈ Q k.1 := fun k => by
    dsimp only [qAt]
    have hz := (Classical.choose_spec (hfq'.2 (natZF k.1) (natZF_mem_natZF.mpr k.2))).1
    have hpr := ZFSet.mem_prod.mp (hvq' k _ hz)
    have hsp1 := Classical.choose_spec hpr
    have hsp2 := Classical.choose_spec hsp1.2
    exact ⟨hsp2.2 ▸ hz, hsp1.1, hsp2.1⟩
  let hSelAt (k : Fin n') : ZFSet.{u} :=
    open Classical in
    if hk : k.1 < n then
      let zb := Classical.choose (hfh.2 (natZF k.1) (natZF_mem_natZF.mpr hk))
      have hzb := (Classical.choose_spec (hfh.2 (natZF k.1) (natZF_mem_natZF.mpr hk))).1
      have hpr := ZFSet.mem_prod.mp (hvh ⟨k.1, hk⟩ zb hzb)
      if ZFSet.pair (natZF k.1) oneZF ∈ s' then Classical.choose (Classical.choose_spec hpr).2 else Classical.choose hpr
    else oneQ k.1
  have hhSelAt_spec : ∀ k : Fin n', hSelAt k ∈ Q k.1 ∧
      ∀ (hk : k.1 < n) b0 b1, ZFSet.pair (natZF k.1) (ZFSet.pair b0 b1) ∈ h →
        (ZFSet.pair (natZF k.1) ∅ ∈ s' → hSelAt k = b0) ∧
        (ZFSet.pair (natZF k.1) oneZF ∈ s' → hSelAt k = b1) := by
    intro k
    refine ⟨?_, fun hk b0 b1 hhb => ?_⟩
    · dsimp only [hSelAt]; split_ifs with hk h1
      · exact (Classical.choose_spec (Classical.choose_spec (ZFSet.mem_prod.mp (hvh ⟨k.1, hk⟩ _ (Classical.choose_spec (hfh.2 (natZF k.1) (natZF_mem_natZF.mpr hk))).1))).2).1
      · exact (Classical.choose_spec (ZFSet.mem_prod.mp (hvh ⟨k.1, hk⟩ _ (Classical.choose_spec (hfh.2 (natZF k.1) (natZF_mem_natZF.mpr hk))).1))).1
      · exact honeQ_mem k.1
    · have hzb := (Classical.choose_spec (hfh.2 (natZF k.1) (natZF_mem_natZF.mpr hk)))
      have hpr := ZFSet.mem_prod.mp (hvh ⟨k.1, hk⟩ _ hzb.1)
      have hsp1 := Classical.choose_spec hpr
      have hsp2 := Classical.choose_spec hsp1.2
      have hbeq : ZFSet.pair (Classical.choose hpr) (Classical.choose hsp1.2) = ZFSet.pair b0 b1 :=
        hsp2.2.symm.trans ((hzb.2 _ hhb).symm)
      obtain ⟨e0, e1⟩ := ZFSet.pair_inj.mp hbeq
      refine ⟨fun hs0 => ?_, fun hs1 => ?_⟩
      · have hnot1 : ZFSet.pair (natZF k.1) oneZF ∉ s' := fun hs1 => by
          obtain ⟨b, _, hbu⟩ := hfs'.2 (natZF k.1) (natZF_mem_natZF.mpr k.2)
          exact zero_ne_oneZF ((hbu ∅ hs0).trans (hbu oneZF hs1).symm)
        dsimp only [hSelAt]; rw [dif_pos hk, if_neg hnot1, e0]
      · dsimp only [hSelAt]; rw [dif_pos hk, if_pos hs1, e1]
  let p' : ZFSet.{u} := ZFSet.range fun k : Fin n' =>
    open Classical in
    ZFSet.pair (natZF k.1) (if ZFSet.pair (natZF k.1) oneZF ∈ s'
      then ZFSet.pair (u_ov k.1) (qAt k).2 else ZFSet.pair (qAt k).1 (u_ov k.1))
  let h' : ZFSet.{u} := ZFSet.range fun k : Fin n' =>
    open Classical in
    ZFSet.pair (natZF k.1) (if ZFSet.pair (natZF k.1) oneZF ∈ s'
      then ZFSet.pair (qAt k).1 (hSelAt k) else ZFSet.pair (hSelAt k) (qAt k).2)
  have hp'P : p' ∈ P_at n' := (hmem_P_at n' p').mpr ⟨⟨fun z hz => by
    obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hz; exact ⟨natZF k.1, natZF_mem_natZF.mpr k.2, _, rfl⟩,
    fun y hy => by
      obtain ⟨k, hkn', rfl⟩ := mem_natZF_iff.mp hy
      refine ⟨_, ZFSet.mem_range.mpr ⟨⟨k, hkn'⟩, rfl⟩, fun w hw => ?_⟩
      obtain ⟨k', he⟩ := ZFSet.mem_range.mp hw; obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
      have hk' : k' = ⟨k, hkn'⟩ := Fin.ext (natZF_inj.mp e1); subst hk'; exact e2.symm⟩,
    fun k z hz => by
      obtain ⟨k', he⟩ := ZFSet.mem_range.mp hz; obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
      have hk' : k' = k := Fin.ext (natZF_inj.mp e1); subst hk'; subst e2
      split_ifs <;> exact ZFSet.pair_mem_prod.mpr ⟨by first | exact huQ k' | exact (hqAt_spec k').2.1,
        by first | exact (hqAt_spec k').2.2 | exact huQ k'⟩⟩
  have hh'P : h' ∈ P_at n' := (hmem_P_at n' h').mpr ⟨⟨fun z hz => by
    obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hz; exact ⟨natZF k.1, natZF_mem_natZF.mpr k.2, _, rfl⟩,
    fun y hy => by
      obtain ⟨k, hkn', rfl⟩ := mem_natZF_iff.mp hy
      refine ⟨_, ZFSet.mem_range.mpr ⟨⟨k, hkn'⟩, rfl⟩, fun w hw => ?_⟩
      obtain ⟨k', he⟩ := ZFSet.mem_range.mp hw; obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
      have hk' : k' = ⟨k, hkn'⟩ := Fin.ext (natZF_inj.mp e1); subst hk'; exact e2.symm⟩,
    fun k z hz => by
      obtain ⟨k', he⟩ := ZFSet.mem_range.mp hz; obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
      have hk' : k' = k := Fin.ext (natZF_inj.mp e1); subst hk'; subst e2
      split_ifs <;> exact ZFSet.pair_mem_prod.mpr ⟨by first | exact (hqAt_spec k').2.1 | exact (hhSelAt_spec k').1,
        by first | exact (hhSelAt_spec k').1 | exact (hqAt_spec k').2.2⟩⟩
  have hqAt_uniq : ∀ (k : Fin n') c0 c1, ZFSet.pair (natZF k.1) (ZFSet.pair c0 c1) ∈ q' →
      c0 = (qAt k).1 ∧ c1 = (qAt k).2 := fun k c0 c1 hmem => by
    obtain ⟨z0, _, hzu⟩ := hfq'.2 (natZF k.1) (natZF_mem_natZF.mpr k.2)
    exact ZFSet.pair_inj.mp ((hzu _ hmem).trans (hzu _ (hqAt_spec k).1).symm)
  refine ⟨p', h', hp'P, hh'P, ?_, ?_, ?_, ?_⟩
  · intro k a0 a1 hpa
    obtain ⟨x0, hx0, _, h1⟩ := hfp.1 _ hpa
    have hkn : k < n := natZF_mem_natZF.mp ((ZFSet.pair_inj.mp h1).1 ▸ hx0)
    have hkn' : k < n' := lt_of_lt_of_le hkn hnn'
    obtain ⟨zb, hzb, _⟩ := hfh.2 (natZF k) (natZF_mem_natZF.mpr hkn)
    obtain ⟨b0, _, b1, _, rfl⟩ := ZFSet.mem_prod.mp (hvh ⟨k, hkn⟩ zb hzb)
    obtain ⟨bit, hbit, _⟩ := ((hmem_C_at n s).mp hs).2 (natZF k) (natZF_mem_natZF.mpr hkn)
    rcases mem_twoZF.mp (ZFSet.pair_mem_prod.mp (((hmem_C_at n s).mp hs).1 hbit)).2 with rfl | rfl
    · have hnot1 : ZFSet.pair (natZF k) oneZF ∉ s' := fun hs1 => by
        obtain ⟨b, _, hbu⟩ := hfs'.2 (natZF k) (natZF_mem_natZF.mpr hkn')
        exact zero_ne_oneZF ((hbu ∅ (hsub hbit)).trans (hbu oneZF hs1).symm)
      have hsw := ((hswapP_props hs hp hh).2 ⟨k, hkn⟩ a0 a1 b0 b1 hpa hzb).1 hbit
      obtain ⟨c0, c1, hc, hc0, _⟩ := hle k a0 b1 hsw
      obtain ⟨rfl, rfl⟩ := hqAt_uniq ⟨k, hkn'⟩ c0 c1 hc
      refine ⟨(qAt ⟨k, hkn'⟩).1, u_ov k, ?_, hc0, (hule ⟨k, hkn⟩ a0 a1 hpa).1 hbit⟩
      exact ZFSet.mem_range.mpr ⟨⟨k, hkn'⟩, by dsimp only; rw [if_neg hnot1]⟩
    · have hbit1 : ZFSet.pair (natZF k) oneZF ∈ s := hbit
      have hsw := ((hswapP_props hs hp hh).2 ⟨k, hkn⟩ a0 a1 b0 b1 hpa hzb).2 hbit1
      obtain ⟨c0, c1, hc, _, hc1⟩ := hle k b0 a1 hsw
      obtain ⟨rfl, rfl⟩ := hqAt_uniq ⟨k, hkn'⟩ c0 c1 hc
      refine ⟨u_ov k, (qAt ⟨k, hkn'⟩).2, ?_, (hule ⟨k, hkn⟩ a0 a1 hpa).2 hbit1, hc1⟩
      exact ZFSet.mem_range.mpr ⟨⟨k, hkn'⟩, by rw [if_pos (hsub hbit1)]⟩
  · intro k b0 b1 hhb
    obtain ⟨x0, hx0, _, h1⟩ := hfh.1 _ hhb
    have hkn : k < n := natZF_mem_natZF.mp ((ZFSet.pair_inj.mp h1).1 ▸ hx0)
    have hkn' : k < n' := lt_of_lt_of_le hkn hnn'
    obtain ⟨za, hza, _⟩ := hfp.2 (natZF k) (natZF_mem_natZF.mpr hkn)
    obtain ⟨a0, _, a1, _, rfl⟩ := ZFSet.mem_prod.mp (hvp ⟨k, hkn⟩ za hza)
    obtain ⟨bit, hbit, _⟩ := ((hmem_C_at n s).mp hs).2 (natZF k) (natZF_mem_natZF.mpr hkn)
    rcases mem_twoZF.mp (ZFSet.pair_mem_prod.mp (((hmem_C_at n s).mp hs).1 hbit)).2 with rfl | rfl
    · have hnot1 : ZFSet.pair (natZF k) oneZF ∉ s' := fun hs1 => by
        obtain ⟨b, _, hbu⟩ := hfs'.2 (natZF k) (natZF_mem_natZF.mpr hkn')
        exact zero_ne_oneZF ((hbu ∅ (hsub hbit)).trans (hbu oneZF hs1).symm)
      have hsw := ((hswapP_props hs hp hh).2 ⟨k, hkn⟩ a0 a1 b0 b1 hza hhb).1 hbit
      obtain ⟨c0, c1, hc, _, hc1⟩ := hle k a0 b1 hsw
      obtain ⟨rfl, rfl⟩ := hqAt_uniq ⟨k, hkn'⟩ c0 c1 hc
      refine ⟨hSelAt ⟨k, hkn'⟩, (qAt ⟨k, hkn'⟩).2, ?_,
        ((hhSelAt_spec ⟨k, hkn'⟩).2 hkn b0 b1 hhb).1 (hsub hbit) ▸ leE_refl b0, hc1⟩
      exact ZFSet.mem_range.mpr ⟨⟨k, hkn'⟩, by dsimp only; rw [if_neg hnot1]⟩
    · have hbit1 : ZFSet.pair (natZF k) oneZF ∈ s := hbit
      have hsw := ((hswapP_props hs hp hh).2 ⟨k, hkn⟩ a0 a1 b0 b1 hza hhb).2 hbit1
      obtain ⟨c0, c1, hc, hc0, _⟩ := hle k b0 a1 hsw
      obtain ⟨rfl, rfl⟩ := hqAt_uniq ⟨k, hkn'⟩ c0 c1 hc
      refine ⟨(qAt ⟨k, hkn'⟩).1, hSelAt ⟨k, hkn'⟩, ?_, hc0,
        ((hhSelAt_spec ⟨k, hkn'⟩).2 hkn b0 b1 hhb).2 (hsub hbit1) ▸ leE_refl b1⟩
      exact ZFSet.mem_range.mpr ⟨⟨k, hkn'⟩, by rw [if_pos (hsub hbit1)]⟩
  · -- `swapP s' p' h' = q'`
    have hswP := (hswapP_props hs' hp'P hh'P).1
    obtain ⟨hfsw, _⟩ := (hmem_P_at n' _).mp hswP
    ext z
    have hpair_at : ∀ k : Fin n', ZFSet.pair (natZF k.1) (ZFSet.pair (qAt k).1 (qAt k).2) ∈ swapP s' p' h' := by
      intro k
      obtain ⟨bit, hbit, _⟩ := hfs'.2 (natZF k.1) (natZF_mem_natZF.mpr k.2)
      rcases mem_twoZF.mp (ZFSet.pair_mem_prod.mp (hfs'.1 hbit)).2 with rfl | rfl
      · have hnot1 : ZFSet.pair (natZF k.1) oneZF ∉ s' := fun hs1 => by
          obtain ⟨b, _, hbu⟩ := hfs'.2 (natZF k.1) (natZF_mem_natZF.mpr k.2)
          exact zero_ne_oneZF ((hbu ∅ hbit).trans (hbu oneZF hs1).symm)
        have hp_k : ZFSet.pair (natZF k.1) (ZFSet.pair (qAt k).1 (u_ov k.1)) ∈ p' :=
          ZFSet.mem_range.mpr ⟨k, by rw [if_neg hnot1]⟩
        have hh_k : ZFSet.pair (natZF k.1) (ZFSet.pair (hSelAt k) (qAt k).2) ∈ h' :=
          ZFSet.mem_range.mpr ⟨k, by rw [if_neg hnot1]⟩
        exact ((hswapP_props hs' hp'P hh'P).2 k _ _ _ _ hp_k hh_k).1 hbit
      · have hbit1 : ZFSet.pair (natZF k.1) oneZF ∈ s' := hbit
        have hp_k : ZFSet.pair (natZF k.1) (ZFSet.pair (u_ov k.1) (qAt k).2) ∈ p' :=
          ZFSet.mem_range.mpr ⟨k, by rw [if_pos hbit1]⟩
        have hh_k : ZFSet.pair (natZF k.1) (ZFSet.pair (qAt k).1 (hSelAt k)) ∈ h' :=
          ZFSet.mem_range.mpr ⟨k, by rw [if_pos hbit1]⟩
        exact ((hswapP_props hs' hp'P hh'P).2 k _ _ _ _ hp_k hh_k).2 hbit1
    constructor
    · intro hz
      obtain ⟨x0, hx0, y0, rfl⟩ := hfsw.1 z hz
      obtain ⟨k, hkn', rfl⟩ := mem_natZF_iff.mp hx0
      obtain ⟨y1, _, hyu⟩ := hfsw.2 (natZF k) (natZF_mem_natZF.mpr hkn')
      have heq := (hyu y0 hz).trans (hyu _ (hpair_at ⟨k, hkn'⟩)).symm
      exact heq ▸ (hqAt_spec ⟨k, hkn'⟩).1
    · intro hz
      obtain ⟨x0, hx0, y0, rfl⟩ := hfq'.1 z hz
      obtain ⟨k, hkn', rfl⟩ := mem_natZF_iff.mp hx0
      obtain ⟨y1, _, hyu⟩ := hfq'.2 (natZF k) (natZF_mem_natZF.mpr hkn')
      have heq := (hyu y0 hz).trans (hyu _ (hqAt_spec ⟨k, hkn'⟩).1).symm
      exact heq ▸ hpair_at ⟨k, hkn'⟩
  · intro k c0 c1 hpc
    obtain ⟨k', he⟩ := ZFSet.mem_range.mp hpc
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
    have hk' : k' = k := Fin.ext (natZF_inj.mp e1); subst hk'
    refine ⟨fun hs0 => ?_, fun hs1 => ?_⟩
    · have hnot1 : ZFSet.pair (natZF k'.1) oneZF ∉ s' := fun hs1 => by
        obtain ⟨b, _, hbu⟩ := hfs'.2 (natZF k'.1) (natZF_mem_natZF.mpr k'.2)
        exact zero_ne_oneZF ((hbu ∅ hs0).trans (hbu oneZF hs1).symm)
      rw [if_neg hnot1] at e2; exact (ZFSet.pair_inj.mp e2).2.symm
    · rw [if_pos hs1] at e2; exact (ZFSet.pair_inj.mp e2).1.symm
-- Step 7: Prove `IsSetGeneric emW.M P_poset leP_set ∅ G1` → `N1 := extModel emW.M G1` is ZFC!
theorem hG1_gen : IsSetGeneric emW.{u}.M P_poset leP_set ∅ G1 := by
  refine ⟨⟨fun p hp => (ZFSet.mem_sep.mp hp).1,
    ZFSet.mem_sep.mpr ⟨hPreP.one_mem, ∅, ∅, hU.filter.one_mem⟩, ?_, ?_⟩, ?_⟩
  · intro p hp q hq hle
    obtain ⟨hpP, s, h, hrU⟩ := ZFSet.mem_sep.mp hp
    obtain ⟨n, s', p', h', hs', hp', hh', heq⟩ := hmem_R_poset.mp (hU.filter.sub hrU)
    obtain ⟨rfl, e2⟩ := ZFSet.pair_inj.mp heq; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2
    obtain ⟨m, hqm⟩ := ZFSet.mem_iUnion.mp hq
    have hmn : m ≤ n := hP_at_len_le hp' hqm (hmem_leP_set.mp hle).2.2
    -- Truncate `s` and `h` to `m`!
    let sm := s.sep fun z => ∃ k < m, ∃ b, z = ZFSet.pair (natZF k) b
    let hm := h.sep fun z => ∃ k < m, ∃ v, z = ZFSet.pair (natZF k) v
    have hsm : sm ∈ C_at m := (hmem_C_at m sm).mpr ⟨fun z hz => by
      obtain ⟨hzs, k, hkm, b, rfl⟩ := ZFSet.mem_sep.mp hz
      exact ZFSet.pair_mem_prod.mpr ⟨natZF_mem_natZF.mpr hkm, (ZFSet.pair_mem_prod.mp (((hmem_C_at n s).mp hs').1 hzs)).2⟩,
      fun y hy => by
        obtain ⟨k, hkm, rfl⟩ := mem_natZF_iff.mp hy
        obtain ⟨b, hbs, hbu⟩ := ((hmem_C_at n s).mp hs').2 (natZF k) (natZF_mem_natZF.mpr (lt_of_lt_of_le hkm hmn))
        exact ⟨b, ZFSet.mem_sep.mpr ⟨hbs, k, hkm, b, rfl⟩, fun b' hb' => hbu b' (ZFSet.mem_sep.mp hb').1⟩⟩
    have hhm : hm ∈ P_at m := (hmem_P_at m hm).mpr ⟨⟨fun z hz => by
      obtain ⟨_, k, hkm, v, rfl⟩ := ZFSet.mem_sep.mp hz; exact ⟨natZF k, natZF_mem_natZF.mpr hkm, v, rfl⟩,
      fun y hy => by
        obtain ⟨k, hkm, rfl⟩ := mem_natZF_iff.mp hy
        obtain ⟨v, hvh, hvu⟩ := ((hmem_P_at n h).mp hh').1.2 (natZF k) (natZF_mem_natZF.mpr (lt_of_lt_of_le hkm hmn))
        exact ⟨v, ZFSet.mem_sep.mpr ⟨hvh, k, hkm, v, rfl⟩, fun v' hv' => hvu v' (ZFSet.mem_sep.mp hv').1⟩⟩,
      fun k z hz => ((hmem_P_at n h).mp hh').2 ⟨k.1, lt_of_lt_of_le k.2 hmn⟩ z (ZFSet.mem_sep.mp hz).1⟩
    have hrmR : ZFSet.pair sm (ZFSet.pair q hm) ∈ R_poset := hmem_R_poset.mpr ⟨m, sm, q, hm, hsm, hqm, hhm, rfl⟩
    have hrmU : ZFSet.pair sm (ZFSet.pair q hm) ∈ U := hU.filter.up _ hrU _ hrmR
      (hmem_leR_set.mpr ⟨hU.filter.sub hrU, hrmR, ZFSet.sep_subset, (hmem_leP_set.mp hle).2.2,
        fun k a0 a1 ha => ⟨a0, a1, (ZFSet.mem_sep.mp ha).1, leE_refl _, leE_refl _⟩⟩)
    exact ZFSet.mem_sep.mpr ⟨hq, sm, hm, hrmU⟩
  · intro p hp q hq
    obtain ⟨_, sp, hp', hUp⟩ := ZFSet.mem_sep.mp hp
    obtain ⟨_, sq, hq', hUq⟩ := ZFSet.mem_sep.mp hq
    obtain ⟨r, hrU, hr1, hr2⟩ := hU.filter.compat _ hUp _ hUq
    obtain ⟨n, sr, pr, hr, _, hpr, _, rfl⟩ := hmem_R_poset.mp (hU.filter.sub hrU)
    exact ⟨pr, ZFSet.mem_sep.mpr ⟨ZFSet.mem_iUnion.mpr ⟨n, hpr⟩, sr, hr, hrU⟩,
      hmem_leP_set.mpr ⟨ZFSet.mem_iUnion.mpr ⟨n, hpr⟩, (ZFSet.mem_sep.mp hp).1, (hmem_leR_set.mp hr1).2.2.2.1⟩,
      hmem_leP_set.mpr ⟨ZFSet.mem_iUnion.mpr ⟨n, hpr⟩, (ZFSet.mem_sep.mp hq).1, (hmem_leR_set.mp hr2).2.2.2.1⟩⟩
  · intro D hDM hDsub hDdense
    let fmD1 : Fm := FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex
      (.and (FmOps.inst3 0 2 1 FmOps.fmIsOPair) (.and (FmOps.inst3 4 3 0 FmOps.fmIsOPair) (.mem 2 5))))))
    obtain ⟨DR, hDRM, hDR_spec⟩ := emW.zfc.separation fmD1 (fun _ => D) (fun _ => hDM) R_poset hRW
    have hDR_dense : ∀ r ∈ R_poset, ∃ r' ∈ DR, ZFSet.pair r' r ∈ leR_set := by
      intro r hr
      obtain ⟨n, s, p, h, hs, hp, hh, rfl⟩ := hmem_R_poset.mp hr
      obtain ⟨p', hp'D, hle⟩ := hDdense p (ZFSet.mem_iUnion.mpr ⟨n, hp⟩)
      obtain ⟨n', hp'n'⟩ := ZFSet.mem_iUnion.mp (hDsub hp'D)
      have hnn' : n ≤ n' := hP_at_len_le hp'n' hp (hmem_leP_set.mp hle).2.2
      obtain ⟨hs', hss', _⟩ := hpadC hnn' hs (mem_twoZF.mpr (Or.inl rfl))
      have hh' := (hpadP hnn' hh).1
      have hhh' := (hpadP hnn' hh).2
      let r' := ZFSet.pair (padC s n n' ∅) (ZFSet.pair p' (padP h n n'))
      have hr'R : r' ∈ R_poset := hmem_R_poset.mpr ⟨n', _, _, _, hs', hp'n', hh', rfl⟩
      refine ⟨r', (hDR_spec r').mpr ⟨hr'R, ?_⟩, hmem_leR_set.mpr ⟨hr'R, hr, hss', (hmem_leP_set.mp hle).2.2, hhh'⟩⟩
      have hs'M := hM0_sub_W (hC_at_sub_em0 n' _ hs')
      have hp'M := hM0_sub_W (hP_at_sub_em0 n' _ hp'n')
      have hh'M := hM0_sub_W (hP_at_sub_em0 n' _ hh')
      have hphM := emW.pair_mem hp'M hh'M
      have hr'M := emW.pair_mem hs'M hphM
      dsimp only [fmD1]; simp only [FmOps.sat_ex]
      exact ⟨_, hs'M, p', hp'M, _, hh'M, ZFSet.pair p' (padP h n n'), hphM,
        by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hphM)]; rfl,
        by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hr'M)]; rfl, hp'D⟩
    obtain ⟨r, hrU, hrDR⟩ := hU.meets DR hDRM (fun z hz => (hDR_spec z).mp hz |>.1) hDR_dense
    obtain ⟨hrR, hsat⟩ := (hDR_spec r).mp hrDR
    have hrM := hM0_sub_W (hR_sub_em0 r hrR)
    dsimp only [fmD1] at hsat; simp only [FmOps.sat_ex] at hsat
    rcases hsat with ⟨s, _, p, _, h, _, ph, hphM, hph, hr_eq, hpD⟩
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hphM])] at hph
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hrM])] at hr_eq
    simp only [Function.comp, cons] at hph hr_eq
    subst hph; subst hr_eq
    exact ⟨p, ZFSet.mem_sep.mpr ⟨hDsub hpD, s, h, hrU⟩, hpD⟩
-- Step 8: Prove `IsSetGeneric emW.M P_poset leP_set ∅ G2` → `N2 := extModel emW.M G2` is ZFC!
theorem hG2_gen : IsSetGeneric emW.{u}.M P_poset leP_set ∅ G2 := by
  refine ⟨⟨fun q hq => (ZFSet.mem_sep.mp hq).1,
    ZFSet.mem_sep.mpr ⟨hPreP.one_mem, ∅, ∅, ∅, hU.filter.one_mem, fun _ _ _ h => (ZFSet.notMem_empty _ h).elim⟩,
    ?_, ?_⟩, ?_⟩
  · intro q1 hq1 q2 hq2 hle
    obtain ⟨_, s, p, h, hrU, hsw1⟩ := ZFSet.mem_sep.mp hq1
    exact ZFSet.mem_sep.mpr ⟨hq2, s, p, h, hrU,
      fun k a0 a1 ha => let ⟨b0, b1, hb, h1, h2⟩ := (hmem_leP_set.mp hle).2.2 k a0 a1 ha
        let ⟨c0, c1, hc, h3, h4⟩ := hsw1 k b0 b1 hb
        ⟨c0, c1, hc, leE_trans h3 h1, leE_trans h4 h2⟩⟩
  · intro q1 hq1 q2 hq2
    obtain ⟨_, s1, p1, h1, hU1, hsw1⟩ := ZFSet.mem_sep.mp hq1
    obtain ⟨_, s2, p2, h2, hU2, hsw2⟩ := ZFSet.mem_sep.mp hq2
    obtain ⟨r, hrU, hr1, hr2⟩ := hU.filter.compat _ hU1 _ hU2
    obtain ⟨nr, sr, pr, hr, hsr, hpr, hhr, rfl⟩ := hmem_R_poset.mp (hU.filter.sub hrU)
    obtain ⟨n1, s1', p1', h1', hs1', hp1', hh1', heq1⟩ := hmem_R_poset.mp (hU.filter.sub hU1)
    obtain ⟨rfl, e1⟩ := ZFSet.pair_inj.mp heq1; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e1
    obtain ⟨n2, s2', p2', h2', hs2', hp2', hh2', heq2⟩ := hmem_R_poset.mp (hU.filter.sub hU2)
    obtain ⟨rfl, e2⟩ := ZFSet.pair_inj.mp heq2; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2
    have hswr_P : swapP sr pr hr ∈ P_poset := ZFSet.mem_iUnion.mpr ⟨nr, (hswapP_props hsr hpr hhr).1⟩
    have hle1 := hswapP_mono hs1' hp1' hh1' hsr hpr hhr (hmem_leR_set.mp hr1).2.2.1 (hmem_leR_set.mp hr1).2.2.2.1 (hmem_leR_set.mp hr1).2.2.2.2
    have hle2 := hswapP_mono hs2' hp2' hh2' hsr hpr hhr (hmem_leR_set.mp hr2).2.2.1 (hmem_leR_set.mp hr2).2.2.2.1 (hmem_leR_set.mp hr2).2.2.2.2
    refine ⟨swapP sr pr hr, ZFSet.mem_sep.mpr ⟨hswr_P, sr, pr, hr, hrU, fun _ a0 a1 ha => ⟨a0, a1, ha, leE_refl _, leE_refl _⟩⟩,
      hmem_leP_set.mpr ⟨hswr_P, (ZFSet.mem_sep.mp hq1).1, fun k a0 a1 ha =>
        let ⟨b0, b1, hb, h1', h2'⟩ := hsw1 k a0 a1 ha; let ⟨c0, c1, hc, h3', h4'⟩ := hle1 k b0 b1 hb
        ⟨c0, c1, hc, leE_trans h3' h1', leE_trans h4' h2'⟩⟩,
      hmem_leP_set.mpr ⟨hswr_P, (ZFSet.mem_sep.mp hq2).1, fun k a0 a1 ha =>
        let ⟨b0, b1, hb, h1', h2'⟩ := hsw2 k a0 a1 ha; let ⟨c0, c1, hc, h3', h4'⟩ := hle2 k b0 b1 hb
        ⟨c0, c1, hc, leE_trans h3' h1', leE_trans h4' h2'⟩⟩⟩
  · intro D hDM hDsub hDdense
    let fmD2 : Fm := FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex
      (.and (FmOps.inst3 1 3 2 FmOps.fmIsOPair)
        (.and (FmOps.inst3 5 4 1 FmOps.fmIsOPair)
          (.and (.mem 0 6)
            (FmOps.rename (fun k => match k with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 7 | _ => 8) fmIsSwap))))))))
    let wD2 : ℕ → ZFSet.{u} := fun k => match k with | 0 => D | 1 => ∅ | _ => oneZF
    obtain ⟨DR, hDRM, hDR_spec⟩ := emW.zfc.separation fmD2 wD2
      (fun k => by cases k with | zero => exact hDM | succ k => cases k with | zero => exact emW.empty_mem | succ _ => exact oneZF_mem_em emW)
      R_poset hRW
    have hDR_dense : ∀ r ∈ R_poset, ∃ r' ∈ DR, ZFSet.pair r' r ∈ leR_set := by
      intro r hr
      obtain ⟨n, s, p, h, hs, hp, hh, rfl⟩ := hmem_R_poset.mp hr
      have hsw_n := (hswapP_props hs hp hh).1
      obtain ⟨q', hq'D, hle⟩ := hDdense (swapP s p h) (ZFSet.mem_iUnion.mpr ⟨n, hsw_n⟩)
      obtain ⟨n', hq'n'⟩ := ZFSet.mem_iUnion.mp (hDsub hq'D)
      have hnn' : n ≤ n' := hP_at_len_le hq'n' hsw_n (hmem_leP_set.mp hle).2.2
      obtain ⟨hs', hss', _⟩ := hpadC hnn' hs (mem_twoZF.mpr (Or.inl rfl))
      -- Default `u_ov`: keep `p`'s unselected coordinate for `k < n`, `oneQ k` for `k ≥ n`!
      let u_def (k : ℕ) : ZFSet.{u} :=
        open Classical in
        if hk : k < n then
          let za := Classical.choose (((hmem_P_at n p).mp hp).1.2 (natZF k) (natZF_mem_natZF.mpr hk))
          have hza := (Classical.choose_spec (((hmem_P_at n p).mp hp).1.2 (natZF k) (natZF_mem_natZF.mpr hk))).1
          have hpr := ZFSet.mem_prod.mp (((hmem_P_at n p).mp hp).2 ⟨k, hk⟩ za hza)
          if ZFSet.pair (natZF k) oneZF ∈ s then Classical.choose hpr else Classical.choose (Classical.choose_spec hpr).2
        else oneQ k
      have hu_def_Q : ∀ k : Fin n', u_def k.1 ∈ Q k.1 := fun k => by
        dsimp only [u_def]; split_ifs with hk h1
        · exact (Classical.choose_spec (ZFSet.mem_prod.mp (((hmem_P_at n p).mp hp).2 ⟨k.1, hk⟩ _ (Classical.choose_spec (((hmem_P_at n p).mp hp).1.2 (natZF k.1) (natZF_mem_natZF.mpr hk))).1))).1
        · exact (Classical.choose_spec (Classical.choose_spec (ZFSet.mem_prod.mp (((hmem_P_at n p).mp hp).2 ⟨k.1, hk⟩ _ (Classical.choose_spec (((hmem_P_at n p).mp hp).1.2 (natZF k.1) (natZF_mem_natZF.mpr hk))).1))).2).1
        · exact honeQ_mem k.1
      have hu_def_le : ∀ k : Fin n, ∀ a0 a1, ZFSet.pair (natZF k.1) (ZFSet.pair a0 a1) ∈ p →
          (ZFSet.pair (natZF k.1) ∅ ∈ s → leE (u_def k.1) a1) ∧
          (ZFSet.pair (natZF k.1) oneZF ∈ s → leE (u_def k.1) a0) := by
        intro k a0 a1 hpa
        have hza := Classical.choose_spec (((hmem_P_at n p).mp hp).1.2 (natZF k.1) (natZF_mem_natZF.mpr k.2))
        have hpr := ZFSet.mem_prod.mp (((hmem_P_at n p).mp hp).2 k _ hza.1)
        have hsp1 := Classical.choose_spec hpr
        have hsp2 := Classical.choose_spec hsp1.2
        obtain ⟨e0, e1⟩ := ZFSet.pair_inj.mp (hsp2.2.symm.trans (hza.2 _ hpa).symm)
        refine ⟨fun hs0 => ?_, fun hs1 => ?_⟩
        · have hnot1 : ZFSet.pair (natZF k.1) oneZF ∉ s := fun hs1 => by
            obtain ⟨b, _, hbu⟩ := ((hmem_C_at n s).mp hs).2 (natZF k.1) (natZF_mem_natZF.mpr k.2)
            exact zero_ne_oneZF ((hbu ∅ hs0).trans (hbu oneZF hs1).symm)
          dsimp only [u_def]; rw [dif_pos k.2, if_neg hnot1, e1]; exact leE_refl a1
        · dsimp only [u_def]; rw [dif_pos k.2, if_pos hs1, e0]; exact leE_refl a0
      obtain ⟨p', h', hp'n', hh'n', hlp', hlh', hsw_eq, _⟩ :=
        hlift_swap hs hp hh hq'n' (hmem_leP_set.mp hle).2.2 (padC s n n' ∅) hs' hss' u_def hu_def_Q hu_def_le
      let r' := ZFSet.pair (padC s n n' ∅) (ZFSet.pair p' h')
      have hr'R : r' ∈ R_poset := hmem_R_poset.mpr ⟨n', _, _, _, hs', hp'n', hh'n', rfl⟩
      refine ⟨r', (hDR_spec r').mpr ⟨hr'R, ?_⟩, hmem_leR_set.mpr ⟨hr'R, hr, hss', hlp', hlh'⟩⟩
      have hs'M := hM0_sub_W (hC_at_sub_em0 n' _ hs')
      have hp'M := hM0_sub_W (hP_at_sub_em0 n' _ hp'n')
      have hh'M := hM0_sub_W (hP_at_sub_em0 n' _ hh'n')
      have hq'M := hM0_sub_W (hP_at_sub_em0 n' _ hq'n')
      have hphM := emW.pair_mem hp'M hh'M
      have hr'M := emW.pair_mem hs'M hphM
      have hp'ω : ∀ x v, ZFSet.pair x v ∈ p' → x ∈ omegaZF := fun x v hxv => by
        obtain ⟨x0, hx0, _, h1⟩ := ((hmem_P_at n' p').mp hp'n').1.1 _ hxv; obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h1
        obtain ⟨j, _, rfl⟩ := mem_natZF_iff.mp hx0; exact natZF_mem_omega j
      dsimp only [fmD2]; simp only [FmOps.sat_ex]
      refine ⟨_, hs'M, p', hp'M, h', hh'M, ZFSet.pair p' h', hphM, q', hq'M,
        by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hphM)]; rfl,
        by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hr'M)]; rfl,
        hq'D, ?_⟩
      rw [FmOps.sat_rename]
      have hc : (cons q' (cons (ZFSet.pair p' h') (cons h' (cons p' (cons (padC s n n' ∅) (cons r' wD2))))) ∘
          fun k => match k with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 7 | _ => 8) =
          (fun k => match k with | 0 => q' | 1 => padC s n n' ∅ | 2 => p' | 3 => h' | 4 => ∅ | _ => oneZF) := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
      rw [hc, sat_fmIsSwap emW hq'M hs'M hp'M hh'M hp'ω]; exact hsw_eq.symm
    obtain ⟨r, hrU, hrDR⟩ := hU.meets DR hDRM (fun z hz => (hDR_spec z).mp hz |>.1) hDR_dense
    obtain ⟨hrR, hsat⟩ := (hDR_spec r).mp hrDR
    obtain ⟨n, s, p, h, hs0, hp0, hh0, rfl⟩ := hmem_R_poset.mp hrR
    have hrM := hM0_sub_W (hR_sub_em0 _ hrR)
    dsimp only [fmD2] at hsat; simp only [FmOps.sat_ex] at hsat
    rcases hsat with ⟨s1, hsM, p1, hpM, h1, hhM, ph, hphM, q, hqM, hph, hr_eq, hqD, hsw⟩
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hphM])] at hph
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hrM])] at hr_eq
    simp only [Function.comp, cons] at hph hr_eq
    subst hph; obtain ⟨rfl, e2⟩ := ZFSet.pair_inj.mp hr_eq; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2
    have hpω : ∀ x v, ZFSet.pair x v ∈ p → x ∈ omegaZF := fun x v hxv => by
      obtain ⟨x0, hx0, _, h1⟩ := ((hmem_P_at n p).mp hp0).1.1 _ hxv; obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h1
      obtain ⟨j, _, rfl⟩ := mem_natZF_iff.mp hx0; exact natZF_mem_omega j
    rw [FmOps.sat_rename] at hsw
    have hc : (cons q (cons (ZFSet.pair p h) (cons h (cons p (cons s (cons (ZFSet.pair s (ZFSet.pair p h)) wD2))))) ∘
        fun k => match k with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 7 | _ => 8) =
        (fun k => match k with | 0 => q | 1 => s | 2 => p | 3 => h | 4 => ∅ | _ => oneZF) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc, sat_fmIsSwap emW hqM hsM hpM hhM hpω] at hsw
    exact ⟨q, ZFSet.mem_sep.mpr ⟨hDsub hqD, s, p, h, hrU, hsw ▸ fun _ a0 a1 ha => ⟨a0, a1, ha, leE_refl _, leE_refl _⟩⟩, hqD⟩
-- Step 9: Prove `IsClassGeneric em0 G` → `M := extModel em0.M G` is ZFC!
theorem hG_gen : IsClassGeneric em0.{u} G := by
  refine ⟨fun q hq => (ZFSet.mem_sep.mp (ZFSet.mem_sep.mp hq).1).2,
    ZFSet.mem_sep.mpr ⟨ZFSet.mem_sep.mpr ⟨(hmem_M0_set ∅).mpr em0.empty_mem,
      ⟨∅, em0.empty_mem, ZFSet.isOrdinal_empty, empty_mem_stageE em0 em0.empty_mem ZFSet.isOrdinal_empty⟩⟩,
      0, ∅, ∅, ∅, h0_C_at, h0_P_at, hU.filter.one_mem, leE_empty _⟩, ?_, ?_, ?_⟩
  · intro q1 hq1 q2 hq2 hle
    obtain ⟨_, n, s, p, h, hs, hp, hrU, hpr1⟩ := ZFSet.mem_sep.mp hq1
    obtain ⟨o, hoM, ho, hq2E⟩ := hq2
    exact ZFSet.mem_sep.mpr ⟨ZFSet.mem_sep.mpr ⟨(hmem_M0_set q2).mpr (em0.zfc.trans _ (stage_mem em0 hoM ho).2.1 q2 hq2E),
      ⟨o, hoM, ho, hq2E⟩⟩, n, s, p, h, hs, hp, hrU, leE_trans hpr1 hle⟩
  · intro q1 hq1 q2 hq2
    obtain ⟨_, n1, s1, p1, h1, hs1, hp1, hU1, hle1⟩ := ZFSet.mem_sep.mp hq1
    obtain ⟨_, n2, s2, p2, h2, hs2, hp2, hU2, hle2⟩ := ZFSet.mem_sep.mp hq2
    obtain ⟨r, hrU, hr1, hr2⟩ := hU.filter.compat _ hU1 _ hU2
    obtain ⟨nr, sr, pr, hr, hsr, hpr, _, rfl⟩ := hmem_R_poset.mp (hU.filter.sub hrU)
    have hprE : projE sr pr nr ∈ stageE em0 (δ nr) := (hprojE_props hsr hpr nr le_rfl).1
    have hprM : projE sr pr nr ∈ em0.M := em0.zfc.trans _ (stage_mem em0 (hδ_props nr).1 (hδ_props nr).2).2.1 _ hprE
    have hmono_proj : ∀ {n s p}, s ∈ C_at n → p ∈ P_at n → s ⊆ sr → leP pr p → leE (projE sr pr nr) (projE s p n) := by
      intro n s p hs hp hss hpp
      have hnnr : n ≤ nr := hC_at_len_le hsr hs hss
      refine (hleE_projE_iff hsr hpr ⟨δ n, (hδ_props n).1, (hδ_props n).2, (hprojE_props hs hp n le_rfl).1⟩).mpr ?_
      intro ξ a hξa ha
      obtain ⟨k, hk1, hk0, b, hbk, hab⟩ := (hleE_projE_iff hs hp ⟨δ n, (hδ_props n).1, (hδ_props n).2, (hprojE_props hs hp n le_rfl).1⟩).mp (leE_refl _) ξ a hξa ha
      obtain ⟨za, hza, _⟩ := ((hmem_P_at n p).mp hp).1.2 (natZF k.1) (natZF_mem_natZF.mpr k.2)
      obtain ⟨a0, _, a1, _, rfl⟩ := ZFSet.mem_prod.mp (((hmem_P_at n p).mp hp).2 k za hza)
      obtain ⟨b0, b1, hzb, hb0, hb1⟩ := hpp k.1 a0 a1 hza
      obtain ⟨bit, hbit, _⟩ := ((hmem_C_at n s).mp hs).2 (natZF k.1) (natZF_mem_natZF.mpr k.2)
      have hne_b : b ≠ ∅ := fun h0 => ha (by ext w; exact ⟨fun hw => (ZFSet.notMem_empty w (h0 ▸ hab hw)).elim, fun hw => (ZFSet.notMem_empty w hw).elim⟩)
      rcases mem_twoZF.mp (ZFSet.pair_mem_prod.mp (((hmem_C_at n s).mp hs).1 hbit)).2 with rfl | rfl
      · rw [(hpickCoord_spec k hs hp a0 a1 hza).1 hbit] at hbk
        obtain ⟨c, hcb0, hbc⟩ := hb0 ξ b hbk hne_b
        refine ⟨⟨k.1, lt_of_lt_of_le k.2 hnnr⟩, hk1, hk0, c, ?_, hab.trans hbc⟩
        rwa [(hpickCoord_spec ⟨k.1, lt_of_lt_of_le k.2 hnnr⟩ hsr hpr b0 b1 hzb).1 (hss hbit)]
      · rw [(hpickCoord_spec k hs hp a0 a1 hza).2.1 hbit] at hbk
        obtain ⟨c, hcb1, hbc⟩ := hb1 ξ b hbk hne_b
        refine ⟨⟨k.1, lt_of_lt_of_le k.2 hnnr⟩, hk1, hk0, c, ?_, hab.trans hbc⟩
        rwa [(hpickCoord_spec ⟨k.1, lt_of_lt_of_le k.2 hnnr⟩ hsr hpr b0 b1 hzb).2.1 (hss hbit)]
    have h1 := hmono_proj hs1 hp1 (hmem_leR_set.mp hr1).2.2.1 (hmem_leR_set.mp hr1).2.2.2.1
    have h2 := hmono_proj hs2 hp2 (hmem_leR_set.mp hr2).2.2.1 (hmem_leR_set.mp hr2).2.2.2.1
    exact ⟨projE sr pr nr, ZFSet.mem_sep.mpr ⟨ZFSet.mem_sep.mpr ⟨(hmem_M0_set _).mpr hprM, ⟨δ nr, (hδ_props nr).1, (hδ_props nr).2, hprE⟩⟩,
      nr, sr, pr, hr, hsr, hpr, hrU, leE_refl _⟩, leE_trans h1 hle1, leE_trans h2 hle2⟩
  · intro d v hvM hddense
    -- `DR := { r ∈ R_poset | ∃ s p h ph q, ph = pair p h ∧ r = pair s ph ∧ q ∈ E_set ∧ fmLeProj(s,p,q,δ_fn,∅,oneZF) ∧ Sat em0.M d (cons q v) }`
    -- Params `wG := cons M0_set (cons E_set (cons δ_fn (cons ∅ (cons oneZF v))))`:
    -- Under `cons q (cons ph (cons h (cons p (cons s (cons r wG)))))`:
    --   0=q, 1=ph, 2=h, 3=p, 4=s, 5=r, 6=M0_set, 7=E_set, 8=δ_fn, 9=∅, 10=oneZF, n+11=v n
    let dRel : Fm := FmOps.rename (fun k => match k with | 0 => 0 | 1 => 6 | n + 2 => n + 11)
      (relativize 1 (FmOps.rename (fun k => match k with | 0 => 0 | n + 1 => n + 2) d))
    let fmDG : Fm := FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex
      (.and (FmOps.inst3 1 3 2 FmOps.fmIsOPair)
        (.and (FmOps.inst3 5 4 1 FmOps.fmIsOPair)
          (.and (.mem 0 7)
            (.and (FmOps.rename (fun k => match k with | 0 => 4 | 1 => 3 | 2 => 0 | 3 => 8 | 4 => 9 | _ => 10) fmLeProj)
              dRel))))))))
    let wG : ℕ → ZFSet.{u} := cons M0_set (cons E_set (cons δ_fn (cons ∅ (cons oneZF v))))
    have hwGM : ∀ k, wG k ∈ emW.M := fun k => by
      cases k with | zero => exact hM0W | succ k => cases k with | zero => exact hEW | succ k => cases k with | zero => exact hδW | succ k => cases k with | zero => exact emW.empty_mem | succ k => cases k with | zero => exact oneZF_mem_em emW | succ m => exact hM0_sub_W (hvM m)
    obtain ⟨DR, hDRM, hDR_spec⟩ := emW.zfc.separation fmDG wG hwGM R_poset hRW
    have hDR_dense : ∀ r ∈ R_poset, ∃ r' ∈ DR, ZFSet.pair r' r ∈ leR_set := by
      intro r hr
      obtain ⟨n, s, p, h, hs, hp, hh, rfl⟩ := hmem_R_poset.mp hr
      have hpnE : projE s p n ∈ classE em0 := ⟨δ n, (hδ_props n).1, (hδ_props n).2, (hprojE_props hs hp n le_rfl).1⟩
      obtain ⟨q, hqE, hqle, hqd⟩ := hddense (projE s p n) hpnE
      obtain ⟨oq, hoqM, hoq, hqoq⟩ := hqE
      obtain ⟨N0, hoqN0⟩ := hδ_cofinal oq hoqM hoq
      let N := max n N0
      have hqN : q ∈ stageE em0 (δ N) := stageE_mono em0 hoqM hoq (hδ_props N).1 (hδ_props N).2
        (((hδ_props N0).2.subset_of_mem hoqN0).trans (hδ_mono (le_max_right n N0))) hqoq
      obtain ⟨hs', hss', hs'_pad⟩ := hpadC (le_max_left n N0) hs (mem_twoZF.mpr (Or.inl rfl))
      have hh' := (hpadP (le_max_left n N0) hh).1
      have hhh' := (hpadP (le_max_left n N0) hh).2
      let p' : ZFSet.{u} := ZFSet.range fun k : Fin N =>
        open Classical in
        ZFSet.pair (natZF k.1)
          (if hk : k.1 < n then
            let za := Classical.choose (((hmem_P_at n p).mp hp).1.2 (natZF k.1) (natZF_mem_natZF.mpr hk))
            have hza := (Classical.choose_spec (((hmem_P_at n p).mp hp).1.2 (natZF k.1) (natZF_mem_natZF.mpr hk))).1
            have hpr := ZFSet.mem_prod.mp (((hmem_P_at n p).mp hp).2 ⟨k.1, hk⟩ za hza)
            if ZFSet.pair (natZF k.1) oneZF ∈ s then ZFSet.pair (Classical.choose hpr) (blk q k.1)
            else ZFSet.pair (blk q k.1) (Classical.choose (Classical.choose_spec hpr).2)
          else ZFSet.pair (blk q k.1) (oneQ k.1))
      have hp'N : p' ∈ P_at N := (hmem_P_at N p').mpr ⟨⟨fun z hz => by
        obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hz; exact ⟨natZF k.1, natZF_mem_natZF.mpr k.2, _, rfl⟩,
        fun y hy => by
          obtain ⟨k, hkN, rfl⟩ := mem_natZF_iff.mp hy
          refine ⟨_, ZFSet.mem_range.mpr ⟨⟨k, hkN⟩, rfl⟩, fun w hw => ?_⟩
          obtain ⟨k', he⟩ := ZFSet.mem_range.mp hw; obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
          have hk' : k' = ⟨k, hkN⟩ := Fin.ext (natZF_inj.mp e1); subst hk'; exact e2.symm⟩,
        fun k z hz => by
          obtain ⟨k', he⟩ := ZFSet.mem_range.mp hz; obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
          have hk' : k' = k := Fin.ext (natZF_inj.mp e1); subst hk'; subst e2
          by_cases hk : k'.1 < n
          · rw [dif_pos hk]
            by_cases h1 : ZFSet.pair (natZF k'.1) oneZF ∈ s
            · rw [if_pos h1]
              exact ZFSet.pair_mem_prod.mpr ⟨(Classical.choose_spec (ZFSet.mem_prod.mp (((hmem_P_at n p).mp hp).2 ⟨k'.1, hk⟩ _ (Classical.choose_spec (((hmem_P_at n p).mp hp).1.2 (natZF k'.1) (natZF_mem_natZF.mpr hk))).1))).1, (hblk_props hqN).1⟩
            · rw [if_neg h1]
              exact ZFSet.pair_mem_prod.mpr ⟨(hblk_props hqN).1, (Classical.choose_spec (Classical.choose_spec (ZFSet.mem_prod.mp (((hmem_P_at n p).mp hp).2 ⟨k'.1, hk⟩ _ (Classical.choose_spec (((hmem_P_at n p).mp hp).1.2 (natZF k'.1) (natZF_mem_natZF.mpr hk))).1))).2).1⟩
          · rw [dif_neg hk]
            exact ZFSet.pair_mem_prod.mpr ⟨(hblk_props hqN).1, honeQ_mem k'.1⟩⟩
      have hblk_le_pick : ∀ k : Fin n, leE (blk q k.1) (pickCoord s p k.1) := by
        intro k ξ a hξa ha
        obtain ⟨za, hza, _⟩ := ((hmem_P_at n p).mp hp).1.2 (natZF k.1) (natZF_mem_natZF.mpr k.2)
        obtain ⟨a0, _, a1, _, rfl⟩ := ZFSet.mem_prod.mp (((hmem_P_at n p).mp hp).2 k za hza)
        have hpcQ := (hpickCoord_spec k hs hp a0 a1 hza).2.2
        have hξ1 : ξ ∈ δ (k.1 + 1) := stageE_dom_subset em0 (hδ_props (k.1 + 1)).1 (hδ_props (k.1 + 1)).2 (ZFSet.mem_sep.mp hpcQ).1 ξ a hξa
        have hξ0 : ξ ∉ δ k.1 := fun h => ha ((ZFSet.mem_sep.mp hpcQ).2.2 ξ h a hξa)
        have hξp : ZFSet.pair ξ a ∈ projE s p n := ((hprojE_props hs hp n le_rfl).2 k.1 k.2 ξ hξ1 hξ0 a).mpr hξa
        obtain ⟨b, hbq, hab⟩ := hqle ξ a hξp ha
        exact ⟨b, ((hblk_props hqN).2 ξ hξ1 hξ0 b).mpr (Or.inl hbq), hab⟩
      have hlp' : leP p' p := by
        intro k a0 a1 hpa
        obtain ⟨x0, hx0, _, h1⟩ := ((hmem_P_at n p).mp hp).1.1 _ hpa
        have hkn : k < n := natZF_mem_natZF.mp ((ZFSet.pair_inj.mp h1).1 ▸ hx0)
        have hkN : k < N := lt_of_lt_of_le hkn (le_max_left n N0)
        have hza := Classical.choose_spec (((hmem_P_at n p).mp hp).1.2 (natZF k) (natZF_mem_natZF.mpr hkn))
        have hpr := ZFSet.mem_prod.mp (((hmem_P_at n p).mp hp).2 ⟨k, hkn⟩ _ hza.1)
        have hsp1 := Classical.choose_spec hpr
        have hsp2 := Classical.choose_spec hsp1.2
        obtain ⟨e0, e1⟩ := ZFSet.pair_inj.mp (hsp2.2.symm.trans (hza.2 _ hpa).symm)
        obtain ⟨bit, hbit, _⟩ := ((hmem_C_at n s).mp hs).2 (natZF k) (natZF_mem_natZF.mpr hkn)
        rcases mem_twoZF.mp (ZFSet.pair_mem_prod.mp (((hmem_C_at n s).mp hs).1 hbit)).2 with rfl | rfl
        · have hnot1 : ZFSet.pair (natZF k) oneZF ∉ s := fun hs1 => by
            obtain ⟨b, _, hbu⟩ := ((hmem_C_at n s).mp hs).2 (natZF k) (natZF_mem_natZF.mpr hkn)
            exact zero_ne_oneZF ((hbu ∅ hbit).trans (hbu oneZF hs1).symm)
          refine ⟨blk q k, a1, ZFSet.mem_range.mpr ⟨⟨k, hkN⟩, by dsimp only; rw [dif_pos hkn, if_neg hnot1, e1]⟩, ?_, leE_refl a1⟩
          rw [← (hpickCoord_spec ⟨k, hkn⟩ hs hp a0 a1 hpa).1 hbit]; exact hblk_le_pick ⟨k, hkn⟩
        · have hbit1 : ZFSet.pair (natZF k) oneZF ∈ s := hbit
          refine ⟨a0, blk q k, ZFSet.mem_range.mpr ⟨⟨k, hkN⟩, by dsimp only; rw [dif_pos hkn, if_pos hbit1, e0]⟩, leE_refl a0, ?_⟩
          rw [← (hpickCoord_spec ⟨k, hkn⟩ hs hp a0 a1 hpa).2.1 hbit1]; exact hblk_le_pick ⟨k, hkn⟩
      let r' := ZFSet.pair (padC s n N ∅) (ZFSet.pair p' (padP h n N))
      have hr'R : r' ∈ R_poset := hmem_R_poset.mpr ⟨N, _, _, _, hs', hp'N, hh', rfl⟩
      refine ⟨r', (hDR_spec r').mpr ⟨hr'R, ?_⟩, hmem_leR_set.mpr ⟨hr'R, hr, hss', hlp', hhh'⟩⟩
      have hs'M := hM0_sub_W (hC_at_sub_em0 N _ hs')
      have hp'M := hM0_sub_W (hP_at_sub_em0 N _ hp'N)
      have hh'M := hM0_sub_W (hP_at_sub_em0 N _ hh')
      have hphM := emW.pair_mem hp'M hh'M
      have hr'M := emW.pair_mem hs'M hphM
      have hqM0 : q ∈ em0.M := em0.zfc.trans _ (stage_mem em0 (hδ_props N).1 (hδ_props N).2).2.1 q hqN
      have hqM := hM0_sub_W hqM0
      dsimp only [fmDG]; simp only [FmOps.sat_ex]
      refine ⟨_, hs'M, p', hp'M, _, hh'M, ZFSet.pair p' (padP h n N), hphM, q, hqM,
        by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hphM)]; rfl,
        by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hr'M)]; rfl,
        (hmem_E_set q).mpr ⟨hqM0, oq, hoqM, hoq, hqoq⟩, ?_, ?_⟩
      · rw [FmOps.sat_rename]
        have hc : (cons q (cons (ZFSet.pair p' (padP h n N)) (cons (padP h n N) (cons p' (cons (padC s n N ∅) (cons r' wG))))) ∘
            fun k => match k with | 0 => 4 | 1 => 3 | 2 => 0 | 3 => 8 | 4 => 9 | _ => 10) =
            (fun k => match k with | 0 => padC s n N ∅ | 1 => p' | 2 => q | 3 => δ_fn | 4 => ∅ | _ => oneZF) := by
          funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
        rw [hc, sat_fmLeProj emW hs'M hp'M hqM hδW]
        intro ξ a hqa ha
        have hξN : ξ ∈ δ N := stageE_dom_subset em0 (hδ_props N).1 (hδ_props N).2 hqN ξ a hqa
        have hex : ∃ m : ℕ, ξ ∈ δ (m + 1) := by
          cases hN : N with | zero => exact (ZFSet.notMem_empty _ (hN ▸ hξN)).elim | succ N' => exact ⟨N', hN ▸ hξN⟩
        classical
        let k := Nat.find hex
        have hk1 : ξ ∈ δ (k + 1) := Nat.find_spec hex
        have hk0 : ξ ∉ δ k := by cases hk_eq : k with | zero => exact ZFSet.notMem_empty ξ | succ k' => exact Nat.find_min hex (by change k' < k; rw [hk_eq]; exact Nat.lt_succ_self k')
        have hkN : k < N := by by_contra hge; push Not at hge; exact hk0 (hδ_mono hge hξN)
        have hba_blk : ZFSet.pair ξ a ∈ blk q k := ((hblk_props hqN).2 ξ hk1 hk0 a).mpr (Or.inl hqa)
        refine ⟨natZF k, δ k, δ (k + 1), ?_⟩
        by_cases hkn : k < n
        · obtain ⟨za, hza, _⟩ := ((hmem_P_at n p).mp hp).1.2 (natZF k) (natZF_mem_natZF.mpr hkn)
          obtain ⟨a0, _, a1, _, rfl⟩ := ZFSet.mem_prod.mp (((hmem_P_at n p).mp hp).2 ⟨k, hkn⟩ za hza)
          have hza' := Classical.choose_spec (((hmem_P_at n p).mp hp).1.2 (natZF k) (natZF_mem_natZF.mpr hkn))
          have hpr := ZFSet.mem_prod.mp (((hmem_P_at n p).mp hp).2 ⟨k, hkn⟩ _ hza'.1)
          have hsp1 := Classical.choose_spec hpr; have hsp2 := Classical.choose_spec hsp1.2
          obtain ⟨e0, e1⟩ := ZFSet.pair_inj.mp (hsp2.2.symm.trans (hza'.2 _ hza).symm)
          obtain ⟨bit, hbit, _⟩ := ((hmem_C_at n s).mp hs).2 (natZF k) (natZF_mem_natZF.mpr hkn)
          rcases mem_twoZF.mp (ZFSet.pair_mem_prod.mp (((hmem_C_at n s).mp hs).1 hbit)).2 with rfl | rfl
          · have hnot1 : ZFSet.pair (natZF k) oneZF ∉ s := fun hs1 => by
              obtain ⟨b, _, hbu⟩ := ((hmem_C_at n s).mp hs).2 (natZF k) (natZF_mem_natZF.mpr hkn)
              exact zero_ne_oneZF ((hbu ∅ hbit).trans (hbu oneZF hs1).symm)
            exact ⟨blk q k, a1, ZFSet.mem_range.mpr ⟨k, rfl⟩,
              natZF_succ k ▸ ZFSet.mem_range.mpr ⟨k + 1, rfl⟩,
              ZFSet.mem_range.mpr ⟨⟨k, hkN⟩, by dsimp only; rw [dif_pos hkn, if_neg hnot1, e1]⟩,
              hk1, hk0, Or.inl ⟨hss' hbit, a, hba_blk, subset_rfl⟩⟩
          · have hbit1 : ZFSet.pair (natZF k) oneZF ∈ s := hbit
            exact ⟨a0, blk q k, ZFSet.mem_range.mpr ⟨k, rfl⟩,
              natZF_succ k ▸ ZFSet.mem_range.mpr ⟨k + 1, rfl⟩,
              ZFSet.mem_range.mpr ⟨⟨k, hkN⟩, by dsimp only; rw [dif_pos hkn, if_pos hbit1, e0]⟩,
              hk1, hk0, Or.inr ⟨hss' hbit1, a, hba_blk, subset_rfl⟩⟩
        · exact ⟨blk q k, oneQ k, ZFSet.mem_range.mpr ⟨k, rfl⟩,
            natZF_succ k ▸ ZFSet.mem_range.mpr ⟨k + 1, rfl⟩,
            ZFSet.mem_range.mpr ⟨⟨k, hkN⟩, by dsimp only; rw [dif_neg hkn]⟩,
            hk1, hk0, Or.inl ⟨hs'_pad k (Nat.le_of_not_lt hkn) hkN, a, hba_blk, subset_rfl⟩⟩
      · dsimp only [dRel]; rw [FmOps.sat_rename]
        have hc : (cons q (cons (ZFSet.pair p' (padP h n N)) (cons (padP h n N) (cons p' (cons (padC s n N ∅) (cons r' wG))))) ∘
            fun k => match k with | 0 => 0 | 1 => 6 | n + 2 => n + 11) = cons q (cons M0_set v) := by
          funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
        rw [hc, sat_relativize emW.zfc.trans hM0W _ 1 _ rfl, FmOps.sat_rename]
        have hc2 : (cons q (cons M0_set v) ∘ fun k => match k with | 0 => 0 | n + 1 => n + 2) = cons q v := by
          funext k; cases k <;> rfl
        rw [hc2]
        have heqM : ({z : ZFSet.{u} | z ∈ M0_set}) = em0.M := by ext z; exact hmem_M0_set z
        rwa [heqM]
    obtain ⟨r, hrU, hrDR⟩ := hU.meets DR hDRM (fun z hz => (hDR_spec z).mp hz |>.1) hDR_dense
    obtain ⟨hrR, hsat⟩ := (hDR_spec r).mp hrDR
    obtain ⟨n, s, p, h, hs0, hp0, hh0, rfl⟩ := hmem_R_poset.mp hrR
    have hrM := hM0_sub_W (hR_sub_em0 _ hrR)
    dsimp only [fmDG] at hsat; simp only [FmOps.sat_ex] at hsat
    rcases hsat with ⟨s1, hsM, p1, hpM, h1, hhM, ph, hphM, q, hqM, hph, hr_eq, hqEset, hleproj, hqd⟩
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hphM])] at hph
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hrM])] at hr_eq
    simp only [Function.comp, cons] at hph hr_eq
    subst hph; obtain ⟨rfl, e2⟩ := ZFSet.pair_inj.mp hr_eq; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2
    rw [FmOps.sat_rename] at hleproj
    have hc : (cons q (cons (ZFSet.pair p h) (cons h (cons p (cons s (cons (ZFSet.pair s (ZFSet.pair p h)) wG))))) ∘
        fun k => match k with | 0 => 4 | 1 => 3 | 2 => 0 | 3 => 8 | 4 => 9 | _ => 10) =
        (fun k => match k with | 0 => s | 1 => p | 2 => q | 3 => δ_fn | 4 => ∅ | _ => oneZF) := by
      funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc, sat_fmLeProj emW hsM hpM hqM hδW] at hleproj
    dsimp only [dRel] at hqd; rw [FmOps.sat_rename] at hqd
    have hc2 : (cons q (cons (ZFSet.pair p h) (cons h (cons p (cons s (cons (ZFSet.pair s (ZFSet.pair p h)) wG))))) ∘
        fun k => match k with | 0 => 0 | 1 => 6 | n + 2 => n + 11) = cons q (cons M0_set v) := by
      funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
    rw [hc2, sat_relativize emW.zfc.trans hM0W _ 1 _ rfl, FmOps.sat_rename] at hqd
    have hc3 : (cons q (cons M0_set v) ∘ fun k => match k with | 0 => 0 | n + 1 => n + 2) = cons q v := by
      funext k; cases k <;> rfl
    rw [hc3] at hqd
    have heqM : ({z : ZFSet.{u} | z ∈ M0_set}) = em0.M := by ext z; exact hmem_M0_set z
    rw [heqM] at hqd
    have hqE : q ∈ classE em0 := ((hmem_E_set q).mp hqEset).2
    have hle_pq : leE (projE s p n) q := by
      refine (hleE_projE_iff hs0 hp0 hqE).mpr fun ξ a hqa ha => ?_
      obtain ⟨k_z, dk, dk1, a0, a1, hdk, hdk1, hpa, hξ1, hξ0, hor⟩ := hleproj ξ a hqa ha
      obtain ⟨k, he1⟩ := ZFSet.mem_range.mp hdk
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he1
      obtain ⟨k1, he2⟩ := ZFSet.mem_range.mp hdk1
      obtain ⟨ek1, rfl⟩ := ZFSet.pair_inj.mp he2
      have hk1_eq : k1 = k + 1 := natZF_inj.mp (ek1.trans (natZF_succ k).symm)
      subst hk1_eq
      obtain ⟨x0, hx0, _, h1⟩ := ((hmem_P_at n p).mp hp0).1.1 _ hpa
      have hkn : k < n := natZF_mem_natZF.mp ((ZFSet.pair_inj.mp h1).1 ▸ hx0)
      refine ⟨⟨k, hkn⟩, hξ1, hξ0, ?_⟩
      rcases hor with ⟨hs_0, b, hba0, hab⟩ | ⟨hs_1, b, hba1, hab⟩
      · exact ⟨b, ((hpickCoord_spec ⟨k, hkn⟩ hs0 hp0 a0 a1 hpa).1 hs_0).symm ▸ hba0, hab⟩
      · exact ⟨b, ((hpickCoord_spec ⟨k, hkn⟩ hs0 hp0 a0 a1 hpa).2.1 hs_1).symm ▸ hba1, hab⟩
    exact ⟨q, ZFSet.mem_sep.mpr ⟨hqEset, n, s, p, h, hs0, hp0, hrU, hle_pq⟩, hqd⟩
-- Step 10: Assemble `M, N1, N2` and prove all endgame properties!
noncomputable def M : Set ZFSet.{u} := extModel em0.M G
noncomputable def N1 : Set ZFSet.{u} := extModel emW.M G1
noncomputable def N2 : Set ZFSet.{u} := extModel emW.M G2
theorem hM : IsTransModelZFC M.{u} := isTransModelZFC_classForcing em0 hG_gen
theorem hN1 : IsTransModelZFC N1.{u} := isTransModelZFC_setForcing emW hPW hlePW hPreP hG1_gen
theorem hN2 : IsTransModelZFC N2.{u} := isTransModelZFC_setForcing emW hPW hlePW hPreP hG2_gen
noncomputable def a : ZFSet.{u} := ZFSet.prod omegaZF omegaZF
theorem haM : a.{u} ∈ M := ⟨check ∅ a, em0.check_mem em0.empty_mem (em0.prod_mem em0.zfc.infinity em0.zfc.infinity),
  val_check hG_gen.one_mem a⟩
theorem hxsub : x.{u} ⊆ a := ZFSet.sep_subset
theorem hxN1 : x.{u} ∈ N1 := ⟨check ∅ x, emW.check_mem emW.empty_mem hxW, val_check hG1_gen.filter.one_mem x⟩
theorem hxN2 : x.{u} ∈ N2 := ⟨check ∅ x, emW.check_mem emW.empty_mem hxW, val_check hG2_gen.filter.one_mem x⟩
-- 10a: `M ⊆ N1` and `M ⊆ N2` via `transName s0 n τ`!
theorem hM_sub_N12 : M.{u} ⊆ N1 ∧ M.{u} ⊆ N2 := by
  have hboth : ∀ z ∈ M, z ∈ N1 ∧ z ∈ N2 := by
    rintro z ⟨τ, hτM, rfl⟩
    obtain ⟨o, hoM, ho, hτV⟩ := em0.exists_ord_bound hτM
    obtain ⟨n, hon⟩ := hδ_cofinal o hoM ho
    have hτr : τ.rank ≤ (δ n).rank := le_of_lt (((mem_stageV_iff em0 hoM ho τ).mp hτV).2.trans
      ((ord_rank_lt_iff_mem ho (hδ_props n).2).mpr hon))
    obtain ⟨n', s', p', h', hnn', hs', _, _, hU'⟩ := hU_long.{u} n
    let s0 : ZFSet.{u} := s'.sep fun w => ∃ k < n, ∃ b, w = ZFSet.pair (natZF k) b
    have hs0 : s0 ∈ C_at n := (hmem_C_at n s0).mpr ⟨fun w hw => by
      obtain ⟨hws', k, hkn, b, rfl⟩ := ZFSet.mem_sep.mp hw
      exact ZFSet.pair_mem_prod.mpr ⟨natZF_mem_natZF.mpr hkn, (ZFSet.pair_mem_prod.mp (((hmem_C_at n' s').mp hs').1 hws')).2⟩,
      fun y hy => by
        obtain ⟨k, hkn, rfl⟩ := mem_natZF_iff.mp hy
        obtain ⟨b, hbs', hbu⟩ := ((hmem_C_at n' s').mp hs').2 (natZF k) (natZF_mem_natZF.mpr (lt_of_lt_of_le hkn hnn'))
        exact ⟨b, ZFSet.mem_sep.mpr ⟨hbs', k, hkn, b, rfl⟩, fun b' hb' => hbu b' (ZFSet.mem_sep.mp hb').1⟩⟩
    have hs0_sub : s0 ⊆ s' := ZFSet.sep_subset
    have hembed_iff : ∀ a ∈ stageE em0 (δ n),
        (a ∈ G ↔ embedP s0 n a ∈ G1) ∧ (a ∈ G ↔ embedP s0 n a ∈ G2) := by
      intro c hcE
      have heP : embedP s0 n c ∈ P_poset := ZFSet.mem_iUnion.mpr ⟨n, hembedP_mem hs0 hcE⟩
      have hdom_c := stageE_dom_subset em0 (hδ_props n).1 (hδ_props n).2 hcE
      have hfwd : c ∈ G → embedP s0 n c ∈ G1 ∧ embedP s0 n c ∈ G2 := by
        intro hcG
        obtain ⟨_, m, sm, pm, hm, hsm, hpm, hUm, hle_m⟩ := ZFSet.mem_sep.mp hcG
        obtain ⟨r, hrU, hr1, hr2⟩ := hU.filter.compat _ hUm _ hU'
        obtain ⟨nr, sr, pr, hr, hsr, hpr, hhr, rfl⟩ := hmem_R_poset.mp (hU.filter.sub hrU)
        have hnnr : n ≤ nr := hC_at_len_le hsr hs0 (hs0_sub.trans (hmem_leR_set.mp hr2).2.2.1)
        have hs0sr : s0 ⊆ sr := hs0_sub.trans (hmem_leR_set.mp hr2).2.2.1
        -- Show `leE (projE sr pr nr) c`!
        have hpr_c : leE (projE sr pr nr) c := by
          have hle_rm : leE (projE sr pr nr) (projE sm pm m) := by
            refine (hleE_projE_iff hsr hpr ⟨δ m, (hδ_props m).1, (hδ_props m).2, (hprojE_props hsm hpm m le_rfl).1⟩).mpr ?_
            intro ξ v hξv hv
            obtain ⟨k, hk1, hk0, b, hbk, hvb⟩ := (hleE_projE_iff hsm hpm ⟨δ m, (hδ_props m).1, (hδ_props m).2, (hprojE_props hsm hpm m le_rfl).1⟩).mp (leE_refl _) ξ v hξv hv
            obtain ⟨za, hza, _⟩ := ((hmem_P_at m pm).mp hpm).1.2 (natZF k.1) (natZF_mem_natZF.mpr k.2)
            obtain ⟨a0, _, a1, _, rfl⟩ := ZFSet.mem_prod.mp (((hmem_P_at m pm).mp hpm).2 k za hza)
            obtain ⟨b0, b1, hzb, hb0, hb1⟩ := (hmem_leR_set.mp hr1).2.2.2.1 k.1 a0 a1 hza
            obtain ⟨bit, hbit, _⟩ := ((hmem_C_at m sm).mp hsm).2 (natZF k.1) (natZF_mem_natZF.mpr k.2)
            have hmnr : m ≤ nr := hC_at_len_le hsr hsm (hmem_leR_set.mp hr1).2.2.1
            have hneb : b ≠ ∅ := fun h0 => hv (by ext w; exact ⟨fun hw => (ZFSet.notMem_empty w (h0 ▸ hvb hw)).elim, fun hw => (ZFSet.notMem_empty w hw).elim⟩)
            rcases mem_twoZF.mp (ZFSet.pair_mem_prod.mp (((hmem_C_at m sm).mp hsm).1 hbit)).2 with rfl | rfl
            · rw [(hpickCoord_spec k hsm hpm a0 a1 hza).1 hbit] at hbk
              obtain ⟨d, hdb, hbd⟩ := hb0 ξ b hbk hneb
              exact ⟨⟨k.1, lt_of_lt_of_le k.2 hmnr⟩, hk1, hk0, d,
                ((hpickCoord_spec ⟨k.1, lt_of_lt_of_le k.2 hmnr⟩ hsr hpr b0 b1 hzb).1 ((hmem_leR_set.mp hr1).2.2.1 hbit)).symm ▸ hdb, hvb.trans hbd⟩
            · rw [(hpickCoord_spec k hsm hpm a0 a1 hza).2.1 hbit] at hbk
              obtain ⟨d, hdb, hbd⟩ := hb1 ξ b hbk hneb
              exact ⟨⟨k.1, lt_of_lt_of_le k.2 hmnr⟩, hk1, hk0, d,
                ((hpickCoord_spec ⟨k.1, lt_of_lt_of_le k.2 hmnr⟩ hsr hpr b0 b1 hzb).2.1 ((hmem_leR_set.mp hr1).2.2.1 hbit)).symm ▸ hdb, hvb.trans hbd⟩
          exact leE_trans hle_rm hle_m
        have hle_blk : ∀ k : Fin n, leE (pickCoord sr pr k.1) (blk c k.1) := by
          intro k ξ v hξv hv
          have hξ1 : ξ ∈ δ (k.1 + 1) := stageE_dom_subset em0 (hδ_props (k.1 + 1)).1 (hδ_props (k.1 + 1)).2 (ZFSet.mem_sep.mp (hblk_props hcE).1).1 ξ v hξv
          have hξ0 : ξ ∉ δ k.1 := fun h => hv ((ZFSet.mem_sep.mp (hblk_props hcE).1).2.2 ξ h v hξv)
          have hvc : ZFSet.pair ξ v ∈ c := by
            rcases ((hblk_props hcE).2 ξ hξ1 hξ0 v).mp hξv with h | ⟨_, rfl⟩
            · exact h
            · exact (hv rfl).elim
          obtain ⟨b, hb, hvb⟩ := hpr_c ξ v hvc hv
          exact ⟨b, ((hprojE_props hsr hpr nr le_rfl).2 k.1 (lt_of_lt_of_le k.2 hnnr) ξ hξ1 hξ0 b).mp hb, hvb⟩
        have hle_pr : leP pr (embedP s0 n c) := by
          intro k c0 c1 hc_mem
          obtain ⟨k', he⟩ := ZFSet.mem_range.mp hc_mem
          obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
          have hkn : k < n := natZF_inj.mp e1 ▸ k'.2
          have hkk : k' = ⟨k, hkn⟩ := Fin.ext (natZF_inj.mp e1)
          have hknr : k < nr := lt_of_lt_of_le hkn hnnr
          obtain ⟨za, hza, _⟩ := ((hmem_P_at nr pr).mp hpr).1.2 (natZF k) (natZF_mem_natZF.mpr hknr)
          obtain ⟨b0, _, b1, _, rfl⟩ := ZFSet.mem_prod.mp (((hmem_P_at nr pr).mp hpr).2 ⟨k, hknr⟩ za hza)
          refine ⟨b0, b1, hza, ?_⟩
          rw [hkk] at e2; dsimp only at e2
          split_ifs at e2 with hs1
          · obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2
            exact ⟨hle_oneQ k b0, (hpickCoord_spec ⟨k, hknr⟩ hsr hpr b0 b1 hza).2.1 (hs0sr hs1) ▸ hle_blk ⟨k, hkn⟩⟩
          · obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2
            obtain ⟨bit, hbit, _⟩ := ((hmem_C_at n s0).mp hs0).2 (natZF k) (natZF_mem_natZF.mpr hkn)
            have hs0_k : ZFSet.pair (natZF k) ∅ ∈ s0 := by
              rcases mem_twoZF.mp (ZFSet.pair_mem_prod.mp (((hmem_C_at n s0).mp hs0).1 hbit)).2 with rfl | rfl
              · exact hbit
              · exact (hs1 hbit).elim
            exact ⟨(hpickCoord_spec ⟨k, hknr⟩ hsr hpr b0 b1 hza).1 (hs0sr hs0_k) ▸ hle_blk ⟨k, hkn⟩, hle_oneQ k b1⟩
        have hle_sw : leP (swapP sr pr hr) (embedP s0 n c) := by
          intro k c0 c1 hc_mem
          obtain ⟨k', he⟩ := ZFSet.mem_range.mp hc_mem
          obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
          have hkn : k < n := natZF_inj.mp e1 ▸ k'.2
          have hkk : k' = ⟨k, hkn⟩ := Fin.ext (natZF_inj.mp e1); subst hkk
          have hknr : k < nr := lt_of_lt_of_le hkn hnnr
          obtain ⟨za, hza, _⟩ := ((hmem_P_at nr pr).mp hpr).1.2 (natZF k) (natZF_mem_natZF.mpr hknr)
          obtain ⟨b0, _, b1, _, rfl⟩ := ZFSet.mem_prod.mp (((hmem_P_at nr pr).mp hpr).2 ⟨k, hknr⟩ za hza)
          obtain ⟨zb, hzb, _⟩ := ((hmem_P_at nr hr).mp hhr).1.2 (natZF k) (natZF_mem_natZF.mpr hknr)
          obtain ⟨d0, _, d1, _, rfl⟩ := ZFSet.mem_prod.mp (((hmem_P_at nr hr).mp hhr).2 ⟨k, hknr⟩ zb hzb)
          dsimp only at e2; split_ifs at e2 with hs1
          · obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2
            exact ⟨d0, b1, ((hswapP_props hsr hpr hhr).2 ⟨k, hknr⟩ b0 b1 d0 d1 hza hzb).2 (hs0sr hs1),
              hle_oneQ k d0, (hpickCoord_spec ⟨k, hknr⟩ hsr hpr b0 b1 hza).2.1 (hs0sr hs1) ▸ hle_blk ⟨k, hkn⟩⟩
          · obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2
            obtain ⟨bit, hbit, _⟩ := ((hmem_C_at n s0).mp hs0).2 (natZF k) (natZF_mem_natZF.mpr hkn)
            have hs0_k : ZFSet.pair (natZF k) ∅ ∈ s0 := by
              rcases mem_twoZF.mp (ZFSet.pair_mem_prod.mp (((hmem_C_at n s0).mp hs0).1 hbit)).2 with rfl | rfl
              · exact hbit
              · exact (hs1 hbit).elim
            exact ⟨b0, d1, ((hswapP_props hsr hpr hhr).2 ⟨k, hknr⟩ b0 b1 d0 d1 hza hzb).1 (hs0sr hs0_k),
              (hpickCoord_spec ⟨k, hknr⟩ hsr hpr b0 b1 hza).1 (hs0sr hs0_k) ▸ hle_blk ⟨k, hkn⟩, hle_oneQ k d1⟩
        have hprG1 : pr ∈ G1 := ZFSet.mem_sep.mpr ⟨ZFSet.mem_iUnion.mpr ⟨nr, hpr⟩, sr, hr, hrU⟩
        exact ⟨hG1_gen.filter.up pr hprG1 _ heP (hmem_leP_set.mpr ⟨ZFSet.mem_iUnion.mpr ⟨nr, hpr⟩, heP, hle_pr⟩),
          ZFSet.mem_sep.mpr ⟨heP, sr, pr, hr, hrU, hle_sw⟩⟩
      have hbwd_of_coord : ∀ nr sr pr hr, sr ∈ C_at nr → pr ∈ P_at nr → ZFSet.pair sr (ZFSet.pair pr hr) ∈ U →
          s0 ⊆ sr → (∀ k : Fin n, leE (pickCoord sr pr k.1) (blk c k.1)) → c ∈ G := by
        intro nr sr pr hr hsr hpr hrU hs0sr hle_all
        have hnnr : n ≤ nr := hC_at_len_le hsr hs0 hs0sr
        have hcM0 : c ∈ em0.M := em0.zfc.trans _ (stage_mem em0 (hδ_props n).1 (hδ_props n).2).2.1 c hcE
        refine ZFSet.mem_sep.mpr ⟨(hmem_E_set c).mpr ⟨hcM0, δ n, (hδ_props n).1, (hδ_props n).2, hcE⟩,
          nr, sr, pr, hr, hsr, hpr, hrU, ?_⟩
        refine (hleE_projE_iff hsr hpr ⟨δ n, (hδ_props n).1, (hδ_props n).2, hcE⟩).mpr fun ξ v hξv hv => ?_
        have hξn : ξ ∈ δ n := hdom_c ξ v hξv
        have hex : ∃ m : ℕ, ξ ∈ δ (m + 1) := by
          cases n with | zero => exact (ZFSet.notMem_empty _ hξn).elim | succ n1 => exact ⟨n1, hξn⟩
        classical
        let k := Nat.find hex
        have hk1 : ξ ∈ δ (k + 1) := Nat.find_spec hex
        have hk0 : ξ ∉ δ k := by cases hk_eq : k with | zero => exact ZFSet.notMem_empty ξ | succ k' => exact Nat.find_min hex (by change k' < k; rw [hk_eq]; exact Nat.lt_succ_self k')
        have hkn : k < n := by by_contra hge; push Not at hge; exact hk0 (hδ_mono hge hξn)
        obtain ⟨b, hbk, hvb⟩ := hle_all ⟨k, hkn⟩ ξ v (((hblk_props hcE).2 ξ hk1 hk0 v).mpr (Or.inl hξv)) hv
        exact ⟨⟨k, lt_of_lt_of_le hkn hnnr⟩, hk1, hk0, b, hbk, hvb⟩
      refine ⟨⟨fun h => (hfwd h).1, fun h1 => ?_⟩, ⟨fun h => (hfwd h).2, fun h2 => ?_⟩⟩
      · obtain ⟨_, s1, h1', hU1⟩ := ZFSet.mem_sep.mp h1
        obtain ⟨r, hrU, hr1, hr2⟩ := hU.filter.compat _ hU1 _ hU'
        obtain ⟨nr, sr, pr, hr, hsr, hpr, _, rfl⟩ := hmem_R_poset.mp (hU.filter.sub hrU)
        have hs0sr : s0 ⊆ sr := hs0_sub.trans (hmem_leR_set.mp hr2).2.2.1
        have hnnr : n ≤ nr := hC_at_len_le hsr hs0 hs0sr
        refine hbwd_of_coord nr sr pr hr hsr hpr hrU hs0sr fun k => ?_
        have hknr : k.1 < nr := lt_of_lt_of_le k.2 hnnr
        by_cases hs1 : ZFSet.pair (natZF k.1) oneZF ∈ s0
        · have he_mem : ZFSet.pair (natZF k.1) (ZFSet.pair (oneQ k.1) (blk c k.1)) ∈ embedP s0 n c :=
            ZFSet.mem_range.mpr ⟨k, by rw [if_pos hs1]⟩
          obtain ⟨b0, b1, hzb, _, hb1⟩ := (hmem_leR_set.mp hr1).2.2.2.1 k.1 _ _ he_mem
          rwa [(hpickCoord_spec ⟨k.1, hknr⟩ hsr hpr b0 b1 hzb).2.1 (hs0sr hs1)]
        · obtain ⟨bit, hbit, _⟩ := ((hmem_C_at n s0).mp hs0).2 (natZF k.1) (natZF_mem_natZF.mpr k.2)
          have hs0_k : ZFSet.pair (natZF k.1) ∅ ∈ s0 := by
            rcases mem_twoZF.mp (ZFSet.pair_mem_prod.mp (((hmem_C_at n s0).mp hs0).1 hbit)).2 with rfl | rfl
            · exact hbit
            · exact (hs1 hbit).elim
          have he_mem : ZFSet.pair (natZF k.1) (ZFSet.pair (blk c k.1) (oneQ k.1)) ∈ embedP s0 n c :=
            ZFSet.mem_range.mpr ⟨k, by rw [if_neg hs1]⟩
          obtain ⟨b0, b1, hzb, hb0, _⟩ := (hmem_leR_set.mp hr1).2.2.2.1 k.1 _ _ he_mem
          rwa [(hpickCoord_spec ⟨k.1, hknr⟩ hsr hpr b0 b1 hzb).1 (hs0sr hs0_k)]
      · obtain ⟨_, s2, p2, h2', hU2, hsw2⟩ := ZFSet.mem_sep.mp h2
        obtain ⟨r, hrU, hr1, hr2⟩ := hU.filter.compat _ hU2 _ hU'
        obtain ⟨nr, sr, pr, hr, hsr, hpr, hhr, rfl⟩ := hmem_R_poset.mp (hU.filter.sub hrU)
        obtain ⟨n2, s2', p2', h2'', hs2', hp2', hh2', heq2⟩ := hmem_R_poset.mp (hU.filter.sub hU2)
        obtain ⟨rfl, e2'⟩ := ZFSet.pair_inj.mp heq2; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2'
        have hs0sr : s0 ⊆ sr := hs0_sub.trans (hmem_leR_set.mp hr2).2.2.1
        have hnnr : n ≤ nr := hC_at_len_le hsr hs0 hs0sr
        have hsw_le : leP (swapP sr pr hr) (embedP s0 n c) := fun k c0 c1 hc => by
          obtain ⟨x0, x1, hx, hx0, hx1⟩ := hsw2 k c0 c1 hc
          obtain ⟨y0, y1, hy, hy0, hy1⟩ := hswapP_mono hs2' hp2' hh2' hsr hpr hhr
            (hmem_leR_set.mp hr1).2.2.1 (hmem_leR_set.mp hr1).2.2.2.1 (hmem_leR_set.mp hr1).2.2.2.2 k x0 x1 hx
          exact ⟨y0, y1, hy, leE_trans hy0 hx0, leE_trans hy1 hx1⟩
        refine hbwd_of_coord nr sr pr hr hsr hpr hrU hs0sr fun k => ?_
        have hknr : k.1 < nr := lt_of_lt_of_le k.2 hnnr
        obtain ⟨za, hza, _⟩ := ((hmem_P_at nr pr).mp hpr).1.2 (natZF k.1) (natZF_mem_natZF.mpr hknr)
        obtain ⟨b0, _, b1, _, rfl⟩ := ZFSet.mem_prod.mp (((hmem_P_at nr pr).mp hpr).2 ⟨k.1, hknr⟩ za hza)
        obtain ⟨zb, hzb, _⟩ := ((hmem_P_at nr hr).mp hhr).1.2 (natZF k.1) (natZF_mem_natZF.mpr hknr)
        obtain ⟨d0, _, d1, _, rfl⟩ := ZFSet.mem_prod.mp (((hmem_P_at nr hr).mp hhr).2 ⟨k.1, hknr⟩ zb hzb)
        have hsw_uniq := ((hmem_P_at nr _).mp (hswapP_props hsr hpr hhr).1).1.2 (natZF k.1) (natZF_mem_natZF.mpr hknr)
        by_cases hs1 : ZFSet.pair (natZF k.1) oneZF ∈ s0
        · have he_mem : ZFSet.pair (natZF k.1) (ZFSet.pair (oneQ k.1) (blk c k.1)) ∈ embedP s0 n c :=
            ZFSet.mem_range.mpr ⟨k, by rw [if_pos hs1]⟩
          obtain ⟨y0, y1, hy, _, hy1⟩ := hsw_le k.1 _ _ he_mem
          have hsw_k := ((hswapP_props hsr hpr hhr).2 ⟨k.1, hknr⟩ b0 b1 d0 d1 hza hzb).2 (hs0sr hs1)
          obtain ⟨_, ey1⟩ := ZFSet.pair_inj.mp ((hsw_uniq.choose_spec.2 _ hy).trans (hsw_uniq.choose_spec.2 _ hsw_k).symm)
          rw [(hpickCoord_spec ⟨k.1, hknr⟩ hsr hpr b0 b1 hza).2.1 (hs0sr hs1), ← ey1]; exact hy1
        · obtain ⟨bit, hbit, _⟩ := ((hmem_C_at n s0).mp hs0).2 (natZF k.1) (natZF_mem_natZF.mpr k.2)
          have hs0_k : ZFSet.pair (natZF k.1) ∅ ∈ s0 := by
            rcases mem_twoZF.mp (ZFSet.pair_mem_prod.mp (((hmem_C_at n s0).mp hs0).1 hbit)).2 with rfl | rfl
            · exact hbit
            · exact (hs1 hbit).elim
          have he_mem : ZFSet.pair (natZF k.1) (ZFSet.pair (blk c k.1) (oneQ k.1)) ∈ embedP s0 n c :=
            ZFSet.mem_range.mpr ⟨k, by rw [if_neg hs1]⟩
          obtain ⟨y0, y1, hy, hy0, _⟩ := hsw_le k.1 _ _ he_mem
          have hsw_k := ((hswapP_props hsr hpr hhr).2 ⟨k.1, hknr⟩ b0 b1 d0 d1 hza hzb).1 (hs0sr hs0_k)
          obtain ⟨ey0, _⟩ := ZFSet.pair_inj.mp ((hsw_uniq.choose_spec.2 _ hy).trans (hsw_uniq.choose_spec.2 _ hsw_k).symm)
          rw [(hpickCoord_spec ⟨k.1, hknr⟩ hsr hpr b0 b1 hza).1 (hs0sr hs0_k), ← ey0]; exact hy0
    have hval_trans : ∀ σ, σ.rank ≤ (δ n).rank →
        val G1 (transName s0 n σ) = val G σ ∧ val G2 (transName s0 n σ) = val G σ := by
      intro σ
      induction σ using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
      | h σ ih =>
        intro hσr
        have h12 : ∀ (Gi : ZFSet.{u}), (∀ c ∈ stageE em0 (δ n), c ∈ G ↔ embedP s0 n c ∈ Gi) →
            (∀ π c, ZFSet.pair π c ∈ σ → val Gi (transName s0 n π) = val G π) →
            val Gi (transName s0 n σ) = val G σ := by
          intro Gi hiff hih
          ext y; rw [mem_val, mem_val]
          constructor
          · rintro ⟨π', q', hq'G, hmem, rfl⟩
            obtain ⟨π, c, hπc, hcE, heq⟩ := (hmem_transName s0 n σ _).mp hmem
            obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
            exact ⟨π, c, (hiff c hcE).mpr hq'G, hπc, (hih π c hπc).symm⟩
          · rintro ⟨π, c, hcG, hπc, rfl⟩
            obtain ⟨o', ho'M, ho', hc'⟩ := hG_gen.sub c hcG
            have hcr : c.rank ≤ (δ n).rank := le_of_lt ((ZFSet.rank_lt_of_mem (by
              rw [ZFSet.mem_sUnion]; exact ⟨{π, c}, ZFSet.mem_sUnion.mpr ⟨ZFSet.pair π c, hπc, by simp [ZFSet.pair]⟩, by simp⟩
              : c ∈ ⋃₀ ⋃₀ σ)).trans_le ((ZFSet.rank_sUnion_le _).trans (ZFSet.rank_sUnion_le σ)) |>.trans_le hσr)
            have hcE : c ∈ stageE em0 (δ n) := mem_stageE_of_rank_le em0 (hδ_props n).1 (hδ_props n).2 ho'M ho' hc' hcr
            exact ⟨transName s0 n π, embedP s0 n c, (hiff c hcE).mp hcG,
              (hmem_transName s0 n σ _).mpr ⟨π, c, hπc, hcE, rfl⟩, hih π c hπc⟩
        exact ⟨h12 G1 (fun c hc => (hembed_iff c hc).1) (fun π c hπc => (ih π (pair_fst_rank_lt hπc) (le_of_lt ((pair_fst_rank_lt hπc).trans_le hσr))).1),
          h12 G2 (fun c hc => (hembed_iff c hc).2) (fun π c hπc => (ih π (pair_fst_rank_lt hπc) (le_of_lt ((pair_fst_rank_lt hπc).trans_le hσr))).2)⟩
    exact ⟨⟨transName s0 n τ, htransW n s0 τ hs0 hτM, (hval_trans τ hτr).1⟩,
      ⟨transName s0 n τ, htransW n s0 τ hs0 hτM, (hval_trans τ hτr).2⟩⟩
  exact ⟨fun z hz => (hboth z hz).1, fun z hz => (hboth z hz).2⟩
-- 10b: `r1 k`, `R1 = val G1 R1_dot ∈ N1`, and `I_bool.{u} k = true → r1 k ∈ M ∧ (r1 k).rank < α`!
noncomputable def r1 (k : ℕ) : ZFSet.{u} :=
  (Q k).sep fun c => ∃ p ∈ G1, ∃ b0 b1, ZFSet.pair (natZF k) (ZFSet.pair b0 b1) ∈ p ∧ leE b1 c
theorem hval_R1k : ∀ k : ℕ, val G1.{u} (R1_k_dot k) = r1 k := by
  intro k; ext y; dsimp only [r1]; rw [mem_val, ZFSet.mem_sep]
  constructor
  · rintro ⟨σ, p, hpG1, hmem, rfl⟩
    obtain ⟨_, c, hcQ, p', _, heq, b0, b1, hpb, hle⟩ := ZFSet.mem_sep.mp hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    rw [val_check hG1_gen.filter.one_mem c]
    exact ⟨hcQ, p, hpG1, b0, b1, hpb, hle⟩
  · rintro ⟨hcQ, p, hpG1, b0, b1, hpb, hle⟩
    refine ⟨check ∅ y, p, hpG1, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_range.mpr ⟨⟨y, hcQ⟩, rfl⟩,
      hG1_gen.filter.sub hpG1⟩, y, hcQ, p, hG1_gen.filter.sub hpG1, rfl, b0, b1, hpb, hle⟩, val_check hG1_gen.filter.one_mem y⟩
theorem hval_opName : ∀ σ τ, val G1.{u} (opName σ τ) = ZFSet.pair (val G1 σ) (val G1 τ) := by
  intro σ τ
  have h1 : val G1 ({ZFSet.pair σ ∅} : ZFSet.{u}) = ({val G1 σ} : ZFSet.{u}) := by
    ext z; rw [mem_val, ZFSet.mem_singleton]
    exact ⟨fun ⟨a, _, _, hm, h⟩ => by obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp (ZFSet.mem_singleton.mp hm); exact h.symm,
      fun h => ⟨σ, ∅, hG1_gen.filter.one_mem, ZFSet.mem_singleton.mpr rfl, h.symm⟩⟩
  have h2 : val G1 ({ZFSet.pair σ ∅, ZFSet.pair τ ∅} : ZFSet.{u}) = ({val G1 σ, val G1 τ} : ZFSet.{u}) := by
    ext z; rw [mem_val, ZFSet.mem_pair]
    constructor
    · rintro ⟨a, _, _, hm, rfl⟩
      rcases ZFSet.mem_pair.mp hm with h | h <;> [exact Or.inl (congrArg (val G1) (ZFSet.pair_inj.mp h).1); exact Or.inr (congrArg (val G1) (ZFSet.pair_inj.mp h).1)]
    · rintro (rfl | rfl)
      · exact ⟨σ, ∅, hG1_gen.filter.one_mem, ZFSet.mem_pair.mpr (Or.inl rfl), rfl⟩
      · exact ⟨τ, ∅, hG1_gen.filter.one_mem, ZFSet.mem_pair.mpr (Or.inr rfl), rfl⟩
  ext z; rw [mem_val, ZFSet.pair, ZFSet.mem_pair]
  constructor
  · rintro ⟨w, _, _, hm, rfl⟩
    rcases ZFSet.mem_pair.mp hm with h | h
    · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h; exact Or.inl h1
    · obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h; exact Or.inr h2
  · rintro (rfl | rfl)
    · exact ⟨_, ∅, hG1_gen.filter.one_mem, ZFSet.mem_pair.mpr (Or.inl rfl), h1⟩
    · exact ⟨_, ∅, hG1_gen.filter.one_mem, ZFSet.mem_pair.mpr (Or.inr rfl), h2⟩
noncomputable def R1 : ZFSet.{u} := val G1 R1_dot
theorem hR1N1 : R1.{u} ∈ N1 := ⟨R1_dot, hR1W, rfl⟩
theorem hR1_spec : ∀ k : ℕ, ZFSet.pair (natZF k) (r1.{u} k) ∈ R1 ∧ ∀ y : ZFSet.{u}, ZFSet.pair (natZF k) y ∈ R1 → y = r1 k := by
  intro k
  have hmem_R1 : ∀ z : ZFSet.{u}, z ∈ R1.{u} ↔ ∃ j : ℕ, z = ZFSet.pair (natZF j) (r1 j) := fun z => by
    dsimp only [R1]; rw [mem_val]
    constructor
    · rintro ⟨σ, _, _, hm, rfl⟩
      obtain ⟨j, he⟩ := ZFSet.mem_range.mp hm
      obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp he
      exact ⟨j, by rw [hval_opName, val_check hG1_gen.filter.one_mem, hval_R1k]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, ∅, hG1_gen.filter.one_mem, ZFSet.mem_range.mpr ⟨j, rfl⟩,
        by rw [hval_opName, val_check hG1_gen.filter.one_mem, hval_R1k]⟩
  exact ⟨(hmem_R1 _).mpr ⟨k, rfl⟩, fun y hy => by
    obtain ⟨j, he⟩ := (hmem_R1 _).mp hy
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp he
    rw [← natZF_inj.mp e1] at e2; exact e2⟩
theorem hr1_true : ∀ k : ℕ, I_bool.{u} k = true → r1.{u} k ∈ M ∧ (r1 k).rank < α := by
  intro k htrue
  have hrk_rank : (r1 k).rank < α :=
    lt_of_le_of_lt (ZFSet.rank_le_iff.mpr fun w hw => ZFSet.rank_lt_of_mem (ZFSet.sep_subset hw))
      (hrank_lt_α (Q k) (hQ_mem k))
  refine ⟨?_, hrk_rank⟩
  let Gdot_k : ZFSet.{u} := ZFSet.range fun c : Q k => ZFSet.pair (check ∅ c.1) c.1
  refine ⟨Gdot_k, em0.gdot_mem (hQ_mem k), ?_⟩
  ext c; dsimp only [r1]; rw [mem_val, ZFSet.mem_sep]
  have hval_gdot : (∃ σ s, s ∈ G ∧ ZFSet.pair σ s ∈ Gdot_k ∧ val G σ = c) ↔ c ∈ Q k ∧ c ∈ G := by
    constructor
    · rintro ⟨σ, s, hsG, hm, rfl⟩
      obtain ⟨⟨c', hc'Q⟩, he⟩ := ZFSet.mem_range.mp hm
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      rw [val_check hG_gen.one_mem]; exact ⟨hc'Q, hsG⟩
    · rintro ⟨hcQ, hcG⟩
      exact ⟨check ∅ c, c, hcG, ZFSet.mem_range.mpr ⟨⟨c, hcQ⟩, rfl⟩, val_check hG_gen.one_mem c⟩
  rw [hval_gdot]
  refine and_congr_right fun hcQ => ?_
  obtain ⟨nk, sk, pk, hk, hknk, hsk, _, _, hUk⟩ := hU_long.{u} (k + 1)
  have hsk1 : ZFSet.pair (natZF k) oneZF ∈ sk := by
    obtain ⟨bit, hbit, _⟩ := ((hmem_C_at nk sk).mp hsk).2 (natZF k) (natZF_mem_natZF.mpr hknk)
    rcases mem_twoZF.mp (ZFSet.pair_mem_prod.mp (((hmem_C_at nk sk).mp hsk).1 hbit)).2 with rfl | rfl
    · exact ((Bool.false_ne_true (((hI_iff k sk pk hk hUk).2 hbit).symm.trans htrue))).elim
    · exact hbit
  constructor
  · intro hcG
    obtain ⟨_, m, sm, pm, hm, hsm, hpm, hUm, hle_m⟩ := ZFSet.mem_sep.mp hcG
    obtain ⟨r, hrU, hr1, hr2⟩ := hU.filter.compat _ hUm _ hUk
    obtain ⟨nr, sr, pr, hr, hsr, hpr, _, rfl⟩ := hmem_R_poset.mp (hU.filter.sub hrU)
    have hknr : k < nr := lt_of_lt_of_le hknk (hC_at_len_le hsr hsk (hmem_leR_set.mp hr2).2.2.1)
    have hsr1 : ZFSet.pair (natZF k) oneZF ∈ sr := (hmem_leR_set.mp hr2).2.2.1 hsk1
    obtain ⟨za, hza, _⟩ := ((hmem_P_at nr pr).mp hpr).1.2 (natZF k) (natZF_mem_natZF.mpr hknr)
    obtain ⟨b0, _, b1, _, rfl⟩ := ZFSet.mem_prod.mp (((hmem_P_at nr pr).mp hpr).2 ⟨k, hknr⟩ za hza)
    refine ⟨pr, ZFSet.mem_sep.mpr ⟨ZFSet.mem_iUnion.mpr ⟨nr, hpr⟩, sr, hr, hrU⟩, b0, b1, hza, ?_⟩
    -- Show `leE b1 c` (using `leE (projE sr pr nr) (projE sm pm m) ≤ c`)!
    have hmnr : m ≤ nr := hC_at_len_le hsr hsm (hmem_leR_set.mp hr1).2.2.1
    have hpr_c : leE (projE sr pr nr) c := by
      refine leE_trans ?_ hle_m
      refine (hleE_projE_iff hsr hpr ⟨δ m, (hδ_props m).1, (hδ_props m).2, (hprojE_props hsm hpm m le_rfl).1⟩).mpr ?_
      intro ξ v hξv hv
      obtain ⟨j, hj1, hj0, b, hbj, hvb⟩ := (hleE_projE_iff hsm hpm ⟨δ m, (hδ_props m).1, (hδ_props m).2, (hprojE_props hsm hpm m le_rfl).1⟩).mp (leE_refl _) ξ v hξv hv
      obtain ⟨zj, hzj, _⟩ := ((hmem_P_at m pm).mp hpm).1.2 (natZF j.1) (natZF_mem_natZF.mpr j.2)
      obtain ⟨x0, _, x1, _, rfl⟩ := ZFSet.mem_prod.mp (((hmem_P_at m pm).mp hpm).2 j zj hzj)
      obtain ⟨y0, y1, hyz, hy0, hy1⟩ := (hmem_leR_set.mp hr1).2.2.2.1 j.1 x0 x1 hzj
      obtain ⟨bit, hbit, _⟩ := ((hmem_C_at m sm).mp hsm).2 (natZF j.1) (natZF_mem_natZF.mpr j.2)
      have hneb : b ≠ ∅ := fun h0 => hv (by ext w; exact ⟨fun hw => (ZFSet.notMem_empty w (h0 ▸ hvb hw)).elim, fun hw => (ZFSet.notMem_empty w hw).elim⟩)
      rcases mem_twoZF.mp (ZFSet.pair_mem_prod.mp (((hmem_C_at m sm).mp hsm).1 hbit)).2 with rfl | rfl
      · rw [(hpickCoord_spec j hsm hpm x0 x1 hzj).1 hbit] at hbj
        obtain ⟨d, hdy, hbd⟩ := hy0 ξ b hbj hneb
        exact ⟨⟨j.1, lt_of_lt_of_le j.2 hmnr⟩, hj1, hj0, d,
          ((hpickCoord_spec ⟨j.1, lt_of_lt_of_le j.2 hmnr⟩ hsr hpr y0 y1 hyz).1 ((hmem_leR_set.mp hr1).2.2.1 hbit)).symm ▸ hdy, hvb.trans hbd⟩
      · rw [(hpickCoord_spec j hsm hpm x0 x1 hzj).2.1 hbit] at hbj
        obtain ⟨d, hdy, hbd⟩ := hy1 ξ b hbj hneb
        exact ⟨⟨j.1, lt_of_lt_of_le j.2 hmnr⟩, hj1, hj0, d,
          ((hpickCoord_spec ⟨j.1, lt_of_lt_of_le j.2 hmnr⟩ hsr hpr y0 y1 hyz).2.1 ((hmem_leR_set.mp hr1).2.2.1 hbit)).symm ▸ hdy, hvb.trans hbd⟩
    intro ξ v hξv hv
    have hξ1 : ξ ∈ δ (k + 1) := stageE_dom_subset em0 (hδ_props (k + 1)).1 (hδ_props (k + 1)).2 (ZFSet.mem_sep.mp hcQ).1 ξ v hξv
    have hξ0 : ξ ∉ δ k := fun h => hv ((ZFSet.mem_sep.mp hcQ).2.2 ξ h v hξv)
    obtain ⟨d, hd, hvd⟩ := hpr_c ξ v hξv hv
    have hd_pick : ZFSet.pair ξ d ∈ pickCoord sr pr k := ((hprojE_props hsr hpr nr le_rfl).2 k hknr ξ hξ1 hξ0 d).mp hd
    rw [(hpickCoord_spec ⟨k, hknr⟩ hsr hpr b0 b1 hza).2.1 hsr1] at hd_pick
    exact ⟨d, hd_pick, hvd⟩
  · rintro ⟨p, hpG1, b0, b1, hpb, hb1c⟩
    obtain ⟨_, sp, hp', hUp⟩ := ZFSet.mem_sep.mp hpG1
    obtain ⟨r, hrU, hr1, hr2⟩ := hU.filter.compat _ hUp _ hUk
    obtain ⟨nr, sr, pr, hr, hsr, hpr, _, rfl⟩ := hmem_R_poset.mp (hU.filter.sub hrU)
    have hknr : k < nr := lt_of_lt_of_le hknk (hC_at_len_le hsr hsk (hmem_leR_set.mp hr2).2.2.1)
    have hsr1 : ZFSet.pair (natZF k) oneZF ∈ sr := (hmem_leR_set.mp hr2).2.2.1 hsk1
    obtain ⟨d0, d1, hzd, _, hd1⟩ := (hmem_leR_set.mp hr1).2.2.2.1 k b0 b1 hpb
    have hcE : c ∈ stageE em0 (δ (k + 1)) := (ZFSet.mem_sep.mp hcQ).1
    have hcM0 : c ∈ em0.M := em0.zfc.trans _ (stage_mem em0 (hδ_props (k + 1)).1 (hδ_props (k + 1)).2).2.1 c hcE
    refine ZFSet.mem_sep.mpr ⟨(hmem_E_set c).mpr ⟨hcM0, δ (k + 1), (hδ_props (k + 1)).1, (hδ_props (k + 1)).2, hcE⟩,
      nr, sr, pr, hr, hsr, hpr, hrU, ?_⟩
    refine (hleE_projE_iff hsr hpr ⟨δ (k + 1), (hδ_props (k + 1)).1, (hδ_props (k + 1)).2, hcE⟩).mpr fun ξ v hξv hv => ?_
    have hξ1 : ξ ∈ δ (k + 1) := stageE_dom_subset em0 (hδ_props (k + 1)).1 (hδ_props (k + 1)).2 hcE ξ v hξv
    have hξ0 : ξ ∉ δ k := fun h => hv ((ZFSet.mem_sep.mp hcQ).2.2 ξ h v hξv)
    obtain ⟨u, hu, hvu⟩ := leE_trans hd1 hb1c ξ v hξv hv
    exact ⟨⟨k, hknr⟩, hξ1, hξ0, u, ((hpickCoord_spec ⟨k, hknr⟩ hsr hpr d0 d1 hzd).2.1 hsr1).symm ▸ hu, hvu⟩
-- 10c: Claim B — `I_set ∉ N1`!
theorem hI_not_N1 : I_set.{u} ∉ N1 := by
  rintro ⟨τ, hτW, hτ_eq⟩
  -- `DB := { (s,p,h) ∈ R_poset | ∃ k ∈ ω, ∃ ck, pair k ck ∈ checkSeq ∧ ((pair k ∅ ∈ s ∧ forcesMemSet P leP p ck τ) ∨ (pair k oneZF ∈ s ∧ ∀ p' ∈ P, pair p' p ∈ leP → ¬ forcesMemSet P leP p' ck τ)) }`
  let fmDB : Fm := FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex
    (.and (FmOps.inst3 0 2 1 FmOps.fmIsOPair)
      (.and (FmOps.inst3 4 3 0 FmOps.fmIsOPair)
        (FmOps.bex 8 (FmOps.ex (.and (FmOps.inst3 11 1 0 FmOps.fmApp)
          (FmOps.or
            (.and (FmOps.inst3 5 1 12 FmOps.fmApp) (FmOps.inst5 4 0 7 8 9 fmForcesMemSet))
            (.and (FmOps.inst3 5 1 13 FmOps.fmApp)
              (FmOps.ball 8 (FmOps.imp (FmOps.inst3 10 0 5 FmOps.fmApp)
                (.neg (FmOps.inst5 0 1 8 9 10 fmForcesMemSet))))))))))))))
  let wB : ℕ → ZFSet.{u} := fun k => match k with
    | 0 => τ | 1 => P_poset | 2 => leP_set | 3 => omegaZF | 4 => checkSeq | 5 => ∅ | _ => oneZF
  have hwBM : ∀ k, wB k ∈ emW.M := fun k => by
    cases k with | zero => exact hτW | succ k => cases k with | zero => exact hPW | succ k => cases k with | zero => exact hlePW | succ k => cases k with | zero => exact emW.zfc.infinity | succ k => cases k with | zero => exact hckW | succ k => cases k with | zero => exact emW.empty_mem | succ _ => exact oneZF_mem_em emW
  obtain ⟨DB, hDBM, hDB_spec⟩ := emW.zfc.separation fmDB wB hwBM R_poset hRW
  have hDB_dense : ∀ r ∈ R_poset, ∃ r' ∈ DB, ZFSet.pair r' r ∈ leR_set := by
    intro r hr
    obtain ⟨n, s, p, h, hs, hp, hh, rfl⟩ := hmem_R_poset.mp hr
    have hck_nM : check ∅ (natZF n) ∈ emW.M := emW.check_mem emW.empty_mem (natZF_mem_em emW n)
    by_cases hex : ∃ p' ∈ P_poset, leP p' p ∧ forcesMemSet P_poset leP_set p' (check ∅ (natZF n)) τ
    · obtain ⟨p', hp'P, hlp', hfp'⟩ := hex
      obtain ⟨n', hp'n'⟩ := ZFSet.mem_iUnion.mp hp'P
      have hnn' : n ≤ n' := hP_at_len_le hp'n' hp hlp'
      let N := n' + 1
      obtain ⟨hs', hss', hs'_pad⟩ := hpadC (Nat.le_succ_of_le hnn') hs (mem_twoZF.mpr (Or.inl rfl))
      have hp'' := (hpadP (Nat.le_succ n') hp'n').1
      have hlp'' := (hpadP (Nat.le_succ n') hp'n').2
      have hh' := (hpadP (Nat.le_succ_of_le hnn') hh).1
      have hlh' := (hpadP (Nat.le_succ_of_le hnn') hh).2
      have hfp'' : forcesMemSet P_poset leP_set (padP p' n' N) (check ∅ (natZF n)) τ :=
        forcesMemSet_mono hPreP (ZFSet.mem_iUnion.mpr ⟨N, hp''⟩)
          (hmem_leP_set.mpr ⟨ZFSet.mem_iUnion.mpr ⟨N, hp''⟩, hp'P, hlp''⟩) hfp'
      let r' := ZFSet.pair (padC s n N ∅) (ZFSet.pair (padP p' n' N) (padP h n N))
      have hr'R : r' ∈ R_poset := hmem_R_poset.mpr ⟨N, _, _, _, hs', hp'', hh', rfl⟩
      have hlp_tot : leP (padP p' n' N) p := fun k a0 a1 ha =>
        let ⟨b0, b1, hb, h1, h2⟩ := hlp' k a0 a1 ha; let ⟨c0, c1, hc, h3, h4⟩ := hlp'' k b0 b1 hb
        ⟨c0, c1, hc, leE_trans h3 h1, leE_trans h4 h2⟩
      refine ⟨r', (hDB_spec r').mpr ⟨hr'R, ?_⟩, hmem_leR_set.mpr ⟨hr'R, hr, hss', hlp_tot, hlh'⟩⟩
      have hs'M := hM0_sub_W (hC_at_sub_em0 N _ hs')
      have hp''M := hM0_sub_W (hP_at_sub_em0 N _ hp'')
      have hh'M := hM0_sub_W (hP_at_sub_em0 N _ hh')
      have hphM := emW.pair_mem hp''M hh'M
      have hr'M := emW.pair_mem hs'M hphM
      dsimp only [fmDB]; simp only [FmOps.sat_ex]
      refine ⟨_, hs'M, _, hp''M, _, hh'M, _, hphM,
        by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hphM)]; rfl,
        by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hr'M)]; rfl, ?_⟩
      rw [FmOps.sat_bex emW.zfc.trans (by dsimp only [cons, wB]; exact emW.zfc.infinity)]
      refine ⟨natZF n, natZF_mem_omega n, ?_⟩
      rw [FmOps.sat_ex]
      refine ⟨check ∅ (natZF n), hck_nM,
        by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, wB, hckW])]; exact ZFSet.mem_range.mpr ⟨n, rfl⟩,
        (FmOps.sat_or _ _ _ _).mpr (Or.inl ⟨by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, hs'M])]; exact hs'_pad n le_rfl (Nat.lt_succ_of_le hnn'), ?_⟩)⟩
      rw [FmOps.inst5, FmOps.sat_rename]
      have hc : (cons (check ∅ (natZF n)) (cons (natZF n) (cons (ZFSet.pair (padP p' n' N) (padP h n N)) (cons (padP h n N) (cons (padP p' n' N) (cons (padC s n N ∅) (cons r' wB)))))) ∘
          fun k => match k with | 0 => 4 | 1 => 0 | 2 => 7 | 3 => 8 | _ => 9) =
          cons (padP p' n' N) (cons (check ∅ (natZF n)) (cons τ (fun k => match k with | 0 => P_poset | _ => leP_set))) := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
      rw [hc, emW.sat_fmForcesMemSet hPW hlePW hPreP.le_sub hp''M hck_nM hτW]
      exact ⟨ZFSet.mem_iUnion.mpr ⟨N, hp''⟩, hfp''⟩
    · push Not at hex
      let N := n + 1
      obtain ⟨hs', hss', hs'_pad⟩ := hpadC (Nat.le_succ n : n ≤ N) hs (mem_twoZF.mpr (Or.inr rfl) : oneZF ∈ twoZF)
      have hp' := (hpadP (Nat.le_succ n : n ≤ N) hp).1
      have hlp' := (hpadP (Nat.le_succ n : n ≤ N) hp).2
      have hh' := (hpadP (Nat.le_succ n : n ≤ N) hh).1
      have hlh' := (hpadP (Nat.le_succ n : n ≤ N) hh).2
      let r' := ZFSet.pair (padC s n N oneZF) (ZFSet.pair (padP p n N) (padP h n N))
      have hr'R : r' ∈ R_poset := hmem_R_poset.mpr ⟨N, _, _, _, hs', hp', hh', rfl⟩
      refine ⟨r', (hDB_spec r').mpr ⟨hr'R, ?_⟩, hmem_leR_set.mpr ⟨hr'R, hr, hss', hlp', hlh'⟩⟩
      have hs'M := hM0_sub_W (hC_at_sub_em0 N _ hs')
      have hp'M := hM0_sub_W (hP_at_sub_em0 N _ hp')
      have hh'M := hM0_sub_W (hP_at_sub_em0 N _ hh')
      have hphM := emW.pair_mem hp'M hh'M
      have hr'M := emW.pair_mem hs'M hphM
      dsimp only [fmDB]; simp only [FmOps.sat_ex]
      refine ⟨_, hs'M, _, hp'M, _, hh'M, _, hphM,
        by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hphM)]; rfl,
        by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hr'M)]; rfl, ?_⟩
      rw [FmOps.sat_bex emW.zfc.trans (by dsimp only [cons, wB]; exact emW.zfc.infinity)]
      refine ⟨natZF n, natZF_mem_omega n, ?_⟩
      rw [FmOps.sat_ex]
      refine ⟨check ∅ (natZF n), hck_nM,
        by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, wB, hckW])]; exact ZFSet.mem_range.mpr ⟨n, rfl⟩,
        (FmOps.sat_or _ _ _ _).mpr (Or.inr ⟨by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, hs'M])]; exact hs'_pad n le_rfl (Nat.lt_succ_self n), ?_⟩)⟩
      rw [FmOps.sat_ball emW.zfc.trans (by simp [cons, wB, hPW])]
      intro p'' hp''P
      have hp''M := emW.zfc.trans P_poset hPW p'' hp''P
      rw [FmOps.sat_imp]
      intro hle_s hfm_s
      rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, wB, hlePW])] at hle_s
      rw [FmOps.inst5, FmOps.sat_rename] at hfm_s
      have hc : (cons p'' (cons (check ∅ (natZF n)) (cons (natZF n) (cons (ZFSet.pair (padP p n N) (padP h n N)) (cons (padP h n N) (cons (padP p n N) (cons (padC s n N oneZF) (cons r' wB))))))) ∘
          fun k => match k with | 0 => 0 | 1 => 1 | 2 => 8 | 3 => 9 | _ => 10) =
          cons p'' (cons (check ∅ (natZF n)) (cons τ (fun k => match k with | 0 => P_poset | _ => leP_set))) := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
      rw [hc, emW.sat_fmForcesMemSet hPW hlePW hPreP.le_sub hp''M hck_nM hτW] at hfm_s
      have hlp''_p : leP p'' p := fun k a0 a1 ha =>
        let ⟨b0, b1, hb, h1, h2⟩ := hlp' k a0 a1 ha; let ⟨c0, c1, hc', h3, h4⟩ := (hmem_leP_set.mp hle_s).2.2 k b0 b1 hb
        ⟨c0, c1, hc', leE_trans h3 h1, leE_trans h4 h2⟩
      exact hex p'' hp''P hlp''_p hfm_s.2
  obtain ⟨r, hrU, hrDB⟩ := hU.meets DB hDBM (fun z hz => (hDB_spec z).mp hz |>.1) hDB_dense
  obtain ⟨hrR, hsat⟩ := (hDB_spec r).mp hrDB
  obtain ⟨n, s, p, h, hs0, hp0, hh0, rfl⟩ := hmem_R_poset.mp hrR
  have hrM := hM0_sub_W (hR_sub_em0 _ hrR)
  dsimp only [fmDB] at hsat; simp only [FmOps.sat_ex] at hsat
  rcases hsat with ⟨s1, hsM, p1, hpM, h1, hhM, ph, hphM, hph, hr_eq, hbex⟩
  rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hphM])] at hph
  rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hrM])] at hr_eq
  simp only [Function.comp, cons] at hph hr_eq
  subst hph; obtain ⟨rfl, e2⟩ := ZFSet.pair_inj.mp hr_eq; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2
  rw [FmOps.sat_bex emW.zfc.trans (by dsimp only [cons, wB]; exact emW.zfc.infinity)] at hbex
  rcases hbex with ⟨k_z, hkω, hex_ck⟩
  rw [FmOps.sat_ex] at hex_ck; rcases hex_ck with ⟨ck, hckM, hck_app, hor⟩
  rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, wB, hckW])] at hck_app
  obtain ⟨k, hek⟩ := ZFSet.mem_range.mp hck_app
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hek
  have hpG1 : p ∈ G1 := ZFSet.mem_sep.mpr ⟨ZFSet.mem_iUnion.mpr ⟨n, hp0⟩, s, h, hrU⟩
  rw [FmOps.sat_or] at hor
  rcases hor with ⟨hs_0, hfm⟩ | ⟨hs_1, hball⟩
  · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, hsM])] at hs_0
    rw [FmOps.inst5, FmOps.sat_rename] at hfm
    have hc : (cons (check ∅ (natZF k)) (cons (natZF k) (cons (ZFSet.pair p h) (cons h (cons p (cons s (cons (ZFSet.pair s (ZFSet.pair p h)) wB)))))) ∘
        fun k => match k with | 0 => 4 | 1 => 0 | 2 => 7 | 3 => 8 | _ => 9) =
        cons p (cons (check ∅ (natZF k)) (cons τ (fun k => match k with | 0 => P_poset | _ => leP_set))) := by
      funext j; cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j <;> rfl
    rw [hc, emW.sat_fmForcesMemSet hPW hlePW hPreP.le_sub hpM hckM hτW] at hfm
    have hmem_val : val G1 (check ∅ (natZF k)) ∈ val G1 τ :=
      (setForcing_atomic_truth emW hPW hlePW hPreP hG1_gen (check ∅ (natZF k), τ) hckM hτW).1.mpr ⟨p, hpG1, hfm.2⟩
    rw [val_check hG1_gen.filter.one_mem, hτ_eq, hmem_I_set] at hmem_val
    obtain ⟨j, hej, hjtrue⟩ := hmem_val
    rw [← natZF_inj.mp hej] at hjtrue
    exact Bool.false_ne_true (((hI_iff k s p h hrU).2 hs_0).symm.trans hjtrue)
  · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, hsM])] at hs_1
    have hmem_I : natZF k ∈ val G1 τ := by
      rw [hτ_eq, hmem_I_set]; exact ⟨k, rfl, (hI_iff k s p h hrU).1 hs_1⟩
    rw [← val_check hG1_gen.filter.one_mem (natZF k)] at hmem_I
    obtain ⟨p1, hp1G1, hfp1⟩ := (setForcing_atomic_truth emW hPW hlePW hPreP hG1_gen (check ∅ (natZF k), τ) hckM hτW).1.mp hmem_I
    obtain ⟨p', hp'G1, hle1, hle2⟩ := hG1_gen.filter.compat p1 hp1G1 p hpG1
    have hp'P := hG1_gen.filter.sub hp'G1
    have hp'M := emW.zfc.trans P_poset hPW p' hp'P
    have hfp' : forcesMemSet P_poset leP_set p' (check ∅ (natZF k)) τ := forcesMemSet_mono hPreP hp'P hle1 hfp1
    rw [FmOps.sat_ball emW.zfc.trans (by simp [cons, wB, hPW])] at hball
    have h1 := hball p' hp'P
    rw [FmOps.sat_imp] at h1
    apply h1 (by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, wB, hlePW])]; exact hle2)
    rw [FmOps.inst5, FmOps.sat_rename]
    have hc : (cons p' (cons (check ∅ (natZF k)) (cons (natZF k) (cons (ZFSet.pair p h) (cons h (cons p (cons s (cons (ZFSet.pair s (ZFSet.pair p h)) wB))))))) ∘
        fun k => match k with | 0 => 0 | 1 => 1 | 2 => 8 | 3 => 9 | _ => 10) =
        cons p' (cons (check ∅ (natZF k)) (cons τ (fun k => match k with | 0 => P_poset | _ => leP_set))) := by
      funext j; cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j <;> rfl
    rw [hc, emW.sat_fmForcesMemSet hPW hlePW hPreP.le_sub hp'M hckM hτW]
    exact ⟨hp'P, hfp'⟩
-- 10d: Claim D — `∀ k, I_bool.{u} k = false → r1 k ∉ N2`!
theorem hr1_false : ∀ k : ℕ, I_bool.{u} k = false → r1.{u} k ∉ N2 := by
  intro k hfalse ⟨τ, hτW, hτ_eq⟩
  -- Params `wD`: 0=τ, 1=P_poset, 2=leP_set, 3=natZF k, 4=Q k, 5=checkQSeq, 6=∅, 7=oneZF
  -- Under 10 `ex`s (`s, p, h, ph, q, pa, a0, a1, a, ca`):
  --   0=ca, 1=a, 2=a1, 3=a0, 4=pa, 5=q, 6=ph, 7=h, 8=p, 9=s, 10=r, 11=τ, 12=P, 13=leP, 14=kZF, 15=Qk, 16=checkQSeq, 17=∅, 18=oneZF
  let fmDD : Fm := FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex
    (.and (FmOps.inst3 0 2 1 FmOps.fmIsOPair)
      (.and (FmOps.inst3 4 3 0 FmOps.fmIsOPair)
        (FmOps.or (FmOps.inst3 3 8 12 FmOps.fmApp)
          (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex (FmOps.ex
            (.and (.mem 5 12)
              (.and (FmOps.rename (fun j => match j with | 0 => 5 | 1 => 9 | 2 => 8 | 3 => 7 | 4 => 17 | _ => 18) fmIsSwap)
                (.and (FmOps.inst3 4 3 2 FmOps.fmIsOPair)
                  (.and (FmOps.inst3 8 14 4 FmOps.fmApp)
                    (.and (.mem 1 15)
                      (.and (FmOps.inst3 16 1 0 FmOps.fmApp)
                        (.and (FmOps.inst3 9 14 17 FmOps.fmApp)
                          (FmOps.or
                            (.and (FmOps.inst2 2 1 fmLeERaw)
                              (FmOps.ball 12 (FmOps.imp (FmOps.inst3 14 0 6 FmOps.fmApp)
                                (.neg (FmOps.inst5 0 1 12 13 14 fmForcesMemSet)))))
                            (.and (FmOps.ball 15 (.neg (.and (FmOps.inst2 0 3 fmLeERaw) (FmOps.inst2 0 2 fmLeERaw))))
                              (FmOps.inst5 5 0 11 12 13 fmForcesMemSet))))))))))))))))))))))
  let wD : ℕ → ZFSet.{u} := fun j => match j with
    | 0 => τ | 1 => P_poset | 2 => leP_set | 3 => natZF k | 4 => Q k | 5 => checkQSeq | 6 => ∅ | _ => oneZF
  have hwDM : ∀ j, wD j ∈ emW.M := fun j => by
    cases j with | zero => exact hτW | succ j => cases j with | zero => exact hPW | succ j => cases j with | zero => exact hlePW | succ j => cases j with | zero => exact natZF_mem_em emW k | succ j => cases j with | zero => exact hM0_sub_W (hQ_mem k) | succ j => cases j with | zero => exact hckQW | succ j => cases j with | zero => exact emW.empty_mem | succ _ => exact oneZF_mem_em emW
  obtain ⟨DD, hDDM, hDD_spec⟩ := emW.zfc.separation fmDD wD hwDM R_poset hRW
  have hDD_dense : ∀ r ∈ R_poset, ∃ r' ∈ DD, ZFSet.pair r' r ∈ leR_set := by
    intro r hr
    obtain ⟨n, s, p, h, hs, hp, hh, rfl⟩ := hmem_R_poset.mp hr
    by_cases hs1 : ZFSet.pair (natZF k) oneZF ∈ s
    · refine ⟨ZFSet.pair s (ZFSet.pair p h), (hDD_spec _).mpr ⟨hr, ?_⟩, hPreR.refl _ hr⟩
      have hsM := hM0_sub_W (hC_at_sub_em0 n s hs)
      have hpM := hM0_sub_W (hP_at_sub_em0 n p hp)
      have hhM := hM0_sub_W (hP_at_sub_em0 n h hh)
      have hphM := emW.pair_mem hpM hhM
      have hrM := emW.pair_mem hsM hphM
      dsimp only [fmDD]; simp only [FmOps.sat_ex]
      exact ⟨s, hsM, p, hpM, h, hhM, ZFSet.pair p h, hphM,
        by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hphM])]; rfl,
        by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hrM])]; rfl,
        (FmOps.sat_or _ _ _ _).mpr (Or.inl (by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, hsM])]; exact hs1))⟩
    · -- First pad `(s, p, h)` to `n1 := max n (k + 1)` with `∅` so `pair (natZF k) ∅ ∈ s1`!
      let n1 := max n (k + 1)
      obtain ⟨hs1_c, hss1, hs1_pad⟩ := hpadC (le_max_left n (k + 1)) hs (mem_twoZF.mpr (Or.inl rfl))
      let s1 := padC s n n1 ∅
      let p1 := padP p n n1
      let h1 := padP h n n1
      have hp1 := (hpadP (le_max_left n (k + 1)) hp).1
      have hlp1 := (hpadP (le_max_left n (k + 1)) hp).2
      have hh1 := (hpadP (le_max_left n (k + 1)) hh).1
      have hlh1 := (hpadP (le_max_left n (k + 1)) hh).2
      have hk1 : k < n1 := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right n (k + 1))
      have hs1_0 : ZFSet.pair (natZF k) ∅ ∈ s1 := by
        by_cases hkn : k < n
        · obtain ⟨bit, hbit, _⟩ := ((hmem_C_at n s).mp hs).2 (natZF k) (natZF_mem_natZF.mpr hkn)
          rcases mem_twoZF.mp (ZFSet.pair_mem_prod.mp (((hmem_C_at n s).mp hs).1 hbit)).2 with rfl | rfl
          · exact hss1 hbit
          · exact (hs1 hbit).elim
        · exact hs1_pad k (Nat.le_of_not_lt hkn) hk1
      obtain ⟨zp, hzp, _⟩ := ((hmem_P_at n1 p1).mp hp1).1.2 (natZF k) (natZF_mem_natZF.mpr hk1)
      obtain ⟨u0, hu0Q, u1, hu1Q, rfl⟩ := ZFSet.mem_prod.mp (((hmem_P_at n1 p1).mp hp1).2 ⟨k, hk1⟩ zp hzp)
      obtain ⟨c0, hc0Q, c1, hc1Q, hc0u1, hc1u1, hincomp⟩ := hQ_atomless k u1 hu1Q
      have hc0M0 := em0.zfc.trans _ (hQ_mem k) c0 hc0Q
      have hc0M := hM0_sub_W hc0M0
      have hck0M := emW.check_mem emW.empty_mem hc0M
      have hc0_bigQ : c0 ∈ bigQ := ZFSet.mem_iUnion.mpr ⟨k, hc0Q⟩
      -- Helper: unselected component of `p1` at any index `j`, overridden at `k` to `v_k`!
      let mkOv (v_k : ZFSet.{u}) (j : ℕ) : ZFSet.{u} :=
        (open Classical in
        if j = k then v_k
        else if hj : j < n1 then
          let za := Classical.choose (((hmem_P_at n1 p1).mp hp1).1.2 (natZF j) (natZF_mem_natZF.mpr hj))
          have hza := (Classical.choose_spec (((hmem_P_at n1 p1).mp hp1).1.2 (natZF j) (natZF_mem_natZF.mpr hj))).1
          have hpr := ZFSet.mem_prod.mp (((hmem_P_at n1 p1).mp hp1).2 ⟨j, hj⟩ za hza)
          if ZFSet.pair (natZF j) oneZF ∈ s1 then Classical.choose hpr else Classical.choose (Classical.choose_spec hpr).2
        else oneQ j)
      have hmkOv_spec : ∀ v_k, v_k ∈ Q k → leE v_k u1 →
          (∀ {N} (j : Fin N), mkOv v_k j.1 ∈ Q j.1) ∧
          (∀ j : Fin n1, ∀ a0 a1, ZFSet.pair (natZF j.1) (ZFSet.pair a0 a1) ∈ p1 →
            (ZFSet.pair (natZF j.1) ∅ ∈ s1 → leE (mkOv v_k j.1) a1) ∧
            (ZFSet.pair (natZF j.1) oneZF ∈ s1 → leE (mkOv v_k j.1) a0)) ∧
          mkOv v_k k = v_k := by
        intro v_k hvkQ hvk_le
        refine ⟨fun j => by
          dsimp only [mkOv]; split_ifs with hjk hj hbit
          · exact hjk ▸ hvkQ
          · exact (Classical.choose_spec (ZFSet.mem_prod.mp (((hmem_P_at n1 p1).mp hp1).2 ⟨j.1, hj⟩ _ (Classical.choose_spec (((hmem_P_at n1 p1).mp hp1).1.2 (natZF j.1) (natZF_mem_natZF.mpr hj))).1))).1
          · exact (Classical.choose_spec (Classical.choose_spec (ZFSet.mem_prod.mp (((hmem_P_at n1 p1).mp hp1).2 ⟨j.1, hj⟩ _ (Classical.choose_spec (((hmem_P_at n1 p1).mp hp1).1.2 (natZF j.1) (natZF_mem_natZF.mpr hj))).1))).2).1
          · exact honeQ_mem j.1,
          fun j a0 a1 hpa => by
            by_cases hjk : j.1 = k
            · have hpa' : ZFSet.pair (natZF k) (ZFSet.pair a0 a1) ∈ p1 := hjk ▸ hpa
              obtain ⟨z0, _, hzu⟩ := ((hmem_P_at n1 p1).mp hp1).1.2 (natZF k) (natZF_mem_natZF.mpr hk1)
              obtain ⟨_, rfl⟩ := ZFSet.pair_inj.mp ((hzu _ hpa').trans (hzu _ hzp).symm)
              refine ⟨fun _ => by dsimp only [mkOv]; rw [if_pos hjk]; exact hvk_le, fun h1s => ?_⟩
              obtain ⟨b, _, hbu⟩ := ((hmem_C_at n1 s1).mp hs1_c).2 (natZF k) (natZF_mem_natZF.mpr hk1)
              exact (zero_ne_oneZF ((hbu ∅ hs1_0).trans (hbu oneZF (hjk ▸ h1s)).symm)).elim
            · have hza := Classical.choose_spec (((hmem_P_at n1 p1).mp hp1).1.2 (natZF j.1) (natZF_mem_natZF.mpr j.2))
              have hpr := ZFSet.mem_prod.mp (((hmem_P_at n1 p1).mp hp1).2 j _ hza.1)
              have hsp1 := Classical.choose_spec hpr; have hsp2 := Classical.choose_spec hsp1.2
              obtain ⟨e0, e1⟩ := ZFSet.pair_inj.mp (hsp2.2.symm.trans (hza.2 _ hpa).symm)
              refine ⟨fun hs0 => ?_, fun hs1' => ?_⟩
              · have hnot1 : ZFSet.pair (natZF j.1) oneZF ∉ s1 := fun h1s => by
                  obtain ⟨b, _, hbu⟩ := ((hmem_C_at n1 s1).mp hs1_c).2 (natZF j.1) (natZF_mem_natZF.mpr j.2)
                  exact zero_ne_oneZF ((hbu ∅ hs0).trans (hbu oneZF h1s).symm)
                dsimp only [mkOv]; rw [if_neg hjk, dif_pos j.2, if_neg hnot1, e1]; exact leE_refl a1
              · dsimp only [mkOv]; rw [if_neg hjk, dif_pos j.2, if_pos hs1', e0]; exact leE_refl a0,
          by dsimp only [mkOv]; rw [if_pos rfl]⟩
      by_cases hex : ∃ q' ∈ P_poset, leP q' (swapP s1 p1 h1) ∧ forcesMemSet P_poset leP_set q' (check ∅ c0) τ
      · obtain ⟨q', hq'P, hle_q', hfq'⟩ := hex
        obtain ⟨n2, hq'n2⟩ := ZFSet.mem_iUnion.mp hq'P
        have hn12 : n1 ≤ n2 := hP_at_len_le hq'n2 (hswapP_props hs1_c hp1 hh1).1 hle_q'
        obtain ⟨hs2, hs1s2, _⟩ := hpadC hn12 hs1_c (mem_twoZF.mpr (Or.inl rfl))
        let s2 := padC s1 n1 n2 ∅
        obtain ⟨hQ_ov, hle_ov, hov_k⟩ := hmkOv_spec c1 hc1Q hc1u1
        obtain ⟨p2, h2, hp2n2, hh2n2, hlp2, hlh2, hsw2, hp2_ov⟩ :=
          hlift_swap hs1_c hp1 hh1 hq'n2 hle_q' s2 hs2 hs1s2 (mkOv c1) hQ_ov hle_ov
        let r2 := ZFSet.pair s2 (ZFSet.pair p2 h2)
        have hr2R : r2 ∈ R_poset := hmem_R_poset.mpr ⟨n2, s2, p2, h2, hs2, hp2n2, hh2n2, rfl⟩
        have hlp2_p : leP p2 p := fun j a0 a1 ha =>
          let ⟨b0, b1, hb, h1', h2'⟩ := hlp1 j a0 a1 ha; let ⟨d0, d1, hd, h3', h4'⟩ := hlp2 j b0 b1 hb
          ⟨d0, d1, hd, leE_trans h3' h1', leE_trans h4' h2'⟩
        have hlh2_h : leP h2 h := fun j a0 a1 ha =>
          let ⟨b0, b1, hb, h1', h2'⟩ := hlh1 j a0 a1 ha; let ⟨d0, d1, hd, h3', h4'⟩ := hlh2 j b0 b1 hb
          ⟨d0, d1, hd, leE_trans h3' h1', leE_trans h4' h2'⟩
        refine ⟨r2, (hDD_spec r2).mpr ⟨hr2R, ?_⟩, hmem_leR_set.mpr ⟨hr2R, hr, hss1.trans hs1s2, hlp2_p, hlh2_h⟩⟩
        have hs2M := hM0_sub_W (hC_at_sub_em0 n2 s2 hs2)
        have hp2M := hM0_sub_W (hP_at_sub_em0 n2 p2 hp2n2)
        have hh2M := hM0_sub_W (hP_at_sub_em0 n2 h2 hh2n2)
        have hq'M := hM0_sub_W (hP_at_sub_em0 n2 q' hq'n2)
        have hph2M := emW.pair_mem hp2M hh2M
        have hr2M := emW.pair_mem hs2M hph2M
        have hk2 : k < n2 := lt_of_lt_of_le hk1 hn12
        obtain ⟨zp2, hzp2, _⟩ := ((hmem_P_at n2 p2).mp hp2n2).1.2 (natZF k) (natZF_mem_natZF.mpr hk2)
        obtain ⟨x0, hx0Q, x1, hx1Q, rfl⟩ := ZFSet.mem_prod.mp (((hmem_P_at n2 p2).mp hp2n2).2 ⟨k, hk2⟩ zp2 hzp2)
        have hx1_eq : x1 = c1 := ((hp2_ov ⟨k, hk2⟩ x0 x1 hzp2).1 (hs1s2 hs1_0)).trans hov_k
        subst x1
        have hx0M := hM0_sub_W (em0.zfc.trans _ (hQ_mem k) x0 hx0Q)
        have hc1M := hM0_sub_W (em0.zfc.trans _ (hQ_mem k) c1 hc1Q)
        have hpaM := emW.pair_mem hx0M hc1M
        have hp2ω : ∀ x v, ZFSet.pair x v ∈ p2 → x ∈ omegaZF := fun x v hxv => by
          obtain ⟨y0, hy0, _, h1'⟩ := ((hmem_P_at n2 p2).mp hp2n2).1.1 _ hxv; obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h1'
          obtain ⟨j, _, rfl⟩ := mem_natZF_iff.mp hy0; exact natZF_mem_omega j
        dsimp only [fmDD]; simp only [FmOps.sat_ex]
        refine ⟨s2, hs2M, p2, hp2M, h2, hh2M, ZFSet.pair p2 h2, hph2M,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hph2M)]; rfl,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hr2M)]; rfl,
          (FmOps.sat_or _ _ _ _).mpr (Or.inr ?_)⟩
        simp only [FmOps.sat_ex]
        refine ⟨q', hq'M, ZFSet.pair x0 c1, hpaM, x0, hx0M, c1, hc1M, c0, hc0M, check ∅ c0, hck0M,
          hq'P, ?_,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hpaM])]; rfl,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, hp2M])]; exact hzp2,
          hc0Q,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, wD, hckQW])]; exact ZFSet.mem_range.mpr ⟨⟨c0, hc0_bigQ⟩, rfl⟩,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, hs2M])]; exact hs1s2 hs1_0,
          (FmOps.sat_or _ _ _ _).mpr (Or.inr ⟨?_, ?_⟩)⟩
        · rw [FmOps.sat_rename]
          have hc : (cons (check ∅ c0) (cons c0 (cons c1 (cons x0 (cons (ZFSet.pair x0 c1) (cons q' (cons (ZFSet.pair p2 h2) (cons h2 (cons p2 (cons s2 (cons r2 wD)))))))))) ∘
              fun j => match j with | 0 => 5 | 1 => 9 | 2 => 8 | 3 => 7 | 4 => 17 | _ => 18) =
              (fun j => match j with | 0 => q' | 1 => s2 | 2 => p2 | 3 => h2 | 4 => ∅ | _ => oneZF) := by
            funext j; cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j <;> rfl
          rw [hc, sat_fmIsSwap emW hq'M hs2M hp2M hh2M hp2ω]; exact hsw2.symm
        · rw [FmOps.sat_ball emW.zfc.trans (by simp [cons, wD, hM0_sub_W (hQ_mem k)])]
          intro r' hr'Q
          have hr'M := emW.zfc.trans _ (hM0_sub_W (hQ_mem k)) r' hr'Q
          change ¬ (_ ∧ _)
          rintro ⟨hr'c1, hr'c0⟩
          rw [FmOps.inst2, FmOps.sat_rename] at hr'c1 hr'c0
          have hc1' : (cons r' (cons (check ∅ c0) (cons c0 (cons c1 (cons x0 (cons (ZFSet.pair x0 c1) (cons q' (cons (ZFSet.pair p2 h2) (cons h2 (cons p2 (cons s2 (cons r2 wD))))))))))) ∘
              fun j => match j with | 0 => 0 | _ => 3) = (fun j => match j with | 0 => r' | _ => c1) := by funext j; cases j <;> rfl
          have hc0' : (cons r' (cons (check ∅ c0) (cons c0 (cons c1 (cons x0 (cons (ZFSet.pair x0 c1) (cons q' (cons (ZFSet.pair p2 h2) (cons h2 (cons p2 (cons s2 (cons r2 wD))))))))))) ∘
              fun j => match j with | 0 => 0 | _ => 2) = (fun j => match j with | 0 => r' | _ => c0) := by funext j; cases j <;> rfl
          rw [hc1', sat_fmLeERaw emW.zfc.trans hr'M hc1M] at hr'c1
          rw [hc0', sat_fmLeERaw emW.zfc.trans hr'M hc0M] at hr'c0
          exact hincomp r' hr'Q ⟨hr'c0, hr'c1⟩
        · rw [FmOps.inst5, FmOps.sat_rename]
          have hc : (cons (check ∅ c0) (cons c0 (cons c1 (cons x0 (cons (ZFSet.pair x0 c1) (cons q' (cons (ZFSet.pair p2 h2) (cons h2 (cons p2 (cons s2 (cons r2 wD)))))))))) ∘
              fun j => match j with | 0 => 5 | 1 => 0 | 2 => 11 | 3 => 12 | _ => 13) =
              cons q' (cons (check ∅ c0) (cons τ (fun j => match j with | 0 => P_poset | _ => leP_set))) := by
            funext j; cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j <;> rfl
          rw [hc, emW.sat_fmForcesMemSet hPW hlePW hPreP.le_sub hq'M hck0M hτW]
          exact ⟨hq'P, hfq'⟩
      · push Not at hex
        let q' := swapP s1 p1 h1
        have hq'n1 : q' ∈ P_at n1 := (hswapP_props hs1_c hp1 hh1).1
        have hq'P : q' ∈ P_poset := ZFSet.mem_iUnion.mpr ⟨n1, hq'n1⟩
        obtain ⟨hQ_ov, hle_ov, hov_k⟩ := hmkOv_spec c0 hc0Q hc0u1
        obtain ⟨p2, h2, hp2n1, hh2n1, hlp2, hlh2, hsw2, hp2_ov⟩ :=
          hlift_swap hs1_c hp1 hh1 hq'n1 (fun _ a0 a1 ha => ⟨a0, a1, ha, leE_refl _, leE_refl _⟩) s1 hs1_c subset_rfl (mkOv c0) hQ_ov hle_ov
        let r2 := ZFSet.pair s1 (ZFSet.pair p2 h2)
        have hr2R : r2 ∈ R_poset := hmem_R_poset.mpr ⟨n1, s1, p2, h2, hs1_c, hp2n1, hh2n1, rfl⟩
        have hlp2_p : leP p2 p := fun j a0 a1 ha =>
          let ⟨b0, b1, hb, h1', h2'⟩ := hlp1 j a0 a1 ha; let ⟨d0, d1, hd, h3', h4'⟩ := hlp2 j b0 b1 hb
          ⟨d0, d1, hd, leE_trans h3' h1', leE_trans h4' h2'⟩
        have hlh2_h : leP h2 h := fun j a0 a1 ha =>
          let ⟨b0, b1, hb, h1', h2'⟩ := hlh1 j a0 a1 ha; let ⟨d0, d1, hd, h3', h4'⟩ := hlh2 j b0 b1 hb
          ⟨d0, d1, hd, leE_trans h3' h1', leE_trans h4' h2'⟩
        refine ⟨r2, (hDD_spec r2).mpr ⟨hr2R, ?_⟩, hmem_leR_set.mpr ⟨hr2R, hr, hss1, hlp2_p, hlh2_h⟩⟩
        have hs1M := hM0_sub_W (hC_at_sub_em0 n1 s1 hs1_c)
        have hp2M := hM0_sub_W (hP_at_sub_em0 n1 p2 hp2n1)
        have hh2M := hM0_sub_W (hP_at_sub_em0 n1 h2 hh2n1)
        have hq'M := hM0_sub_W (hP_at_sub_em0 n1 q' hq'n1)
        have hph2M := emW.pair_mem hp2M hh2M
        have hr2M := emW.pair_mem hs1M hph2M
        obtain ⟨zp2, hzp2, _⟩ := ((hmem_P_at n1 p2).mp hp2n1).1.2 (natZF k) (natZF_mem_natZF.mpr hk1)
        obtain ⟨x0, hx0Q, x1, hx1Q, rfl⟩ := ZFSet.mem_prod.mp (((hmem_P_at n1 p2).mp hp2n1).2 ⟨k, hk1⟩ zp2 hzp2)
        have hx1_eq : x1 = c0 := ((hp2_ov ⟨k, hk1⟩ x0 x1 hzp2).1 hs1_0).trans hov_k
        subst x1
        have hx0M := hM0_sub_W (em0.zfc.trans _ (hQ_mem k) x0 hx0Q)
        have hpaM := emW.pair_mem hx0M hc0M
        have hp2ω : ∀ x v, ZFSet.pair x v ∈ p2 → x ∈ omegaZF := fun x v hxv => by
          obtain ⟨y0, hy0, _, h1'⟩ := ((hmem_P_at n1 p2).mp hp2n1).1.1 _ hxv; obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h1'
          obtain ⟨j, _, rfl⟩ := mem_natZF_iff.mp hy0; exact natZF_mem_omega j
        dsimp only [fmDD]; simp only [FmOps.sat_ex]
        refine ⟨s1, hs1M, p2, hp2M, h2, hh2M, ZFSet.pair p2 h2, hph2M,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hph2M)]; rfl,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by dsimp only [Function.comp, cons]; exact hr2M)]; rfl,
          (FmOps.sat_or _ _ _ _).mpr (Or.inr ?_)⟩
        simp only [FmOps.sat_ex]
        refine ⟨q', hq'M, ZFSet.pair x0 c0, hpaM, x0, hx0M, c0, hc0M, c0, hc0M, check ∅ c0, hck0M,
          hq'P, ?_,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hpaM])]; rfl,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, hp2M])]; exact hzp2,
          hc0Q,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, wD, hckQW])]; exact ZFSet.mem_range.mpr ⟨⟨c0, hc0_bigQ⟩, rfl⟩,
          by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, hs1M])]; exact hs1_0,
          (FmOps.sat_or _ _ _ _).mpr (Or.inl ⟨?_, ?_⟩)⟩
        · rw [FmOps.sat_rename]
          have hc : (cons (check ∅ c0) (cons c0 (cons c0 (cons x0 (cons (ZFSet.pair x0 c0) (cons q' (cons (ZFSet.pair p2 h2) (cons h2 (cons p2 (cons s1 (cons r2 wD)))))))))) ∘
              fun j => match j with | 0 => 5 | 1 => 9 | 2 => 8 | 3 => 7 | 4 => 17 | _ => 18) =
              (fun j => match j with | 0 => q' | 1 => s1 | 2 => p2 | 3 => h2 | 4 => ∅ | _ => oneZF) := by
            funext j; cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j <;> rfl
          rw [hc, sat_fmIsSwap emW hq'M hs1M hp2M hh2M hp2ω]; exact hsw2.symm
        · rw [FmOps.inst2, FmOps.sat_rename]
          have hc : (cons (check ∅ c0) (cons c0 (cons c0 (cons x0 (cons (ZFSet.pair x0 c0) (cons q' (cons (ZFSet.pair p2 h2) (cons h2 (cons p2 (cons s1 (cons r2 wD)))))))))) ∘
              fun j => match j with | 0 => 2 | _ => 1) = (fun j => match j with | 0 => c0 | _ => c0) := by funext j; cases j <;> rfl
          rw [hc, sat_fmLeERaw emW.zfc.trans hc0M hc0M]; exact leE_refl c0
        · rw [FmOps.sat_ball emW.zfc.trans (by simp [cons, wD, hPW])]
          intro q'' hq''P
          have hq''M := emW.zfc.trans P_poset hPW q'' hq''P
          rw [FmOps.sat_imp]
          intro hle_s hfm_s
          rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, wD, hlePW])] at hle_s
          rw [FmOps.inst5, FmOps.sat_rename] at hfm_s
          have hc : (cons q'' (cons (check ∅ c0) (cons c0 (cons c0 (cons x0 (cons (ZFSet.pair x0 c0) (cons q' (cons (ZFSet.pair p2 h2) (cons h2 (cons p2 (cons s1 (cons r2 wD))))))))))) ∘
              fun j => match j with | 0 => 0 | 1 => 1 | 2 => 12 | 3 => 13 | _ => 14) =
              cons q'' (cons (check ∅ c0) (cons τ (fun j => match j with | 0 => P_poset | _ => leP_set))) := by
            funext j; cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j <;> rfl
          rw [hc, emW.sat_fmForcesMemSet hPW hlePW hPreP.le_sub hq''M hck0M hτW] at hfm_s
          exact hex q'' hq''P (hmem_leP_set.mp hle_s).2.2 hfm_s.2
  obtain ⟨r, hrU, hrDD⟩ := hU.meets DD hDDM (fun z hz => (hDD_spec z).mp hz |>.1) hDD_dense
  obtain ⟨hrR, hsat⟩ := (hDD_spec r).mp hrDD
  obtain ⟨n, s, p, h, hs0, hp0, hh0, rfl⟩ := hmem_R_poset.mp hrR
  have hrM := hM0_sub_W (hR_sub_em0 _ hrR)
  dsimp only [fmDD] at hsat; simp only [FmOps.sat_ex] at hsat
  rcases hsat with ⟨s1, hsM, p1, hpM, h1, hhM, ph, hphM, hph, hr_eq, hor_top⟩
  rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hphM])] at hph
  rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hrM])] at hr_eq
  simp only [Function.comp, cons] at hph hr_eq
  subst hph; obtain ⟨rfl, e2⟩ := ZFSet.pair_inj.mp hr_eq; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2
  rw [FmOps.sat_or] at hor_top
  rcases hor_top with hs1_contra | hex_main
  · rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, hsM])] at hs1_contra
    exact Bool.false_ne_true.symm (((hI_iff k s p h hrU).1 hs1_contra).symm.trans hfalse)
  · simp only [FmOps.sat_ex] at hex_main
    rcases hex_main with ⟨q, hqM, pa, hpaM, a0, ha0M, a1, ha1M, c, hcM, ca, hcaM,
      hqP, hsw, hpa, hpk, hcQ, hca_app, hs0_k, hor⟩
    have hpω : ∀ x v, ZFSet.pair x v ∈ p → x ∈ omegaZF := fun x v hxv => by
      obtain ⟨y0, hy0, _, h1'⟩ := ((hmem_P_at n p).mp hp0).1.1 _ hxv; obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp h1'
      obtain ⟨j, _, rfl⟩ := mem_natZF_iff.mp hy0; exact natZF_mem_omega j
    rw [FmOps.sat_rename] at hsw
    have hcsw : (cons ca (cons c (cons a1 (cons a0 (cons pa (cons q (cons (ZFSet.pair p h) (cons h (cons p (cons s (cons (ZFSet.pair s (ZFSet.pair p h)) wD)))))))))) ∘
        fun j => match j with | 0 => 5 | 1 => 9 | 2 => 8 | 3 => 7 | 4 => 17 | _ => 18) =
        (fun j => match j with | 0 => q | 1 => s | 2 => p | 3 => h | 4 => ∅ | _ => oneZF) := by
      funext j; cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j <;> rfl
    rw [hcsw, sat_fmIsSwap emW hqM hsM hpM hhM hpω] at hsw
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmIsOPair emW.zfc.trans (by simp [Function.comp, cons, hpaM])] at hpa
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, hpM])] at hpk
    rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, wD, hckQW])] at hca_app
    simp only [Function.comp, cons] at hpa hpk hca_app
    subst hpa
    obtain ⟨⟨c', _⟩, hec⟩ := ZFSet.mem_range.mp hca_app
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hec
    have hpG1 : p ∈ G1 := ZFSet.mem_sep.mpr ⟨ZFSet.mem_iUnion.mpr ⟨n, hp0⟩, s, h, hrU⟩
    have hqG2 : q ∈ G2 := ZFSet.mem_sep.mpr ⟨hqP, s, p, h, hrU, hsw ▸ fun _ x0 x1 hx => ⟨x0, x1, hx, leE_refl _, leE_refl _⟩⟩
    rw [FmOps.sat_or] at hor
    rcases hor with ⟨ha1c, hball⟩ | ⟨hincomp_s, hfm⟩
    · rw [FmOps.inst2, FmOps.sat_rename] at ha1c
      have hcle : (cons (check ∅ c') (cons c' (cons a1 (cons a0 (cons (ZFSet.pair a0 a1) (cons q (cons (ZFSet.pair p h) (cons h (cons p (cons s (cons (ZFSet.pair s (ZFSet.pair p h)) wD)))))))))) ∘
          fun j => match j with | 0 => 2 | _ => 1) = (fun j => match j with | 0 => a1 | _ => c') := by funext j; cases j <;> rfl
      rw [hcle, sat_fmLeERaw emW.zfc.trans ha1M hcM] at ha1c
      have hc_in_r1 : c' ∈ val G2 τ := by
        rw [hτ_eq]; dsimp only [r1]; exact ZFSet.mem_sep.mpr ⟨hcQ, p, hpG1, a0, a1, hpk, ha1c⟩
      rw [← val_check hG2_gen.filter.one_mem c'] at hc_in_r1
      obtain ⟨q1, hq1G2, hfq1⟩ := (setForcing_atomic_truth emW hPW hlePW hPreP hG2_gen (check ∅ c', τ) hcaM hτW).1.mp hc_in_r1
      obtain ⟨q', hq'G2, hle1, hle2⟩ := hG2_gen.filter.compat q1 hq1G2 q hqG2
      have hq'P := hG2_gen.filter.sub hq'G2
      have hq'M := emW.zfc.trans P_poset hPW q' hq'P
      have hfq' := forcesMemSet_mono hPreP hq'P hle1 hfq1
      rw [FmOps.sat_ball emW.zfc.trans (by simp [cons, wD, hPW])] at hball
      have h1' := hball q' hq'P
      rw [FmOps.sat_imp] at h1'
      apply h1' (by rw [FmOps.inst3, FmOps.sat_rename, FmOps.sat_fmApp emW.zfc.trans (by simp [Function.comp, cons, wD, hlePW])]; exact hle2)
      rw [FmOps.inst5, FmOps.sat_rename]
      have hc : (cons q' (cons (check ∅ c') (cons c' (cons a1 (cons a0 (cons (ZFSet.pair a0 a1) (cons q (cons (ZFSet.pair p h) (cons h (cons p (cons s (cons (ZFSet.pair s (ZFSet.pair p h)) wD))))))))))) ∘
          fun j => match j with | 0 => 0 | 1 => 1 | 2 => 12 | 3 => 13 | _ => 14) =
          cons q' (cons (check ∅ c') (cons τ (fun j => match j with | 0 => P_poset | _ => leP_set))) := by
        funext j; cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j <;> rfl
      rw [hc, emW.sat_fmForcesMemSet hPW hlePW hPreP.le_sub hq'M hcaM hτW]
      exact ⟨hq'P, hfq'⟩
    · rw [FmOps.inst5, FmOps.sat_rename] at hfm
      have hc : (cons (check ∅ c') (cons c' (cons a1 (cons a0 (cons (ZFSet.pair a0 a1) (cons q (cons (ZFSet.pair p h) (cons h (cons p (cons s (cons (ZFSet.pair s (ZFSet.pair p h)) wD)))))))))) ∘
          fun j => match j with | 0 => 5 | 1 => 0 | 2 => 11 | 3 => 12 | _ => 13) =
          cons q (cons (check ∅ c') (cons τ (fun j => match j with | 0 => P_poset | _ => leP_set))) := by
        funext j; cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j <;> rfl
      rw [hc, emW.sat_fmForcesMemSet hPW hlePW hPreP.le_sub hqM hcaM hτW] at hfm
      have hc_in_val : val G2 (check ∅ c') ∈ val G2 τ :=
        (setForcing_atomic_truth emW hPW hlePW hPreP hG2_gen (check ∅ c', τ) hcaM hτW).1.mpr ⟨q, hqG2, hfm.2⟩
      rw [val_check hG2_gen.filter.one_mem, hτ_eq] at hc_in_val
      dsimp only [r1] at hc_in_val
      obtain ⟨_, p2, hp2G1, b0, b1, hp2k, hb1c⟩ := ZFSet.mem_sep.mp hc_in_val
      obtain ⟨p', hp'G1, hle1, hle2⟩ := hG1_gen.filter.compat p hpG1 p2 hp2G1
      obtain ⟨d0, d1, hd, _, hd1a1⟩ := (hmem_leP_set.mp hle1).2.2 k a0 a1 hpk
      obtain ⟨d0', d1', hd', _, hd1'b1⟩ := (hmem_leP_set.mp hle2).2.2 k b0 b1 hp2k
      obtain ⟨np', hp'n⟩ := ZFSet.mem_iUnion.mp (hG1_gen.filter.sub hp'G1)
      obtain ⟨x0, hx0, _, h1'⟩ := ((hmem_P_at np' p').mp hp'n).1.1 _ hd
      have hknp : k < np' := natZF_mem_natZF.mp ((ZFSet.pair_inj.mp h1').1 ▸ hx0)
      obtain ⟨z0, _, hzu⟩ := ((hmem_P_at np' p').mp hp'n).1.2 (natZF k) (natZF_mem_natZF.mpr hknp)
      obtain ⟨_, ed1⟩ := ZFSet.pair_inj.mp ((hzu _ hd).trans (hzu _ hd').symm)
      have hd1Q : d1 ∈ Q k := (ZFSet.pair_mem_prod.mp (((hmem_P_at np' p').mp hp'n).2 ⟨k, hknp⟩ _ hd)).2
      have hd1M := emW.zfc.trans _ (hM0_sub_W (hQ_mem k)) d1 hd1Q
      rw [FmOps.sat_ball emW.zfc.trans (by simp [cons, wD, hM0_sub_W (hQ_mem k)])] at hincomp_s
      have hcontra := hincomp_s d1 hd1Q
      apply hcontra
      refine ⟨?_, ?_⟩
      · rw [FmOps.inst2, FmOps.sat_rename]
        have hc1' : (cons d1 (cons (check ∅ c') (cons c' (cons a1 (cons a0 (cons (ZFSet.pair a0 a1) (cons q (cons (ZFSet.pair p h) (cons h (cons p (cons s (cons (ZFSet.pair s (ZFSet.pair p h)) wD))))))))))) ∘
            fun j => match j with | 0 => 0 | _ => 3) = (fun j => match j with | 0 => d1 | _ => a1) := by funext j; cases j <;> rfl
        rw [hc1', sat_fmLeERaw emW.zfc.trans hd1M ha1M]; exact hd1a1
      · rw [FmOps.inst2, FmOps.sat_rename]
        have hc0' : (cons d1 (cons (check ∅ c') (cons c' (cons a1 (cons a0 (cons (ZFSet.pair a0 a1) (cons q (cons (ZFSet.pair p h) (cons h (cons p (cons s (cons (ZFSet.pair s (ZFSet.pair p h)) wD))))))))))) ∘
            fun j => match j with | 0 => 0 | _ => 2) = (fun j => match j with | 0 => d1 | _ => c') := by funext j; cases j <;> rfl
        rw [hc0', sat_fmLeERaw emW.zfc.trans hd1M hcM]; exact leE_trans (ed1 ▸ hd1'b1) hb1c

end Counterexample

theorem exists_counterexample :
    ∃ (M N1 N2 : Set ZFSet.{u}) (a x I_set R1 : ZFSet.{u})
      (α : Ordinal.{u}) (e : ℕ ≃ {ξ : ZFSet.{u} // ξ ∈ α.toZFSet})
      (r1 : ℕ → ZFSet.{u}) (I_bool : ℕ → Bool),
      IsTransModelZFC M ∧ IsTransModelZFC N1 ∧ IsTransModelZFC N2 ∧
      a ∈ M ∧ x ⊆ a ∧ M ⊆ N1 ∧ M ⊆ N2 ∧ x ∈ N1 ∧ x ∈ N2 ∧
      (∀ m n : ℕ, ZFSet.pair (natZF m) (natZF n) ∈ x ↔ (e m).1 ∈ (e n).1) ∧
      R1 ∈ N1 ∧ I_set ∉ N1 ∧
      (∀ z, z ∈ I_set ↔ ∃ k : ℕ, z = natZF k ∧ I_bool k = true) ∧
      (∀ k : ℕ, ZFSet.pair (natZF k) (r1 k) ∈ R1 ∧ ∀ y, ZFSet.pair (natZF k) y ∈ R1 → y = r1 k) ∧
      (∀ k : ℕ, I_bool k = true → r1 k ∈ M ∧ (r1 k).rank < α) ∧
      (∀ k : ℕ, I_bool k = false → r1 k ∉ N2) := by
  open Counterexample in
  exact ⟨M, N1, N2, a, x, I_set, R1, α, e, r1, I_bool.{u},
    hM, hN1, hN2, haM, hxsub, hM_sub_N12.1, hM_sub_N12.2, hxN1, hxN2, hcode,
    hR1N1, hI_not_N1, hmem_I_set, hR1_spec, hr1_true, hr1_false⟩


end MO93067Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_93067.main) := by
  intro hmain
  obtain ⟨M, N1, N2, a, x, I_set, R1, α, e, r1, I_bool,
    hM, hN1, hN2, haM, hxsub, hMN1, hMN2, hxN1, hxN2, hcode,
    hR1N1, hI_not_N1, hmem_I_set, hR1_spec, hr1_true, hr1_false⟩ :=
    MO93067Disproof.exists_counterexample
  obtain ⟨N0, ⟨hN0, hMN0, hxN0⟩, hN0_least⟩ := hmain M hM a haM x hxsub
  have hN0_sub_N1 : N0 ⊆ N1 := hN0_least ⟨hN1, hMN1, hxN1⟩
  have hN0_sub_N2 : N0 ⊆ N2 := hN0_least ⟨hN2, hMN2, hxN2⟩
  have hαN0 : α.toZFSet ∈ N0 := MO93067Disproof.ord_mem_of_wellOrder_code hN0 hxN0 e hcode
  obtain ⟨A, hAN0, hA_spec⟩ := MO93067Disproof.vonNeumann_mem_of_ord_mem hN0 hαN0
  have hAN1 : A ∈ N1 := hN0_sub_N1 hAN0
  have hAN2 : A ∈ N2 := hN0_sub_N2 hAN0
  let φI : OMA.S_mo_93067.Fm :=
    MO93067Disproof.FmOps.ex (.and (MO93067Disproof.FmOps.inst3 2 1 0 MO93067Disproof.FmOps.fmApp) (.mem 0 3))
  obtain ⟨I', hI'N1, hI'_spec⟩ := hN1.separation φI (fun k => match k with | 0 => R1 | _ => A)
    (fun k => by cases k with | zero => exact hR1N1 | succ _ => exact hAN1)
    MO93067Disproof.omegaZF hN1.infinity
  have hI'_eq : I' = I_set := by
    ext z
    rw [hI'_spec z, hmem_I_set z]
    constructor
    · rintro ⟨hzω, hsat⟩
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hzω
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hb
      refine ⟨k, rfl, ?_⟩
      dsimp only [φI] at hsat
      rw [MO93067Disproof.FmOps.sat_ex] at hsat
      rcases hsat with ⟨r, _, hrR1, hrA⟩
      rw [MO93067Disproof.FmOps.inst3, MO93067Disproof.FmOps.sat_rename,
        MO93067Disproof.FmOps.sat_fmApp hN1.trans (by simp [Function.comp, OMA.S_mo_93067.cons, hR1N1])] at hrR1
      simp only [OMA.S_mo_93067.Sat, OMA.S_mo_93067.cons] at hrA
      have hreq : r = r1 k := (hR1_spec k).2 r hrR1
      subst hreq
      by_contra hfalse
      have hbf : I_bool k = false := Bool.eq_false_iff.mpr hfalse
      exact hr1_false k hbf (hN2.trans A hAN2 (r1 k) hrA)
    · rintro ⟨k, rfl, htrue⟩
      refine ⟨MO93067Disproof.natZF_mem_omega k, ?_⟩
      obtain ⟨hrM, hr_rank⟩ := hr1_true k htrue
      have hrA : r1 k ∈ A := hA_spec (r1 k) (hMN0 hrM) hr_rank
      dsimp only [φI]
      rw [MO93067Disproof.FmOps.sat_ex]
      exact ⟨r1 k, hMN1 hrM,
        by rw [MO93067Disproof.FmOps.inst3, MO93067Disproof.FmOps.sat_rename,
          MO93067Disproof.FmOps.sat_fmApp hN1.trans (by simp [Function.comp, OMA.S_mo_93067.cons, hR1N1])]
           exact (hR1_spec k).1,
        hrA⟩
  exact hI_not_N1 (hI'_eq ▸ hI'N1)
