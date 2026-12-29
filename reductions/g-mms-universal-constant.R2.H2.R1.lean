import OMAReductions.R_g_mms_universal_constant_R2
import Mathlib

namespace OMA.R_g_mms_universal_constant_R2_H2_R1
open Finset
lemma rankedMoves (n m : ℕ) (w : Fin n → Fin m → ℝ) (A : Finset (Fin n))
    (U : Finset (Fin m)) :
    ∃ acts : Fin n → List ℕ → Prop, ∀ a r,
    acts a r ↔
      let xs := U.sort (· ≤ ·)
      let k := A.toList.length
      let ok := fun (i : Fin n) (p : List ℕ) => 7/9 ≤ ∑ g ∈ (p.filterMap (fun j => xs[j]?)).toFinset, w i g
      let F := fun p => ∃ i ∈ A.toList, ok i p
      let p := [0,k]
      let q := [0,k,2*k]
      let b := fun t => q ++ (List.range t).map (fun j => 3*k+j)
      let t := fun h => [0,h,max (h+1) (2*k)]
      let x := [0]
      let y := [k-1,k]
      let z := [2*k-2,2*k-1,2*k]
      let u := [3*k-3,3*k-2,3*k-1,3*k]
      a ∈ A.toList ∧ ok a r ∧
        ((F p ∧ (r = x ∨ (¬F x ∧ r = y) ∨ (¬F x ∧ ¬F y ∧ r = z))) ∨
        (F p ∧ ¬F x ∧ ¬F y ∧ ¬F z ∧ ∃ h, k ≤ h ∧ r = [0,h] ∧ ∀ j, h < j → ¬F [0,j]) ∨
        (¬F p ∧ F q ∧ r = z) ∨
        (¬F p ∧ F q ∧ ¬F z ∧ ∃ h, k ≤ h ∧ r = t h ∧ ∀ j, h < j → ¬F (t j)) ∨
        (¬F p ∧ ¬F q ∧ r = u) ∨
        (¬F p ∧ ¬F q ∧ ¬F u ∧ ∃ h, h ≤ xs.length-3*k ∧ r = b h ∧ ∀ j, j < h → ¬F (b j))) := by
  refine' ⟨_, fun a r => Iff.rfl⟩
open scoped Classical
open Finset
set_option maxHeartbeats 2400000 in
lemma physicalClasses {Id C : Type} [LinearOrder Id] [DecidableEq C]
    (eps : ℝ) (v : Id → ℝ) (containers : Finset C) (live : Finset Id)
    (location : Id → Option C) (fluid : C → ℝ) (deficits : C → List ℝ) :
    ∃ P : ℕ → ℕ → ℝ → Prop, ∀ j k γ, P j k γ ↔
  let precedes (a b : Id) := v b < v a ∨ (v a = v b ∧ a ≤ b)
  let ids := live.toList.insertionSort precedes
  let rankValue (r : ℕ) := ((ids[r]?).map v).getD 0
  let peb (e : Id) := (2/9:ℝ) ≤ v e
  let frozen (e : Id) := (4/27:ℝ) ≤ v e ∧ v e < 2/9
  let solids (c : C) := live.filter (fun e => location e = some c)
  let registry := live.filter (fun e => location e = none)
  let containerValue (c : C) := fluid c + ∑ e ∈ solids c, v e
  let livePebbles := live.filter peb
  let liveIce := live.filter frozen
  let ice (c : C) := (solids c).filter frozen
  let pebbles (c : C) := (solids c).filter peb
  let pebbleCount (c : C) := (pebbles c).card
  let Clean := ∀ c ∈ containers, 1 ≤ containerValue c
  let PebblesSolid := ∀ e ∈ live, peb e → ∃ c, location e = some c
  let IceSolid := ∀ e ∈ live, frozen e → ∃ c, location e = some c
  let TrueWaterFluid := ∀ e ∈ live, v e < 4/27 → location e = none
  let PebbleRepresentation := ∀ e ∈ live, (∃ c, location e = some c) ↔ peb e
  let waterLevel := (insert eps ((live.filter fun e => ¬ peb e).image v)).max' (Finset.insert_nonempty _ _)
  let water (c : C) := fluid c + ∑ e ∈ (solids c).filter (fun e => ¬peb e), v e
  let allSolid := ∀ e ∈ live, e ∈ live ∧ ∃ c, location e = some c
  let actualDeficit (x : ℝ) := max 0 (1-x)
  let HasActualDeficits := ∀ c ∈ containers, (∀ δ ∈ deficits c, 0 < δ) ∧
    (deficits c).sum = actualDeficit (containerValue c)
  let HasDeficit := ∃ c ∈ containers, containerValue c < 1
  let IsMinimumPebble (q : Id) := q ∈ livePebbles ∧ ∀ e ∈ livePebbles, v q ≤ v e
  let HasProtectedSplit (c : C) (τ : ℝ) :=
    ∃ (s : Finset Id) (x y : ℝ), s ⊆ solids c ∧ 0 ≤ x ∧ 0 ≤ y ∧ x+y = fluid c ∧
      τ ≤ x + ∑ e ∈ s, v e ∧ τ ≤ y + ∑ e ∈ solids c \ s, v e ∧
      ∀ a, (a ∈ solids c ∧ peb a ∧ ∀ e ∈ solids c, peb e → precedes a e) →
        a ∈ s ∧ ∀ e ∈ solids c, peb e → e ≠ a → e ∉ s
  let stageTwoTau (g : ℝ) := min (13/27) (g+2/9)
  let stageTwoBeta (g : ℝ) := 1/2-stageTwoTau g
  let StageTwoFrontier (l : ℕ) (g : ℝ) := ∀ r, l ≤ r → g < rankValue r → 5/18 < rankValue r
  let MaterialWellFormed  :=
    (∀ e ∈ live, 0 ≤ v e) ∧
    (∀ e ∈ live, ∀ c, location e = some c → c ∈ containers) ∧
    (∀ c ∈ containers, 0 ≤ fluid c) ∧
    ((∑ c ∈ containers, fluid c) = ∑ e ∈ registry, v e)
  let RegularCore  :=
    (∀ c ∈ containers, 2 ≤ pebbleCount c) ∧
    (PebbleRepresentation)
  let SmallWater  :=
    (RegularCore) ∧
    (waterLevel < 1/9) ∧
    (∀ c ∈ containers, containerValue c < 1 → HasProtectedSplit c (4/9)) ∧
    (∀ c ∈ containers, containerValue c < 1 → pebbleCount c + (deficits c).length ≤ 4) ∧
    (∀ c ∈ containers, ∀ a ∈ deficits c, a < (2/27 : ℝ))
  let MediumWater  :=
    (RegularCore) ∧
    (waterLevel < 4/27) ∧
    (∀ c ∈ containers, containerValue c < 1 → pebbleCount c = 2 ∨ pebbleCount c = 3) ∧
    (∀ c ∈ containers, containerValue c < 1 → HasProtectedSplit c (4/9)) ∧
    (∀ c ∈ containers, containerValue c < 1 → (deficits c).length ≤ 2) ∧
    (∀ c ∈ containers, containerValue c < 1 → (25/27 : ℝ) < containerValue c)
  let CleanFluid  :=
    (RegularCore) ∧
    (Clean) ∧
    (waterLevel < 2/9)
  let PreCritical (k : ℕ) :=
    (3*k ≤ (livePebbles).card) ∧
    (∀ c ∈ containers, 2 ≤ pebbleCount c) ∧
    ((liveIce).Nonempty) ∧
    (PebblesSolid) ∧
    (IceSolid) ∧
    (∀ c ∈ containers, (ice c).card ≤ 1) ∧
    (∀ c ∈ containers, containerValue c < 1 → pebbleCount c = 3) ∧
    (∀ c ∈ containers, containerValue c < 1 → HasProtectedSplit c (4/9)) ∧
    (∀ c ∈ containers, containerValue c < 1 → (deficits c).length ≤ 2) ∧
    (∀ c ∈ containers, containerValue c < 1 → (25/27 : ℝ) < containerValue c)
  let Critical (k : ℕ) :=
    (PreCritical k) ∧
    (rankValue 0 < (1/3 : ℝ)) ∧
    (∀ c ∈ containers, (ice c).Nonempty → pebbleCount c = 3)
  let InitialAccounting (k : ℕ) :=
    (allSolid) ∧
    (HasActualDeficits) ∧
    (∀ c ∈ containers, containerValue c < 1 → ((deficits c).length : ℝ) * (2/9 + waterLevel) < water c) ∧
    (∀ c ∈ containers, containerValue c < 1 → pebbleCount c + (deficits c).length ≤ 4) ∧
    (HasDeficit → k ≤ (livePebbles).card) ∧
    (HasDeficit → ∃ q, IsMinimumPebble q ∧ ∀ c ∈ containers, ∀ δ ∈ deficits c, δ < v q - (2/9 + waterLevel)) ∧
    (∀ c ∈ containers, ∀ δ ∈ deficits c, δ < 1/6 - waterLevel)
  let StageTwoNumerical  :=
    (∀ c ∈ containers, 2 ≤ pebbleCount c) ∧
    (∀ c ∈ containers, containerValue c < 1 → pebbleCount c+(deficits c).length ≤ 4) ∧
    (∀ c ∈ containers, ∀ e ∈ deficits c, e < (2/27 : ℝ)) ∧
    (∀ c ∈ containers, pebbleCount c = 3 → actualDeficit (containerValue c) ≤ (1/18 : ℝ))
  let StageTwoCriticalCore (k : ℕ) (γ : ℝ) :=
    ((2/9 : ℝ) ≤ γ) ∧
    (3*k ≤ (livePebbles).card) ∧
    (∀ c ∈ containers, 2 ≤ pebbleCount c) ∧
    (PebblesSolid) ∧
    (IceSolid) ∧
    (TrueWaterFluid) ∧
    (∀ c ∈ containers, (ice c).card ≤ 1) ∧
    (∀ c ∈ containers, pebbleCount c = 2 → ∀ e ∈ pebbles c, (ids).idxOf e < k) ∧
    (∀ c ∈ containers, pebbleCount c = 3 → ∃ e ∈ pebbles c, (ids).idxOf e < k) ∧
    (∀ c ∈ containers, pebbleCount c = 2 → 1 ≤ containerValue c) ∧
    (∀ c ∈ containers, 4 ≤ pebbleCount c → 1 ≤ containerValue c) ∧
    (∀ c ∈ containers, containerValue c < 1 → pebbleCount c = 3) ∧
    (∀ c ∈ containers, containerValue c < 1 → (deficits c).length = 1) ∧
    (∀ c ∈ containers, containerValue c < 1 → actualDeficit (containerValue c) ≤ min (stageTwoBeta γ) (1/27)) ∧
    (∀ c ∈ containers, containerValue c < 1 → HasProtectedSplit c (stageTwoTau γ)) ∧
    (rankValue 0 < 1-stageTwoTau γ) ∧
    (StageTwoFrontier k γ)
  let StageTwoD1 (k : ℕ) :=
    (PebbleRepresentation) ∧
    (2*k < (livePebbles).card) ∧
    (StageTwoNumerical) ∧
    (waterLevel < (1/27 : ℝ)) ∧
    (∀ c ∈ containers, containerValue c < 1 → HasProtectedSplit c (4/9)) ∧
    (rankValue 0 < (5/9 : ℝ))
  let StageTwoD2 (k : ℕ) (γ : ℝ) :=
    ((2/9 : ℝ) ≤ γ) ∧
    (PebbleRepresentation) ∧
    (2*k < (livePebbles).card) ∧
    (StageTwoNumerical) ∧
    (waterLevel < (4/27 : ℝ)) ∧
    (∀ c ∈ containers, containerValue c < 1 → HasProtectedSplit c (stageTwoTau γ)) ∧
    (rankValue 0 < 1-stageTwoTau γ) ∧
    (∀ c ∈ containers, pebbleCount c = 2 → actualDeficit (containerValue c) ≤ (1/18 : ℝ)) ∧
    (∀ c ∈ containers, pebbleCount c = 3 → actualDeficit (containerValue c) ≤ stageTwoBeta γ) ∧
    (StageTwoFrontier k γ)
  let StageTwoI (k : ℕ) (γ : ℝ) :=
    (StageTwoCriticalCore k γ) ∧
    ((liveIce).Nonempty)
  let StageTwoC (k : ℕ) :=
    (PebblesSolid) ∧
    (IceSolid) ∧
    (TrueWaterFluid) ∧
    (∀ c ∈ containers, 1 ≤ containerValue c) ∧
    (2*k < (livePebbles).card) ∧
    (rankValue 0 < (5/9 : ℝ)) ∧
    ((liveIce).Nonempty)
  let StageTwoF (k : ℕ) :=
    (PebbleRepresentation) ∧
    (∀ c ∈ containers, 1 ≤ containerValue c) ∧
    (2*k < (livePebbles).card) ∧
    (∀ c ∈ containers, 2 ≤ pebbleCount c) ∧
    (rankValue 0 < (13/27 : ℝ)) ∧
    (waterLevel < (2/9 : ℝ))
  let StageTwoPending (k : ℕ) :=
    (PebbleRepresentation) ∧
    (Clean) ∧
    (2*k < (livePebbles).card) ∧
    (∀ c ∈ containers, 2 ≤ pebbleCount c) ∧
    (rankValue 0 < (5/9 : ℝ)) ∧
    (waterLevel < (4/27 : ℝ))
  let StageTwoEqualityD1 (k : ℕ) :=
    ((livePebbles).card = 2*k) ∧
    (∀ c ∈ containers, pebbleCount c = 2) ∧
    (PebbleRepresentation) ∧
    (StageTwoNumerical) ∧
    (waterLevel < (1/27 : ℝ)) ∧
    (∀ c ∈ containers, containerValue c < 1 → HasProtectedSplit c (4/9)) ∧
    (rankValue 0 < (5/9 : ℝ))
  let StageTwoEqualityD2 (k : ℕ) (γ : ℝ) :=
    ((2/9 : ℝ) ≤ γ) ∧
    ((livePebbles).card = 2*k) ∧
    (∀ c ∈ containers, pebbleCount c = 2) ∧
    (PebbleRepresentation) ∧
    (StageTwoNumerical) ∧
    (waterLevel < (4/27 : ℝ)) ∧
    (∀ c ∈ containers, containerValue c < 1 → HasProtectedSplit c (stageTwoTau γ)) ∧
    (rankValue 0 < 1-stageTwoTau γ) ∧
    (∀ c ∈ containers, pebbleCount c = 2 → actualDeficit (containerValue c) ≤ (1/18 : ℝ)) ∧
    (∀ c ∈ containers, pebbleCount c = 3 → actualDeficit (containerValue c) ≤ stageTwoBeta γ)
  let StageTwoEqualityClean (k : ℕ) :=
    ((livePebbles).card = 2*k) ∧
    (∀ c ∈ containers, pebbleCount c = 2) ∧
    (PebbleRepresentation) ∧
    (Clean) ∧
    (rankValue 0 < (5/9 : ℝ)) ∧
    (waterLevel < (2/9 : ℝ))
  ((j = 0 ∧ (MaterialWellFormed ∧ HasActualDeficits)) ∨
   (j = 1 ∧ (InitialAccounting k)) ∨
   (j = 2 ∧ (StageTwoD1 k)) ∨
   (j = 3 ∧ (StageTwoD2 k γ)) ∨
   (j = 4 ∧ (StageTwoI k γ)) ∨
   (j = 5 ∧ (StageTwoC k)) ∨
   (j = 6 ∧ (StageTwoF k)) ∨
   (j = 7 ∧ (StageTwoPending k)) ∨
   (j = 8 ∧ (StageTwoEqualityD1 k)) ∨
   (j = 9 ∧ (StageTwoEqualityD2 k γ)) ∨
   (j = 10 ∧ (StageTwoEqualityClean k)) ∨
   (j = 11 ∧ (Critical k)) ∨
   (j = 12 ∧ (SmallWater)) ∨
   (j = 13 ∧ (MediumWater)) ∨
   (j = 14 ∧ (CleanFluid)) ∨
   (j = 15 ∧ (PreCritical k)) ∨
   (j = 16 ∧ (Clean)) ∨
   (j = 17 ∧ (PebblesSolid)) ∨
   (j = 18 ∧ (∀ c ∈ containers, 7/9 + waterLevel < containerValue c)) ∨
   (j = 19 ∧ (3*k ≤ livePebbles.card)) ∨
   (j = 20 ∧ (rankValue 0 < 1/3)) ∨
   (j = 21 ∧ (livePebbles.card ≤ 3*k)) ∨
   (j = 22 ∧ (rankValue 0 ≤ 1/3))) := by
  refine' ⟨_, fun j k γ => Iff.rfl⟩
open scoped Classical
lemma realizable {m : ℕ} (eps : ℝ) (C : Type) [DecidableEq C]
    (k : ℕ) (y : Fin m → ℝ) (U : Finset (Fin m)) :
    ∃ R : ((ℕ → ℕ → ℝ → Prop) → Prop) → Prop, ∀ Q, R Q ↔
      ∃ (Id : Type) (_ : LinearOrder Id) (v : Id → ℝ)
        (B : Finset C) (L : Finset Id) (o : Id → Option C) (f : C → ℝ) (d : C → List ℝ),
        let P := (physicalClasses eps v B L o f d).choose
        let ids := L.toList.insertionSort (fun a b => v b < v a ∨ v a = v b ∧ a ≤ b)
        P 0 k 0 ∧ B.card = k ∧
        (∀ r : ℕ, ((ids[r]?).map v).getD 0 ≤ (((U.sort (· ≤ ·))[r]?).map y).getD 0) ∧
        Q P := by
  refine' ⟨_, fun Q => Iff.rfl⟩
lemma denseProfiles {m : ℕ} (y : Fin m → ℝ) (U : Finset (Fin m)) :
    ∃ D : ℕ → Prop, ∀ k, D k ↔
      ∃ (Id : Type) (_ : LinearOrder Id) (v : Id → ℝ) (L S : Finset Id) (f : ℝ),
      let ids := L.toList.insertionSort (fun a b => v b < v a ∨ v a = v b ∧ a ≤ b)
      (S ⊆ L ∧ (∀ e ∈ L, 0 ≤ v e) ∧ f = ∑ e ∈ L \ S, v e) ∧
      ((∀ e ∈ L, 2/9 ≤ v e → e ∈ S) ∧ (∀ e ∈ L, v e < 4/27 → e ∉ S)) ∧
      (∀ r : ℕ, ((ids[r]?).map v).getD 0 ≤ (((U.sort (· ≤ ·))[r]?).map y).getD 0) ∧
      3*k ≤ (L.filter fun e => 2/9 ≤ v e).card ∧ 4*k ≤ (S.filter fun e => 0 < v e).card := by
  refine' ⟨_, fun k => Iff.rfl⟩
lemma canonicalProfiles {m : ℕ} (eps : ℝ) (y : Fin m → ℝ) (U : Finset (Fin m)) :
    ∃ K : ℕ → Prop, ∀ k, K k ↔
      ∃ (Id : Type) (_ : LinearOrder Id) (v : Id → ℝ) (B : Finset (Fin k))
        (L : Finset Id) (o : Id → Option (Fin k)) (f : Fin k → ℝ) (d : Fin k → List ℝ),
        let P := (physicalClasses eps v B L o f d).choose
        let ids := L.toList.insertionSort (fun a b => v b < v a ∨ v a = v b ∧ a ≤ b)
        P 0 k 0 ∧
        (∀ r : ℕ, ((ids[r]?).map v).getD 0 ≤ (((U.sort (· ≤ ·))[r]?).map y).getD 0) ∧
        B = Finset.univ ∧ 3*k ≤ L.card ∧ P 21 k 0 ∧ P 18 k 0 ∧
        ∀ r : Fin k, L.filter (fun g => o g = some r) =
          ([r.val,k+r.val,2*k+r.val].filterMap (fun j => ids[j]?)).toFinset := by
  refine' ⟨_, fun k => Iff.rfl⟩
lemma phases {m : ℕ} (eps : ℝ) (C : Type) [DecidableEq C] (k : ℕ)
    (y : Fin m → ℝ) (U : Finset (Fin m)) :
    ∃ Y : ℕ → Prop, ∀ j, Y j ↔
      let R := (realizable eps C k y U).choose
      let D := (denseProfiles y U).choose k
      let K := (canonicalProfiles eps y U).choose k
      let S := R (fun p => p 2 k 0 ∨ (∃ γ, p 3 k γ) ∨ (∃ γ, p 4 k γ) ∨ p 5 k 0 ∨
        p 6 k 0 ∨ p 7 k 0 ∨ p 8 k 0 ∨ (∃ γ, p 9 k γ) ∨ p 10 k 0)
      let F := R (fun p => p 11 k 0)
      let G := R (fun p => (p 12 k 0 ∨ p 13 k 0 ∨ p 14 k 0) ∧ p 19 k 0 ∧ p 20 k 0)
      (j=0 ∧ S) ∨ (j=1 ∧ K) ∨ (j=2 ∧ D) ∨ (j=3 ∧ F) ∨ (j=4 ∧ G) ∨
      (j=5 ∧ (S ∨ K ∨ D)) ∨ (j=6 ∧ (K ∨ D ∨ F ∨ G)) := by
  refine' ⟨_, fun j => Iff.rfl⟩
lemma phaseTests {n m : ℕ} (w : Fin n → Fin m → ℝ)
    (A : Finset (Fin n)) (U : Finset (Fin m)) :
    ∃ B : ℕ → Prop, ∀ j, B j ↔
      let L := U.sort (· ≤ ·)
      let k := A.card
      let F := fun (r : List ℕ) => ∃ a ∈ A.toList,
        7/9 ≤ ∑ g ∈ (r.filterMap fun h => L[h]?).toFinset, w a g
      (j=0 ∧ ¬(¬F [0,k] ∧ ¬F [0,k,2*k])) ∨
      (j=1 ∧ ∀ a ∈ A, ((L[0]?).map (w a)).getD 0 < 7/9) ∨ (j=2 ∧ F [0,k]) := by
  refine' ⟨_, fun j => Iff.rfl⟩

-- 首次装袋前的证书保持性，编号 5 允许第二阶段、规范形或稠密情形。
def H1 : Prop :=
  ∀ (n m : ℕ) (eps : ℝ), 0 < eps → eps < 1/27 →
  ∀ (w : Fin n → Fin m → ℝ), (∀ i, Antitone (w i)) → (∀ i g, 0 ≤ w i g) →
  ∀ (C : Type) [DecidableEq C] (A : Finset (Fin n)) (U : Finset (Fin m)) (i a : Fin n) (r : List ℕ), i ∈ A → a ≠ i →
  (rankedMoves n m w A U).choose a r →
  let k := A.card
  let L := U.sort (· ≤ ·)
  let V := U \ (r.filterMap (fun j => L[j]?)).toFinset
  let l := (A.erase a).card
  let X := (phases eps C k (w i) U).choose
  let Y := (phases eps C l (w i) V).choose
  (phaseTests w A U).choose 0 → (phaseTests w A U).choose 1 → X 5 → Y 5

-- 终局证书保持性，编号 6 允许规范形、稠密、临界或常规情形。
def H2 : Prop :=
  ∀ (n m : ℕ) (eps : ℝ), 0 < eps → eps < 1/27 →
  ∀ (w : Fin n → Fin m → ℝ), (∀ i, Antitone (w i)) → (∀ i g, 0 ≤ w i g) →
  ∀ (C : Type) [DecidableEq C] (A : Finset (Fin n)) (U : Finset (Fin m)) (i a : Fin n) (r : List ℕ), i ∈ A → a ≠ i →
  (rankedMoves n m w A U).choose a r →
  let k := A.card
  let L := U.sort (· ≤ ·)
  let V := U \ (r.filterMap (fun j => L[j]?)).toFinset
  let l := (A.erase a).card
  let X := (phases eps C k (w i) U).choose
  let Y := (phases eps C l (w i) V).choose
  X 6 → Y 6

-- 两类证书均能维持时，证明算法结束、截断估计及未排序实例的还原。
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (G : Type) [Fintype G],
  (∀ (m : ℕ) (eps : ℝ), 0 < eps → eps < 1/27 →
  ∀ (w : Fin n → Fin m → ℝ), (∀ i, Antitone (w i)) → (∀ i g, 0 ≤ w i g) →
  ∀ (C : Type) [DecidableEq C] (A : Finset (Fin n)) (U : Finset (Fin m)) (i a : Fin n) (r : List ℕ), i ∈ A → a ≠ i →
  (rankedMoves n m w A U).choose a r →
  let k := A.card
  let L := U.sort (· ≤ ·)
  let V := U \ (r.filterMap (fun j => L[j]?)).toFinset
  let l := (A.erase a).card
  let X := (phases eps C k (w i) U).choose
  let Y := (phases eps C l (w i) V).choose
  ((phaseTests w A U).choose 0 → (phaseTests w A U).choose 1 → X 5 → Y 5) ∧ (X 6 → Y 6)) →
  ∃ d : ℝ, 0 < d ∧ 6*d < 1 ∧
    ∀ w : Fin n → G → ℝ, (∀ i g, 0 ≤ w i g) →
    (∀ i, ∃ b : G → Fin n, ∀ k, 1 ≤ ∑ g, if b g = k then w i g else 0) →
    ∃ a : G → Fin n, ∀ i, 7/9 - 4*d ≤
      ∑ g, if a g = i then (if w i g ≤ d then 0 else w i g) else 0

theorem main : H1 → H2 → H3 → OMA.R_g_mms_universal_constant_R2.H2 := by
  intro hS hE h n hn G g
  exact h n hn G (fun m e he hs w ho hw C dc A U i a r hi ha hR =>
    ⟨hS n m e he hs w ho hw C A U i a r hi ha hR,hE n m e he hs w ho hw C A U i a r hi ha hR⟩)

end OMA.R_g_mms_universal_constant_R2_H2_R1
