import OMAReductions.R_mo_278287_R1
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Nat.Find

-- Reduction mo-278287.R1.H1.R1 of step mo-278287.R1.H1
-- Credit: @qixingyiguan

namespace OMA.R_mo_278287_R1_H1_R1
open OMA.S_mo_278287

/-- Composition for the given single-cut models. -/
def H1 : Prop :=
  ∀ {a b c : ℕ} (A : SimpleGraph (Fin a)) (B : SimpleGraph (Fin b))
    (C : SimpleGraph (Fin c)), IsOddMinor A B → IsOddMinor B C → IsOddMinor A C

/-- Only sequences with strictly increasing vertex counts need be tested. -/
def H2 : Prop :=
  ∀ f : ℕ → ((n : ℕ) × SimpleGraph (Fin n)), StrictMono (fun i => (f i).1) →
    ∃ i j, i < j ∧ IsOddMinor (f i).2 (f j).2

theorem main : H1 → H2 → OMA.R_mo_278287_R1.H1 := by
  classical
  intro trans good F _
  let X := (n : ℕ) × SimpleGraph (Fin n)
  -- A graph in M is a smallest forbidden witness for some host.
  let M : Set X := {A | A ∈ F ∧ ∃ G : X, IsOddMinor A.2 G.2 ∧
      ∀ B ∈ F, IsOddMinor B.2 G.2 → A.1 ≤ B.1}
  have bounded : ∃ n : ℕ, ∀ A ∈ M, A.1 ≤ n := by
    by_contra hn
    have more : ∀ n : ℕ, ∃ A ∈ M, n < A.1 := by
      intro n
      by_contra h
      exact hn ⟨n, fun A ha => le_of_not_gt fun hl => h ⟨A, ha, hl⟩⟩
    let pick (n : ℕ) := Classical.choose (more n)
    have hp (n : ℕ) : pick n ∈ M ∧ n < (pick n).1 := Classical.choose_spec (more n)
    let f : ℕ → X := Nat.rec (motive := fun _ => X) (pick 0) (fun _ A => pick A.1)
    have fm (n : ℕ) : f n ∈ M := by
      cases n with
      | zero => exact (hp 0).1
      | succ k => exact (hp (f k).1).1
    have mono : StrictMono (fun i => (f i).1) :=
      strictMono_nat_of_lt_succ fun k => (hp (f k).1).2
    obtain ⟨i, j, hij, h⟩ := good f mono
    obtain ⟨_, G, hj, hm⟩ := fm j
    exact (not_lt_of_ge (hm (f i) (fm i).1 (trans _ _ _ h hj))) (mono hij)
  obtain ⟨n, hn⟩ := bounded
  have fin : M.Finite := by
    let L (k : ℕ) : Set X := Set.range (fun G : SimpleGraph (Fin k) => (⟨k, G⟩ : X))
    have hL : (⋃ k ∈ {k : ℕ | k ≤ n}, L k).Finite :=
      (Set.finite_le_nat n).biUnion fun k _ => Set.finite_range _
    exact hL.subset fun A ha =>
      Set.mem_iUnion.mpr ⟨A.1, Set.mem_iUnion.mpr ⟨hn A ha, A.2, rfl⟩⟩
  refine ⟨fin.toFinset, fun A ha => ((fin.mem_toFinset.mp ha) : A ∈ M).1, ?_⟩
  intro m G
  constructor
  · exact fun h A ha => h A ((fin.mem_toFinset.mp ha) : A ∈ M).1
  · intro h A ha hit
    have ex : ∃ k : ℕ, ∃ B ∈ F, B.1 = k ∧ IsOddMinor B.2 G :=
      ⟨A.1, A, ha, rfl, hit⟩
    obtain ⟨B, hb, he, hh⟩ := Nat.find_spec ex
    apply h B _ hh
    apply fin.mem_toFinset.mpr
    refine ⟨hb, ⟨m, G⟩, hh, ?_⟩
    intro C hc hcG
    rw [he]
    exact Nat.find_min' ex ⟨C, hc, rfl, hcG⟩

end OMA.R_mo_278287_R1_H1_R1
