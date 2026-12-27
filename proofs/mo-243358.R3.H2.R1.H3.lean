import OMAReductions.R_mo_243358_R3_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod

-- Step mo-243358.R3.H2.R1.H3, repacking problem by @qixingyiguan
-- Credit: @Falcury

namespace CornerPacking

open Finset

-- The largest-fiber argument also appears in my proof of the adjacent H2.
lemma popular {T : Type} [Fintype T] (f : T → Fin 2 × Fin 5) :
    ∃ S : Finset T, Fintype.card T ≤ 10 * S.card ∧ ∀ i j : ↥S, f i = f j := by
  obtain ⟨p, _, hp⟩ := univ.exists_max_image (fun j => #{u | f u = j}) univ_nonempty
  refine ⟨univ.filter (fun u => f u = p), ?_, fun i j =>
    (mem_filter.mp i.property).2.trans (mem_filter.mp j.property).2.symm⟩
  calc
    Fintype.card T = ∑ j : Fin 2 × Fin 5, #{u | f u = j} := by
      rw [sum_card_fiberwise_eq_card_filter]
      simp
    _ ≤ ∑ _ : Fin 2 × Fin 5, #{u | f u = p} := sum_le_sum hp
    _ = _ := by simp [Fintype.card_prod]

/-- Put rows, columns and auxiliary labels in three consecutive intervals. -/
lemma pack {n : ℕ} (hn : 30 ≤ n) {G : Type} (r s : G → ℕ) (z : G → Fin n)
    (hr : ∀ i, r i < (n+1)/2) (hs : ∀ i, s i < (n+4)/5)
    (hc : ∀ i j k, z i = z j → r i = r k → s j = s k → i = j ∧ i = k) :
    ∃ x y z d : G → Fin n,
      (∀ i j k, z i = z j → x i = x k → y j = y k → i = j ∧ i = k) ∧
      (∀ i j, x i ≠ y j) ∧ (∀ i j, d i ≠ y j) ∧ (∀ i j, x i ≠ d j) ∧
      (∀ i j, d i = d j ↔ y i = y j) := by
  refine ⟨fun i => ⟨r i, by have := hr i; omega⟩,
    fun i => ⟨(n+1)/2+s i, by have := hs i; omega⟩, z,
    fun i => ⟨(n+1)/2+(n+4)/5+s i, by have := hs i; omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k e u v
    exact hc i j k e (Fin.mk.inj u) (Nat.add_left_cancel (Fin.mk.inj v))
  · intro i j h
    have := Fin.mk.inj h
    have := hr i
    omega
  · intro i j h
    have := Fin.mk.inj h
    have := hs j
    omega
  · intro i j h
    have := Fin.mk.inj h
    have := hr i
    omega
  · intro i j
    simp only [Fin.mk.injEq, Nat.add_left_cancel_iff]

end CornerPacking

open CornerPacking

theorem OMA.solution : OMA.R_mo_243358_R3_H2_R1.H3 := by
  classical
  refine ⟨10, 30, by decide, ?_⟩
  intro n hn T inst a b c hc
  let f : T → Fin 2 × Fin 5 := fun i =>
    (⟨(a i).val % 2, by omega⟩, ⟨(b i).val % 5, by omega⟩)
  obtain ⟨S, hS, hres⟩ := popular f
  by_cases h : n ≤ S.card
  · refine ⟨↥S, inferInstance, ?_⟩
    obtain ⟨x, y, z, d, he⟩ := pack hn
      (fun i : ↥S => (a i).val / 2) (fun i => (b i).val / 5) (fun i => c i)
      (by intro i; omega) (by intro i; omega) (by
        intro i j k e u v
        have ha : (a i).val % 2 = (a k).val % 2 :=
          congrArg (fun p => p.1.val) (hres i k)
        have hb : (b j).val % 5 = (b k).val % 5 :=
          congrArg (fun p => p.2.val) (hres j k)
        obtain ⟨u', v'⟩ := hc i j k e (Fin.ext (by omega)) (Fin.ext (by omega))
        exact ⟨Subtype.ext u', Subtype.ext v'⟩)
    exact ⟨x, y, z, d, by simpa using h, by simpa using hS, he⟩
  · -- A two-column rectangle with all colors distinct.
    refine ⟨Fin n, inferInstance, ?_⟩
    obtain ⟨x, y, z, d, he⟩ := pack hn (fun i : Fin n => i.val / 2)
      (fun i => i.val % 2) id (by intro i; omega) (by intro i; omega) (by
        intro i j k e u v
        change i = j at e
        subst j
        exact ⟨rfl, Fin.ext (by omega)⟩)
    exact ⟨x, y, z, d, by simp, by rw [Fintype.card_fin]; omega, he⟩
