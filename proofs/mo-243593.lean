import OMAStatements.S_mo_243593
import Mathlib

section
open PiTensorProduct Finset OMA.S_mo_243593

namespace OMA.P_mo_243593

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

variable (k) in
/-- The pure tensor given by the first `N + 1` terms of a sequence. -/
def T (N : ℕ) (s : ℕ → A) : HC k A N :=
  PiTensorProduct.tprod k fun x : Fin (N + 1) => s x

/-- The Hochschild faces on sequences. -/
def fs (N i : ℕ) (s : ℕ → A) : ℕ → A := fun j =>
  if i = N + 1 then (if j = 0 then s (N + 1) * s 0 else s j)
  else if j < i then s j
  else if j = i then s j * s (j + 1)
  else s (j + 1)

/-- The presimplicial homotopy on sequences. -/
def hs (u : Aˣ) (j : ℕ) (s : ℕ → A) : ℕ → A := fun l =>
  if l = 0 then s 0 * ↑u⁻¹
  else if l ≤ j then u * s l * ↑u⁻¹
  else if l = j + 1 then u
  else s (l - 1)

/-- The chain homotopy `h = ∑ (-1)^j h_j`, where `h_j` conjugates the first entries and inserts `u`. -/
def Hlin (u : Aˣ) (N : ℕ) : HC k A N →ₗ[k] HC k A (N + 1) :=
  ∑ j : Fin (N + 1), (-1 : k) ^ (j : ℕ) • lift (((PiTensorProduct.tprod k).curryMid j.succ (u : A)).compLinearMap fun m =>
    LinearMap.mulLeftRight k (if 0 < (m : ℕ) ∧ (m : ℕ) ≤ j then ↑u else 1, if (m : ℕ) ≤ j then ↑u⁻¹ else 1))

/-- The homotopy on a pure tensor. -/
theorem Hlin_tprod (u : Aˣ) (N : ℕ) (s : ℕ → A) :
    Hlin u N (T k N s) = ∑ j ∈ range (N + 1), (-1 : k) ^ j • T k (N + 1) (hs u j s) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Hlin, T, LinearMap.sum_apply, LinearMap.smul_apply, lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.curryMid_apply_apply]
  refine sum_congr rfl fun j _ => ?_
  congr 2
  rw [Fin.insertNth_eq_iff]
  refine ⟨by simp [hs], funext fun m => ?_⟩
  simp only [Fin.removeNth, hs, Fin.succAbove, Fin.lt_def, LinearMap.mulLeftRight_apply]
  split_ifs <;> simp_all <;> omega

/-- The boundary on a pure tensor. -/
theorem bdry_tprod (N : ℕ) (s : ℕ → A) :
    bdry k A N (T k (N + 1) s) = ∑ i ∈ range (N + 2), (-1 : k) ^ i • T k N (fs N i s) := by
  simp only [bdry, face, T, LinearMap.sum_apply, LinearMap.smul_apply, lift.tprod]
  exact Fin.sum_univ_eq_sum_range (fun i => (-1 : k) ^ i • T k N (fs N i s)) (N + 2)

/-- The combinatorial heart: a presimplicial homotopy gives a chain homotopy. -/
theorem sum_lemma {M : Type*} [AddCommGroup M] [Module k M] (N : ℕ) (P Q : ℕ → ℕ → M)
    (hlt : ∀ i j, i < j → j ≤ N → P i j = Q (j - 1) i)
    (hd : ∀ j < N, P (j + 1) (j + 1) = P (j + 1) j)
    (hgt : ∀ i j, j + 1 < i → i ≤ N + 1 → P i j = Q j (i - 1)) :
    ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 2), (-1 : k) ^ (j + i) • P i j +
      ∑ i ∈ range (N + 1), ∑ j ∈ range N, (-1 : k) ^ (i + j) • Q j i = P 0 0 - P (N + 1) N := by
  induction N with
  | zero => simp [sum_range_succ, sub_eq_add_neg]
  | succ N ih =>
    have a : ∀ j ∈ range N, P (N + 2) j = Q j (N + 1) := fun j hj => hgt _ _ (by simp at hj; omega) le_rfl
    have b : ∀ i ∈ range N, P i (N + 1) = Q N i := fun i hi => hlt _ _ (by simp at hi; omega) le_rfl
    have c : (-1 : k) ^ N * (-1) ^ N = 1 := by simp [← mul_pow]
    specialize ih (fun i j h _ => hlt i j h (by omega)) (fun j _ => hd j (by omega)) (fun i j h _ => hgt i j h (by omega))
    simp +contextual only [sum_range_succ, sum_add_distrib, a, b, hgt (N + 2) N (by omega) le_rfl,
      hlt N (N + 1) (by omega) le_rfl, hd N (by omega), pow_add, pow_succ, mul_comm] at ih ⊢
    simp [c] at ih ⊢
    linear_combination (norm := abel) ih

/-- The homotopy identity, with `G` standing for `h ∘ b` (zero in degree zero). -/
theorem key (u : Aˣ) (N : ℕ) (G : HC k A N →ₗ[k] HC k A N) (hG : ∀ s : ℕ → A, G (T k N s) =
      ∑ i ∈ range (N + 1), ∑ j ∈ range N, (-1 : k) ^ (i + j) • T k N (hs u j (fs (N - 1) i s)))
    (x : HC k A N) : bdry k A N (Hlin u N x) + G x = x - conjMap k u N x := by
  suffices bdry k A N ∘ₗ Hlin u N + G = .id - conjMap k u N from congr($this x)
  ext a
  obtain ⟨s, rfl⟩ : ∃ s : ℕ → A, (fun x : Fin (N + 1) => s x) = a := Fin.val_injective.surjective_comp_right a
  change bdry k A N (Hlin u N (T k N s)) + G (T k N s) = T k N s - conjMap k u N (T k N s)
  have e : conjMap k u N (T k N s) = T k N (fun m => u * (s m * ↑u⁻¹)) := map_tprod _ _
  simp only [e, Hlin_tprod, map_sum, map_smul, bdry_tprod, smul_sum, smul_smul, ← pow_add, hG]
  refine (sum_lemma N _ _ ?_ ?_ ?_).trans (congrArg₂ _ ?_ ?_)
  all_goals
    intros
    refine congrArg (PiTensorProduct.tprod k) (funext fun x => ?_)
    have := x.isLt
    simp only [fs, hs]
    grind [Units.inv_mul_cancel_left, Units.inv_mul, mul_assoc]

end OMA.P_mo_243593

theorem OMA.solution : type_of% @OMA.S_mo_243593.main := by
  intro k A _ _ _ u
  refine ⟨fun x => ⟨-OMA.P_mo_243593.Hlin u 0 x, ?_⟩, fun n x hx => ⟨-OMA.P_mo_243593.Hlin u (n + 1) x, ?_⟩⟩
  · simpa [neg_eq_iff_eq_neg] using OMA.P_mo_243593.key u 0 0 (by simp) x
  · simpa [neg_eq_iff_eq_neg, hx] using OMA.P_mo_243593.key u (n + 1) (OMA.P_mo_243593.Hlin u n ∘ₗ bdry k A n)
      (by simp [OMA.P_mo_243593.Hlin_tprod, OMA.P_mo_243593.bdry_tprod, smul_sum, smul_smul, ← pow_add]) x

end
