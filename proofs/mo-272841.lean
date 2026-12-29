import OMAStatements.S_mo_272841
import Mathlib
-- Credit: @pankajarm

namespace OMA.X178w5A
open OMA.S_mo_272841 Matrix

variable {k : Type} [Field k]

lemma sumNat_eq (m : ℕ) (f : ℕ → k) : sumNat m f = ∑ r ∈ Finset.range m, f r := by
  induction m <;> simp [sumNat, Finset.sum_range_succ, *]

def lo {n : ℕ} (x : Fin (n + n) → k) := x ∘ Fin.castAdd n
def hi {n : ℕ} (x : Fin (n + n) → k) (i : Fin n) := x ⟨n + i, by omega⟩

lemma ext2 {n : ℕ} {x y : Fin (n + n) → k} (h : lo x = lo y) (h' : ∀ c, hi x ⬝ᵥ c = hi y ⬝ᵥ c) : x = y :=
  funext (Fin.addCases (congrFun h) (congrFun (dotProduct_eq _ _ h')))

theorem part1 {n : ℕ} (m : (Fin n → k) → (Fin n → k) → (Fin n → k)) (o : Fin n → k) (H : isAssocUnitalAlg m o) :
    isSymmetricAlg (trivExtMul m (stdBasis n)) (trivExtOne o) (trivExtForm o) := by
  obtain ⟨hsl, hsr, hal, har, hass, hone⟩ := H
  let B := LinearMap.mk₂ k m hal (fun a x y => hsl x y a) har (fun a x y => hsr x y a)
  have hB : ∀ x y z, B (B x y) z = B x (B y z) := hass
  have h1 : ∀ x, B o x = x ∧ B x o = x := hone
  have lm : ∀ x y, lo (trivExtMul m (stdBasis n) x y) = B (lo x) (lo y) := fun x y => funext fun i => dif_pos i.2
  have hm : ∀ x y c, hi (trivExtMul m (stdBasis n) x y) ⬝ᵥ c = hi y ⬝ᵥ B c (lo x) + hi x ⬝ᵥ B (lo y) c := fun x y c => by
    have e : hi (trivExtMul m (stdBasis n) x y) = hi y ᵥ* (B.flip (lo x)).toMatrix' + hi x ᵥ* (B (lo y)).toMatrix' := by
      have hs : stdBasis (k := k) n = fun j => Pi.single j 1 :=
        funext fun j => funext fun i => (Pi.single_apply j _ i).symm
      funext j
      simp [hi, trivExtMul, hs, sumNat_eq, Finset.sum_range, vecMul, dotProduct, Finset.sum_add_distrib]
      rfl
    simp [e, ← dotProduct_mulVec]
  have fm : ∀ x, trivExtForm o x = hi x ⬝ᵥ o := fun x => by
    simp [trivExtForm, sumNat_eq, Finset.sum_range, dotProduct, hi, mul_comm]
  have sm : ∀ (a : k) (x : Fin (n + n) → k), lo (fun i => a * x i) = a • lo x ∧ hi (fun i => a * x i) = a • hi x :=
    fun _ _ => ⟨rfl, rfl⟩
  have ad : ∀ x y : Fin (n + n) → k, lo (fun i => x i + y i) = lo x + lo y ∧ hi (fun i => x i + y i) = hi x + hi y :=
    fun _ _ => ⟨rfl, rfl⟩
  have o1 : lo (trivExtOne o) = o := funext fun i => dif_pos i.2
  have o2 : hi (trivExtOne (n := n) o) = 0 := funext fun i => dif_neg (by simp)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun x => ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ?_, fun x ⟨i, hx⟩ => ?_⟩
  rotate_right
  · have ap : ∀ a b : Fin n → k, lo (Fin.append a b) = a ∧ hi (Fin.append a b) = b :=
      fun a b => ⟨funext (Fin.append_left a b), funext (Fin.append_right a b)⟩
    induction i using Fin.addCases with
    | left j => exact ⟨Fin.append 0 (Pi.single j 1), by rw [fm, hm]; simpa [h1, ap] using show lo x j ≠ 0 from hx⟩
    | right j => exact ⟨Fin.append (Pi.single j 1) 0, by rw [fm, hm]; simpa [h1, ap] using show hi x j ≠ 0 from hx⟩
  all_goals intros
  any_goals refine ext2 ?_ fun c => ?_
  all_goals simp [lm, hm, fm, sm, ad, o1, o2, hB, h1] <;> ring

lemma nzd (x y : Fin 4 → ℚ) (h : quatMul x y = 0) : x = 0 ∨ y = 0 := by
  have e : quatMul x y ⬝ᵥ quatMul x y = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    simp [quatMul, dotProduct, Fin.sum_univ_four]; ring
  simpa [h] using e

end OMA.X178w5A

section
open OMA.S_mo_272841

theorem OMA.solution : type_of% @OMA.S_mo_272841.main := by
  refine (fun hq : isSymmetricAlg quatMul quatOne quatForm => ⟨fun k _ n m o h => OMA.X178w5A.part1 m o h, fun k _ => ?_,
    fun k _ => ⟨?_, fun i => ?_, funext fun i => ?_, funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩,
    hq, OMA.X178w5A.nzd, fun e h => (OMA.X178w5A.nzd e (e - quatOne) ?_).imp_right sub_eq_zero.mp,
    OMA.X178w5A.part1 _ _ hq.1⟩) ?_
  on_goal 9 =>
    funext j; have := congrFun h j
    fin_cases j <;> simp [quatMul, quatOne] at this ⊢ <;> linarith
  on_goal 3 => refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun x => ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ?_,
    fun x ⟨i, h⟩ => ⟨stdBasis 7 (![2,1,0,4,3,6,5] i), ?_⟩⟩
  on_goal 2 => refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun x => ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ?_,
    fun x ⟨i, h⟩ => ⟨stdBasis 3 (2 - i), ?_⟩⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun x => ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ?_,
    fun x ⟨i, h⟩ => ⟨![1,-1,-1,-1] i • stdBasis 4 i, ?_⟩⟩
  all_goals intros
  all_goals try (funext j; fin_cases j)
  all_goals (try fin_cases i) <;> simp_all [nakayama3Mul, nakayama3One, nakayama3Form, pennyMul, pennyOne,
    pennyForm, quatMul, quatOne, quatForm, stdBasis] <;> ring
end
