import OMAStatements.S_mo_297680
import Mathlib
open OMA.S_mo_297680

namespace Mo297680Counterexample

abbrev A₀ : Type := ℕ → ZMod 2

def shift : A₀ →+* A₀ where
  toFun a n :=
    match n with
    | 0 => a 0
    | k + 1 => a k
  map_one' := by
    ext n
    cases n <;> rfl
  map_mul' a b := by
    ext n
    cases n <;> rfl
  map_zero' := by
    ext n
    cases n <;> rfl
  map_add' a b := by
    ext n
    cases n <;> rfl

lemma shift_pow_zero_coord (m : ℕ) (a : A₀) : (shift ^ m) a 0 = a 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ']
    exact ih

lemma shift_pow_add_coord (m i : ℕ) (a : A₀) : (shift ^ m) a (i + m) = a i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ']
    exact ih

lemma trans_zero_coord (i j : ℕ) (hij : i ≤ j) (a : A₀) :
    trans A₀ shift i j hij a 0 = a 0 :=
  shift_pow_zero_coord (j - i) a

lemma trans_diag_coord (i j : ℕ) (hij : i ≤ j) (a : A₀) :
    trans A₀ shift i j hij a j = a i := by
  have h := shift_pow_add_coord (j - i) i a
  rwa [Nat.add_sub_of_le hij] at h

noncomputable def φ₀ : Lim A₀ shift →+* ZMod 2 :=
  Ring.DirectLimit.lift (fun _ : ℕ => A₀) (trans A₀ shift) (ZMod 2)
    (fun _ => Pi.evalRingHom (fun _ : ℕ => ZMod 2) 0)
    trans_zero_coord

noncomputable def φ₁ : Lim A₀ shift →+* ZMod 2 :=
  Ring.DirectLimit.lift (fun _ : ℕ => A₀) (trans A₀ shift) (ZMod 2)
    (fun n => Pi.evalRingHom (fun _ : ℕ => ZMod 2) n)
    trans_diag_coord

lemma φ₀_of (n : ℕ) (a : A₀) :
    φ₀ (Ring.DirectLimit.of (fun _ : ℕ => A₀) (trans A₀ shift) n a) = a 0 :=
  Ring.DirectLimit.lift_of _ _ _ _ _

lemma φ₁_of (n : ℕ) (a : A₀) :
    φ₁ (Ring.DirectLimit.of (fun _ : ℕ => A₀) (trans A₀ shift) n a) = a n :=
  Ring.DirectLimit.lift_of _ _ _ _ _

end Mo297680Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297680.main) := by
  intro hmain
  open Mo297680Counterexample in
  let I : Ideal (Lim A₀ shift) := RingHom.ker φ₀
  obtain ⟨I₀, hI⟩ := hmain A₀ shift I
  have hle : I ≤ RingHom.ker φ₁ := by
    rw [hI, Ideal.span_le]
    intro x hx
    have h0 : x ∈ I := by rw [hI]; exact Ideal.subset_span hx
    change φ₀ x = 0 at h0
    rcases Set.mem_iUnion.mp hx with ⟨n, a, ⟨b, hb, rfl⟩, rfl⟩
    rw [φ₀_of, shift_pow_zero_coord] at h0
    have h1 := shift_pow_add_coord n 0 b
    rw [Nat.zero_add] at h1
    rw [SetLike.mem_coe, RingHom.mem_ker, φ₁_of, h1, h0]
  let e : A₀ := fun k => if k = 1 then 1 else 0
  have heI : Ring.DirectLimit.of _ (trans A₀ shift) 1 e ∈ I := by
    dsimp only [I]
    rw [RingHom.mem_ker, φ₀_of]
    rfl
  have he1 := hle heI
  rw [RingHom.mem_ker, φ₁_of] at he1
  exact (by decide : e 1 ≠ 0) he1
