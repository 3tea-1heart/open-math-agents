import OMAReductions.R_mo_365710_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MvPolynomial
open scoped Matrix

namespace OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1

section
variable {K : Type} [Field K] {n : ℕ}

theorem symplectic_blocks (A B C D : Matrix (Fin n) (Fin n) K) :
    Matrix.fromBlocks A B C D ∈ LieAlgebra.Symplectic.sp (Fin n) K ↔ Bᵀ = B ∧ Cᵀ = C ∧ D = -Aᵀ := by
  change Matrix.fromBlocks A B C D ∈ LieAlgebra.Symplectic.sp (Fin n) K ↔
    Bᵀ = B ∧ Cᵀ = C ∧ D = -Aᵀ
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (Matrix.fromBlocks A B C D)ᵀ * Matrix.J (Fin n) K =
    Matrix.J (Fin n) K * (-Matrix.fromBlocks A B C D) ↔ _
  rw [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero, zero_add, add_zero,
    Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨hC, hD, _, hB⟩
    exact ⟨neg_injective hB, hC, hD.symm⟩
  · rintro ⟨hB, hC, rfl⟩
    simp [hB, hC]

end

/-- The universal family of highest weight modules is faithful. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
    let L := LieAlgebra.Symplectic.sp (Fin n) K
    let U := UniversalEnvelopingAlgebra K L
    let ι : L → U := fun a => UniversalEnvelopingAlgebra.ι K a
    let pos (a : L) := (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
      (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)
    ∀ e : MvPolynomial (Fin n) K →ₐ[K] U,
      (∀ i, ∃ h : L, h.val = Matrix.diagonal
          (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
        e (X i) = ι h + algebraMap K U ((n : K) - i.val)) →
      let J (x : Fin n → K) := Ideal.span
        ({a : U | ∃ b : L, pos b ∧ a = ι b} ∪
          Set.range (fun i => e (X i) - algebraMap K U (x i)))
      ∀ t : U, (∀ x u, t * u ∈ J x) → t = 0

/-- The degree-zero part of the triangular remainder annihilates the highest weight line. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
    let L := LieAlgebra.Symplectic.sp (Fin n) K
    let U := UniversalEnvelopingAlgebra K L
    let ι : L → U := fun a => UniversalEnvelopingAlgebra.ι K a
    let pos (a : L) := (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
      (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)
    ∀ e : MvPolynomial (Fin n) K →ₐ[K] U,
      (∀ i, ∃ h : L, h.val = Matrix.diagonal
          (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
        e (X i) = ι h + algebraMap K U ((n : K) - i.val)) →
      let J (x : Fin n → K) := Ideal.span
        ({a : U | ∃ b : L, pos b ∧ a = ι b} ∪
          Set.range (fun i => e (X i) - algebraMap K U (x i)))
      ∀ t : U, Commute (∑ i : Fin n, ((n : K) - i.val) • e (X i)) t →
        t ∈ Submodule.span K
          ({z | ∃ (a : L) (u : U), ((∀ i j : Fin n, i ≤ j → a.val (.inl i) (.inl j) = 0) ∧
            (∀ i j : Fin n, a.val (.inl i) (.inr j) = 0)) ∧ z = ι a * u} ∪
           {z | ∃ (a : L) (u : U), pos a ∧ z = u * ι a}) →
        ∀ x, t ∈ J x

/-- The simple negative root powers survive in the corresponding highest weight modules. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (k : ℕ), 3 ≤ k + 1 →
    let n := k + 1
    let L := LieAlgebra.Symplectic.sp (Fin n) K
    let U := UniversalEnvelopingAlgebra K L
    let ι : L → U := fun a => UniversalEnvelopingAlgebra.ι K a
    let pos (a : L) := (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
      (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)
    ∀ e : MvPolynomial (Fin n) K →ₐ[K] U,
      (∀ i, ∃ h : L, h.val = Matrix.diagonal
          (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
        e (X i) = ι h + algebraMap K U ((n : K) - i.val)) →
      let J (x : Fin n → K) := Ideal.span
        ({a : U | ∃ b : L, pos b ∧ a = ι b} ∪
          Set.range (fun i => e (X i) - algebraMap K U (x i)))
      let f (i j : Fin n) : L :=
        ⟨Matrix.fromBlocks (Matrix.single j i 1) 0 0 (-Matrix.single i j 1),
          (symplectic_blocks _ _ _ _).2 (by simp [Matrix.transpose_single])⟩
      let g (j : Fin n) : L := ⟨Matrix.fromBlocks 0 0 (Matrix.single j j 1) 0,
        (symplectic_blocks _ _ _ _).2 (by simp [Matrix.transpose_single])⟩
      ∀ (x : Fin n → K) (m : ℕ),
        (∀ i : Fin k, x i.castSucc = x i.succ + ((m + 1 : ℕ) : K) →
          ι (f i.castSucc i.succ) ^ (m + 1) ∉ J x) ∧
        (x (Fin.last k) = ((m + 1 : ℕ) : K) →
          ι (g (Fin.last k)) ^ (m + 1) ∉ J x)

/-- Simple negative root powers satisfy the reflected highest weight relations. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (k : ℕ), 3 ≤ k + 1 →
    let n := k + 1
    let L := LieAlgebra.Symplectic.sp (Fin n) K
    let U := UniversalEnvelopingAlgebra K L
    let ι : L → U := fun a => UniversalEnvelopingAlgebra.ι K a
    let pos (a : L) := (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
      (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)
    ∀ e : MvPolynomial (Fin n) K →ₐ[K] U,
      (∀ i, ∃ h : L, h.val = Matrix.diagonal
          (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
        e (X i) = ι h + algebraMap K U ((n : K) - i.val)) →
      let J (x : Fin n → K) := Ideal.span
        ({a : U | ∃ b : L, pos b ∧ a = ι b} ∪
          Set.range (fun i => e (X i) - algebraMap K U (x i)))
      let f (i j : Fin n) : L :=
        ⟨Matrix.fromBlocks (Matrix.single j i 1) 0 0 (-Matrix.single i j 1),
          (symplectic_blocks _ _ _ _).2 (by simp [Matrix.transpose_single])⟩
      let g (j : Fin n) : L := ⟨Matrix.fromBlocks 0 0 (Matrix.single j j 1) 0,
        (symplectic_blocks _ _ _ _).2 (by simp [Matrix.transpose_single])⟩
      ∀ (x : Fin n → K) (m : ℕ),
        (∀ i : Fin k, x i.castSucc = x i.succ + ((m + 1 : ℕ) : K) →
          ∀ b ∈ J (x ∘ Equiv.swap i.castSucc i.succ), b * ι (f i.castSucc i.succ) ^ (m + 1) ∈ J x) ∧
        (x (Fin.last k) = ((m + 1 : ℕ) : K) →
          ∀ b ∈ J (fun j => if Fin.last k = j then -x j else x j), b * ι (g (Fin.last k)) ^ (m + 1) ∈ J x)


section Reduction

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_365710_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  let L (K : Type) [Field K] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) K
  let U (K : Type) [Field K] (n : ℕ) := UniversalEnvelopingAlgebra K (L K n)
  let P (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K
  let ι {K : Type} [Field K] {n : ℕ} : L K n → U K n :=
    fun a => UniversalEnvelopingAlgebra.ι K a

  let negative {K : Type} [Field K] {n : ℕ} (a : L K n) : Prop :=
    (∀ i j : Fin n, i ≤ j → a.val (.inl i) (.inl j) = 0) ∧
    (∀ i j : Fin n, a.val (.inl i) (.inr j) = 0)

  let positive {K : Type} [Field K] {n : ℕ} (a : L K n) : Prop :=
    (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
    (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)

  let remainder (K : Type) [Field K] (n : ℕ) : Submodule K (U K n) :=
    Submodule.span K
      ({z | ∃ (a : L K n) (u : U K n), negative a ∧ z = ι a * u} ∪
       {z | ∃ (a : L K n) (u : U K n), positive a ∧ z = u * ι a})

  let shifted {K : Type} [Field K] {n : ℕ} (e : P K n →ₐ[K] U K n) : Prop :=
    ∀ i, ∃ h : L K n, h.val = Matrix.diagonal
        (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
      e (X i) = ι h + algebraMap K (U K n) ((n : K) - i.val)

  let verma {K : Type} [Field K] {n : ℕ} (e : P K n →ₐ[K] U K n)
      (x : Fin n → K) : Ideal (U K n) :=
    Ideal.span ({a | ∃ b : L K n, positive b ∧ a = ι b} ∪
      Set.range (fun i => e (X i) - algebraMap K (U K n) (x i)))

  let cartanGrade {K : Type} [Field K] {n : ℕ}
      (e : P K n →ₐ[K] U K n) : U K n :=
    ∑ i : Fin n, ((n : K) - i.val) • e (X i)

  let rootSign {K : Type} [Field K] {n : ℕ} (i : Fin n) (x : Fin n → K)
      (j : Fin n) : K := if i = j then -x j else x j

  let rootSwap {K : Type} [Field K] {n : ℕ} (i : Fin n) (x : Fin (n + 1) → K) :
      Fin (n + 1) → K := x ∘ Equiv.swap i.castSucc i.succ

  let longRoot {K : Type} [Field K] {n : ℕ} (j : Fin n) : L K n :=
    ⟨Matrix.fromBlocks 0 0 (Matrix.single j j 1) 0, by
      apply (symplectic_blocks _ _ _ _).2
      simp [Matrix.transpose_single]⟩

  let shortRoot {K : Type} [Field K] {n : ℕ} (i j : Fin n) : L K n :=
    ⟨Matrix.fromBlocks (Matrix.single j i 1) 0 0 (-Matrix.single i j 1), by
      apply (symplectic_blocks _ _ _ _).2
      simp [Matrix.transpose_single]⟩

  have polynomial_on_line {K : Type} [Field K] [CharZero K] {σ : Type}
      [DecidableEq σ] (p q : MvPolynomial σ K) (i : σ) (x : σ → K) (a : K)
      (h : ∀ m : ℕ, let y := Function.update x i (a + ((m + 1 : ℕ) : K))
        eval y p = eval y q) : eval x p = eval x q := by
    let f : σ → Polynomial K := Function.update (fun j => Polynomial.C (x j)) i
      (Polynomial.C a + Polynomial.X)
    let g := eval₂Hom Polynomial.C f
    have hg (r : MvPolynomial σ K) (t : K) :
        Polynomial.eval t (g r) = eval (Function.update x i (a + t)) r := by
      rw [show Polynomial.eval t (g r) = (Polynomial.evalRingHom t) (eval₂ Polynomial.C f r) by rfl,
        eval₂_comp_left]
      congr 1
      · ext c; simp
      · funext j
        by_cases hji : j = i <;> simp [f, Function.update, hji]
    have he : g p = g q := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective (f := fun m : ℕ => ((m + 1 : ℕ) : K)) ?_).mono
      · rintro _ ⟨m, rfl⟩
        exact (hg p _).trans ((h m).trans (hg q _).symm)
      · intro a b hab
        have hab' := Nat.cast_injective (R := K) hab
        omega
    have hx : Function.update x i (a + (x i - a)) = x := by
      rw [add_comm a, sub_add_cancel, Function.update_eq_self]
    simpa only [hg, hx] using congrArg (Polynomial.eval (x i - a)) he

  have eval_sign {K : Type} [Field K] {n : ℕ}
      (x : Fin n → K) (i : Fin n) (p : P K n) :
      eval x (aeval (fun j : Fin n => if i = j then -X j else X j) p) = eval (rootSign i x) p := by
    rw [aeval_def, MvPolynomial.algebraMap_eq, ← eval_assoc]
    refine congrArg (fun y => eval y p) ?_
    funext j
    by_cases h : i = j <;> simp [rootSign, h]

  have symmetric_of_adjacent {K : Type} [Field K] [CharZero K] {n : ℕ}
      (p : P K (n + 1)) (h : ∀ (i : Fin n) x, eval (rootSwap i x) p = eval x p) :
      p.IsSymmetric := by
    let S : Submonoid (Equiv.Perm (Fin (n + 1))) :=
      { carrier := {σ | ∀ x, eval (x ∘ σ) p = eval x p}
        one_mem' := fun x => rfl
        mul_mem' := by
          intro σ τ hσ hτ x
          exact (hτ (x ∘ σ)).trans (hσ x) }
    have htop : S = ⊤ := by
      apply top_unique
      rw [← Equiv.Perm.mclosure_swap_castSucc_succ n, Submonoid.closure_le]
      rintro _ ⟨i, rfl⟩
      exact h i
    intro σ
    have hσ : σ ∈ S := htop.symm ▸ trivial
    apply MvPolynomial.funext
    intro x
    rw [eval_rename]
    exact hσ x

  have all_signs {K : Type} [Field K] [CharZero K] {n : ℕ}
      (p : P K (n + 1)) (hs : p.IsSymmetric)
      (h : ∀ x, eval (rootSign (Fin.last n) x) p = eval x p) (i : Fin (n + 1)) :
      aeval (fun j : Fin (n + 1) => if i = j then -X j else X j) p = p := by
    let σ := Equiv.swap i (Fin.last n)
    have hσ (x : Fin (n + 1) → K) : eval (x ∘ σ) p = eval x p := by
      rw [← eval_rename, hs σ]
    apply MvPolynomial.funext
    intro x
    rw [eval_sign, ← hσ (rootSign i x), ← hσ x]
    refine (congrArg (fun y => eval y p) ?_).trans (h (x ∘ σ))
    funext j
    have hj : i = σ j ↔ Fin.last n = j := by
      rw [← Equiv.apply_eq_iff_eq σ, Equiv.swap_apply_left]
      simp [σ, Equiv.swap_apply_self]
    simp only [Function.comp_apply, rootSign, hj]


  have eval_difference {K : Type} [Field K] {n : ℕ}
      (e : P K n →ₐ[K] U K n) (x : Fin n → K) (p : P K n) :
      e p - algebraMap K (U K n) (eval x p) ∈ verma e x := by
    let J := verma e x
    induction p using MvPolynomial.induction_on with
    | C k =>
      rw [eval_C, ← MvPolynomial.algebraMap_eq, e.commutes, sub_self]
      exact J.zero_mem
    | add p q hp hq =>
      rw [map_add, map_add, map_add, add_sub_add_comm]
      exact J.add_mem hp hq
    | mul_X p i hp =>
      let a : U K n := algebraMap K (U K n) (eval x p)
      let b : U K n := algebraMap K (U K n) (x i)
      have hb : e (X i) - b ∈ J := Ideal.subset_span (Or.inr ⟨i, rfl⟩)
      rw [map_mul, eval_mul, eval_X, map_mul]
      change e p * e (X i) - a * b ∈ J
      have hc : b * (e p - a) = (e p - a) * b := Algebra.commutes _ _
      rw [show e p * e (X i) - a * b =
            e p * (e (X i) - b) + b * (e p - a) by rw [hc]; simp only [mul_sub, sub_mul]; abel]
      exact J.add_mem (J.mul_mem_left _ hb) (J.mul_mem_left _ hp)

  have transfer {K : Type} [Field K] {n : ℕ}
      (e : P K n →ₐ[K] U K n) (p : P K n) (z : Subalgebra.center K (U K n))
      (hc : ∀ x, (z : U K n) - algebraMap K (U K n) (eval x p) ∈ verma e x)
      {x y : Fin n → K}
      (hw : ∃ v, v ∉ verma e x ∧ ∀ b ∈ verma e y, b * v ∈ verma e x) :
      eval y p = eval x p := by
    obtain ⟨v, hv, hmul⟩ := hw
    let a := algebraMap K (U K n)
    have hmove : ((z : U K n) - a (eval x p)) * v = v * ((z : U K n) - a (eval x p)) := by
      rw [sub_mul, mul_sub, Subalgebra.mem_center_iff.mp z.property v,
        Algebra.commutes (eval x p) v]
    have hx : ((z : U K n) - a (eval x p)) * v ∈ verma e x :=
      hmove.symm ▸ (verma e x).mul_mem_left v (hc x)
    have hy := hmul _ (hc y)
    have hd := (verma e x).sub_mem hy hx
    rw [show ((z : U K n) - a (eval y p)) * v - ((z : U K n) - a (eval x p)) * v =
      a (eval x p - eval y p) * v by simp only [map_sub, sub_mul]; abel] at hd
    by_contra h
    have hne : eval x p - eval y p ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hm := (verma e x).mul_mem_left (a (eval x p - eval y p)⁻¹) hd
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hm
    exact hv hm

  have eval_adjacent {K : Type} [Field K] [CharZero K] {n : ℕ}
      (p : P K (n + 1)) (i : Fin n)
      (h : ∀ (x : Fin (n + 1) → K) (m : ℕ),
        x i.castSucc = x i.succ + ((m + 1 : ℕ) : K) → eval (rootSwap i x) p = eval x p)
      (x : Fin (n + 1) → K) : eval (rootSwap i x) p = eval x p := by
    let q := rename (Equiv.swap i.castSucc i.succ) p
    change eval (x ∘ Equiv.swap i.castSucc i.succ) p = _
    rw [← eval_rename]
    apply polynomial_on_line q p i.castSucc x (x i.succ)
    intro m
    dsimp only
    rw [show q = rename (Equiv.swap i.castSucc i.succ) p by rfl, eval_rename]
    apply h _ m
    have hne : i.succ ≠ i.castSucc := by
      intro h'
      have hh := congrArg Fin.val h'
      simp at hh
    simp [hne]

  have eval_last {K : Type} [Field K] [CharZero K] {n : ℕ}
      (p : P K (n + 1))
      (h : ∀ (x : Fin (n + 1) → K) (m : ℕ), x (Fin.last n) = ((m + 1 : ℕ) : K) →
        eval (rootSign (Fin.last n) x) p = eval x p)
      (x : Fin (n + 1) → K) : eval (rootSign (Fin.last n) x) p = eval x p := by
    rw [← eval_sign]
    apply polynomial_on_line _ p (Fin.last n) x 0
    intro m
    dsimp only
    rw [eval_sign]
    apply h _ m
    simp

  have combine (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
      (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ) (hn : 3 ≤ n)
      (e : P K n →ₐ[K] U K n) (he : shifted e)
      (z : Subalgebra.center K (U K n)) (p : P K n) (hz : (z : U K n) - e p ∈ remainder K n) :
      p.IsSymmetric ∧
        (∀ i : Fin n, aeval (fun j : Fin n => if i = j then -X j else X j) p = p) ∧
        (p = 0 → z = 0) := by
    cases n with
    | zero => omega
    | succ n =>
      have hgr : Commute (cartanGrade e) ((z : U K (n + 1)) - e p) := by
        apply Commute.sub_right
        · exact Subalgebra.mem_center_iff.mp z.property _
        · have hg : cartanGrade e = e (∑ i : Fin (n + 1), (((n + 1 : ℕ) : K) - i.val) • X i) := by
            simp only [cartanGrade, map_sum, map_smul]
          rw [hg]
          exact (Commute.all _ p).map e
      have hc : ∀ x, (z : U K (n + 1)) - algebraMap K (U K (n + 1)) (eval x p) ∈ verma e x := by
        intro x
        simpa only [sub_add_sub_cancel] using
          (verma e x).add_mem (h2 K (n + 1) hn e he _ hgr hz x) (eval_difference e x p)
      have hsym : p.IsSymmetric := symmetric_of_adjacent p fun i =>
        eval_adjacent p i fun x m hx => transfer e p z hc ⟨_, (h3 K n hn e he x m).1 i hx, (h4 K n hn e he x m).1 i hx⟩
      refine ⟨hsym, all_signs p hsym (eval_last p fun x m hx =>
        transfer e p z hc ⟨_, (h3 K n hn e he x m).2 hx, (h4 K n hn e he x m).2 hx⟩), ?_⟩
      intro hp
      apply Subtype.ext
      change (z : U K (n + 1)) = 0
      apply h1 K (n + 1) hn e he
      intro x u
      rw [← Subalgebra.mem_center_iff.mp z.property u]
      apply (verma e x).mul_mem_left
      simpa only [hp, map_zero, sub_zero] using hc x
  exact combine h1 h2 h3 h4

end Reduction

end OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1

namespace Child0

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_Core

open scoped Matrix

private abbrev Index (n : ℕ) := Fin n ⊕ Fin n

private def height {n : ℕ} : Index n → ℤ :=
  Sum.elim (fun i => (n : ℤ) - i.val) (fun i => (i.val : ℤ) - n)

theorem height_injective (n : ℕ) : Function.Injective (@height n) := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      apply congrArg Sum.inl (Fin.ext _)
      change (n : ℤ) - i.val = (n : ℤ) - j.val at hij
      omega
    | inr j =>
      change (n : ℤ) - i.val = (j.val : ℤ) - n at hij
      omega
  | inr i =>
    cases j with
    | inl j =>
      change (i.val : ℤ) - n = (n : ℤ) - j.val at hij
      omega
    | inr j =>
      apply congrArg Sum.inr (Fin.ext _)
      change (i.val : ℤ) - n = (j.val : ℤ) - n at hij
      omega

private abbrev L (K : Type) [Field K] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) K

private abbrev U (K : Type) [Field K] (n : ℕ) := UniversalEnvelopingAlgebra K (L K n)

private def supported {K : Type} [Field K] {n : ℕ} (d : ℤ)
    (A : Matrix (Index n) (Index n) K) : Prop :=
  ∀ i j, height i - height j < d → A i j = 0

theorem mul_supported {K : Type} [Field K] {n : ℕ} {d e : ℤ}
    {A B : Matrix (Index n) (Index n) K}
    (hA : supported d A) (hB : supported e B) : supported (d + e) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : height i - height k < d
  · rw [hA i k hk, zero_mul]
  · rw [hB k j (by omega), mul_zero]

private def borel (K : Type) [Field K] (n : ℕ) : LieSubalgebra K (L K n) where
  carrier := { a | supported 0 a.val }
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro a b ha hb i j hij
    change a.val i j + b.val i j = 0
    rw [ha i j hij, hb i j hij, add_zero]
  smul_mem' := by
    intro c a ha i j hij
    change c * a.val i j = 0
    rw [ha i j hij, mul_zero]
  lie_mem' := by
    intro a b ha hb i j hij
    change (a.val * b.val) i j - (b.val * a.val) i j = 0
    rw [mul_supported ha hb i j (by omega), mul_supported hb ha i j (by omega), sub_zero]

def H2 : Prop := ∀ (K : Type) [Field K] (n : ℕ), LieAlgebra.IsSolvable (borel K n)

open MvPolynomial

private def FiniteSimpleSeparates : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
    ∀ t : U K n, t ≠ 0 →
      ∃ (m : ℕ) (ρ : U K n →ₐ[K] Module.End K (Fin m → K)),
        ρ t ≠ 0 ∧ ∀ v : Fin m → K, v ≠ 0 → ∀ w : Fin m → K, ∃ u, ρ u v = w

section

variable {K : Type} [Field K] {n : ℕ}

private abbrev ι : L K n → U K n := UniversalEnvelopingAlgebra.ι K

private def positive (a : L K n) : Prop :=
  (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
    (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)

theorem block_entries (a : L K n) :
    a.val.toBlocks₁₂ᵀ = a.val.toBlocks₁₂ ∧
      a.val.toBlocks₂₁ᵀ = a.val.toBlocks₂₁ ∧
      a.val.toBlocks₂₂ = -a.val.toBlocks₁₁ᵀ := by
  apply (OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.symplectic_blocks _ _ _ _).mp
  simpa only [Matrix.fromBlocks_toBlocks] using a.property

theorem positive_supported (a : L K n) (ha : positive a) : supported 1 a.val := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      apply ha.1
      change (n : ℤ) - i.val - ((n : ℤ) - j.val) < 1 at hij
      exact_mod_cast (show (j.val : ℤ) ≤ i.val by omega)
    | inr j =>
      change (n : ℤ) - i.val - ((j.val : ℤ) - n) < 1 at hij
      omega
  | inr i =>
    cases j with
    | inl j => exact ha.2 i j
    | inr j =>
      have h := congrFun (congrFun (block_entries a).2.2 i) j
      change a.val (.inr i) (.inr j) = -a.val (.inl j) (.inl i) at h
      change (i.val : ℤ) - n - ((j.val : ℤ) - n) < 1 at hij
      rw [h, ha.1 j i (by exact_mod_cast (show (i.val : ℤ) ≤ j.val by omega)), neg_zero]

theorem diag_supported (d : Index n → K) : supported 0 (Matrix.diagonal d) := by
  intro i j hij
  exact Matrix.diagonal_apply_ne _ (fun h => by subst j; omega)

private theorem divide_supported [CharZero K] (a : L K n) (ha : supported 1 a.val) :
    ∃ b c : borel K n, (⁅b, c⁆ : borel K n).val = a := by
  let d : Fin n → K := fun i => (height (.inl i : Index n) : K)
  let D : Matrix (Index n) (Index n) K := Matrix.diagonal (Sum.elim d fun i => -d i)
  have hDmem : D ∈ LieAlgebra.Symplectic.sp (Fin n) K := by
    rw [show D = Matrix.fromBlocks (Matrix.diagonal d) 0 0 (-(Matrix.diagonal d)) by
      ext i j
      cases i <;> cases j <;> simp [D, Matrix.diagonal_apply]]
    exact (OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.symplectic_blocks _ _ _ _).mpr (by simp)
  have hD : ∀ i : Index n, Sum.elim d (fun j => -d j) i = (height i : K) := by
    intro i
    cases i with
    | inl i => rfl
    | inr i =>
      change -((height (.inl i : Index n) : ℤ) : K) = (height (.inr i : Index n) : K)
      rw [← Int.cast_neg]
      congr 1
      simp only [height, Sum.elim_inl, Sum.elim_inr]
      omega
  let B : Matrix (Index n) (Index n) K :=
    fun i j => a.val i j / ((height i - height j : ℤ) : K)
  have hBmem : B ∈ LieAlgebra.Symplectic.sp (Fin n) K := by
    rw [← Matrix.fromBlocks_toBlocks B]
    apply (OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.symplectic_blocks _ _ _ _).mpr
    obtain ⟨hb, hc, hd⟩ := block_entries a
    refine ⟨?_, ?_, ?_⟩ <;> (apply Matrix.ext; intro i j)
    · have h := congrFun (congrFun hb i) j
      change a.val (.inl j) (.inr i) = a.val (.inl i) (.inr j) at h
      change (a.val (.inl j) (.inr i) / _) = a.val (.inl i) (.inr j) / _
      rw [h]
      congr 2
      simp only [height, Sum.elim_inl, Sum.elim_inr]
      omega
    · have h := congrFun (congrFun hc i) j
      change a.val (.inr j) (.inl i) = a.val (.inr i) (.inl j) at h
      change (a.val (.inr j) (.inl i) / _) = a.val (.inr i) (.inl j) / _
      rw [h]
      congr 2
      simp only [height, Sum.elim_inl, Sum.elim_inr]
      omega
    · have h := congrFun (congrFun hd i) j
      change a.val (.inr i) (.inr j) = -a.val (.inl j) (.inl i) at h
      change a.val (.inr i) (.inr j) / _ = -(a.val (.inl j) (.inl i) / _)
      rw [h, neg_div]
      congr 3
      simp only [height, Sum.elim_inl, Sum.elim_inr]
      omega
  refine ⟨⟨⟨D, hDmem⟩, diag_supported _⟩, ⟨⟨B, hBmem⟩, ?_⟩, ?_⟩
  · intro i j hij
    change B i j = 0
    simp [B, ha i j (by omega)]
  · apply Subtype.ext
    apply Matrix.ext
    intro i j
    change (Matrix.diagonal (Sum.elim d fun j => -d j) * B) i j -
      (B * Matrix.diagonal (Sum.elim d fun j => -d j)) i j = a.val i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hD, hD, mul_comm (B i j), ← sub_mul, ← Int.cast_sub]
    by_cases hij : height i - height j < 1
    · simp [B, ha i j hij]
    · have hz : height i - height j ≠ 0 := by omega
      have hK : ((height i - height j : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hz
      change ((height i - height j : ℤ) : K) *
        (a.val i j / ((height i - height j : ℤ) : K)) = a.val i j
      rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hK, mul_one]

end

theorem of_simple : FiniteSimpleSeparates → H2 → OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro detect solvable K _ _ _ n hn
  classical
  dsimp only
  intro e he t ht
  by_contra hne
  obtain ⟨m, ρ, hρ, cyclic⟩ := detect K n hn t hne
  let V := Fin m → K
  have hV : Nontrivial V := by
    by_contra h
    haveI : Subsingleton V := not_nontrivial_iff_subsingleton.mp h
    exact hρ (Subsingleton.elim _ _)
  letI : LieRing (U K n) := LieRing.ofAssociativeRing
  letI : LieRing (Module.End K V) := LieRing.ofAssociativeRing
  let action : borel K n →ₗ⁅K⁆ Module.End K V :=
    ρ.toLieHom.comp ((UniversalEnvelopingAlgebra.ι K).comp (borel K n).incl)
  letI : LieRingModule (borel K n) V := LieRingModule.compLieHom V action
  letI : LieModule K (borel K n) V := LieModule.compLieHom V action
  letI := solvable K n
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K (borel K n) V
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.weightSpace V χ)
  have hv' : v ≠ 0 := fun eq => hv0 (Subtype.ext eq)
  have hw (b : borel K n) : ρ (ι b.val) v = χ b • v :=
    (LieModule.mem_weightSpace χ v).mp hv b
  have hLie (b c : borel K n) : ρ (ι (⁅b, c⁆ : borel K n).val) v = 0 := by
    have heq := congrArg (fun f : Module.End K V => f v) (action.map_lie (x := b) (y := c))
    change ρ (ι (⁅b, c⁆ : borel K n).val) v =
      ρ (ι b.val) (ρ (ι c.val) v) - ρ (ι c.val) (ρ (ι b.val) v) at heq
    rw [heq, hw c, hw b, map_smul, map_smul, hw b, hw c, smul_smul, smul_smul, mul_comm, sub_self]
  choose h hdiag heval using he
  let hb (i : Fin n) : borel K n := ⟨h i, by
    change supported 0 (h i).val
    rw [hdiag i]
    exact diag_supported _⟩
  let x (i : Fin n) : K := χ (hb i) + ((n : K) - i.val)
  let J : Ideal (U K n) := Ideal.span
    ({a : U K n | ∃ b : L K n, positive b ∧ a = ι b} ∪
      Set.range (fun i => e (X i) - algebraMap K (U K n) (x i)))
  let I : Ideal (U K n) :=
    { carrier := {u | ρ u v = 0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change ρ a v = 0 at ha
        change ρ b v = 0 at hb
        change ρ (a + b) v = 0
        simp [ha, hb]
      smul_mem' := by
        intro a b hr
        change ρ b v = 0 at hr
        change ρ (a * b) v = 0
        simp [hr, Module.End.mul_apply] }
  have hJI : J ≤ I := by
    apply Ideal.span_le.mpr
    rintro a (⟨b, hbpos, rfl⟩ | ⟨i, rfl⟩)
    · change ρ (ι b) v = 0
      obtain ⟨p, q, hpq⟩ := divide_supported b (positive_supported b hbpos)
      rw [← hpq]
      exact hLie p q
    · change ρ (e (X i) - algebraMap K (U K n) (x i)) v = 0
      rw [map_sub, LinearMap.sub_apply, heval i, map_add, LinearMap.add_apply,
        ρ.commutes, ρ.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
        show ρ (ι (h i)) v = χ (hb i) • v from hw (hb i), ← add_smul, sub_self]
  apply hρ
  apply LinearMap.ext
  intro w
  obtain ⟨u, hu⟩ := cyclic v hv' w
  rw [← hu, LinearMap.zero_apply]
  have htu : t * u ∈ I := hJI (ht x u)
  change ρ (t * u) v = 0 at htu
  simpa only [map_mul, Module.End.mul_apply] using htu


namespace VectorFields

open MvPolynomial

local instance matrixLieRing {K I : Type} [Field K] [Fintype I] [DecidableEq I] :
    LieRing (Matrix I I K) := LieRing.ofAssociativeRing

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

private abbrev Coord (K I : Type) [Field K] := MvPolynomial (I × I) K

private noncomputable def coordMatrix : Matrix I I (Coord K I) := fun i j => X (i,j)

private noncomputable def right (A : Matrix I I K) : Derivation K (Coord K I) (Coord K I) :=
  mkDerivation K fun ij => ((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) ij.1 ij.2

theorem right_X (A : Matrix I I K) (i j : I) :
    right A (X (i, j)) = ((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) i j := mkDerivation_X _ _ _

theorem right_matrix (A B : Matrix I I K) (M : Matrix I I (Coord K I))
    (hM : ∀ i j, M i j = X (i, j)) (i j : I) :
    right A ((M * B.map (C : K →+* Coord K I)) i j) =
      (((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) * B.map (C : K →+* Coord K I)) i j := by
  simp only [Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul, Matrix.map_apply,
    ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, zero_mul, mul_zero, add_zero,
    zero_add, hM, right_X, Matrix.mul_apply, mul_comm]

theorem right_commutator (A B : Matrix I I K) :
    ⁅right A, right B⁆ = right (A * B - B * A) := by
  apply MvPolynomial.derivation_ext
  rintro ⟨i,j⟩
  rw [Derivation.commutator_apply, right_X, right_matrix A B coordMatrix (fun _ _ => rfl),
    right_X, right_matrix B A coordMatrix (fun _ _ => rfl), right_X,
    Matrix.map_sub, Matrix.map_mul, Matrix.map_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.sub_apply]
  exact map_sub C

variable {G : Type} [LieRing G] [LieAlgebra K G]

private noncomputable def rightEnd :
    letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
    (G →ₗ⁅K⁆ Matrix I I K) → G →ₗ⁅K⁆ Module.End K (Coord K I) := by
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  intro incl
  refine
    { toFun := fun x => (right (incl x)).toLinearMap
      map_add' := ?_
      map_smul' := ?_
      map_lie' := ?_ }
  · intro x y
    rw [map_add]
    have h : right (incl x + incl y) = right (incl x) + right (incl y) := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      simp only [right_X, Derivation.add_apply, Matrix.map_add _ (map_add C),
        Matrix.mul_add, Matrix.add_apply]
    exact congrArg Derivation.toLinearMap h
  · intro c x
    rw [map_smul]
    have h : right (c • incl x) = c • right (incl x) := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      have hentry (a b : I) : (c • incl x : Matrix I I K) a b = c * incl x a b := rfl
      rw [right_X, Derivation.smul_apply, right_X, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.map_apply, hentry, map_mul]
      simp only [Algebra.smul_def, ← algebraMap_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    exact congrArg Derivation.toLinearMap h
  · intro x y
    have h : incl ⁅x, y⁆ = incl x * incl y - incl y * incl x := incl.map_lie x y
    rw [h]
    exact (congrArg Derivation.toLinearMap (right_commutator (incl x) (incl y))).symm.trans
      Derivation.commutator_coe_linear_map

private noncomputable def rep (incl : G →ₗ⁅K⁆ Matrix I I K) :
    UniversalEnvelopingAlgebra K G →ₐ[K] Module.End K (Coord K I) :=
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  UniversalEnvelopingAlgebra.lift K (rightEnd incl)

theorem rep_inc (incl : G →ₗ⁅K⁆ Matrix I I K) (x : G) (p : Coord K I) :
    rep incl (UniversalEnvelopingAlgebra.ι K x) p = right (incl x) p := by
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  change UniversalEnvelopingAlgebra.lift K (rightEnd incl) _ p = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

end VectorFields

private noncomputable def polyAction (K : Type) [Field K] (n : ℕ) :
    U K n →ₐ[K] Module.End K (VectorFields.Coord K (Index n)) :=
  letI : LieRing (Matrix (Index n) (Index n) K) := LieRing.ofAssociativeRing
  VectorFields.rep (LieAlgebra.Symplectic.sp (Fin n) K).incl

/-- The right action on the matrix coordinate ring is faithful. -/
def H1 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ),
  Function.Injective (polyAction K n)

/-- Polynomials in finite-dimensional simple subrepresentations of the right action. -/
private def simpleVectors (K : Type) [Field K] (n : ℕ) : Set (VectorFields.Coord K (Index n)) :=
  {p | ∃ (m : ℕ) (ρ : U K n →ₐ[K] Module.End K (Fin m → K))
      (f : (Fin m → K) →ₗ[K] VectorFields.Coord K (Index n)) (v : Fin m → K),
    (∀ a w, f (ρ a w) = polyAction K n a (f w)) ∧
    (∀ w : Fin m → K, w ≠ 0 → ∀ z : Fin m → K, ∃ a, ρ a w = z) ∧ f v = p}

/-- The polynomial representation is a sum of finite-dimensional simple representations. -/
def H3 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
  Submodule.span K (simpleVectors K n) = ⊤

theorem finiteSimpleSeparates (faithful : H1) (decomposition : H3) : FiniteSimpleSeparates := by
  intro K _ _ _ n hn t ht
  by_contra! h
  apply ht
  apply faithful K n
  rw [map_zero]
  apply LinearMap.ext
  intro p
  have hp : p ∈ Submodule.span K (simpleVectors K n) := by
    rw [decomposition K n hn]
    exact Submodule.mem_top
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, ρ, f, v, hf, hcyclic, rfl⟩ := hp
    have hz : ρ t = 0 := by
      by_contra hz
      obtain ⟨w, hw, z, hz'⟩ := h m ρ hz
      obtain ⟨a, ha⟩ := hcyclic w hw z
      exact hz' a ha
    rw [← hf, hz, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, hp, hq, add_zero]
  | smul c p _ hp => simp only [map_smul, hp, smul_zero]

theorem main : H1 → H2 → H3 → OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H1 :=
  fun h1 h2 h3 => of_simple (finiteSimpleSeparates h1 h3) h2

end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_Core

open MvPolynomial

namespace TypeCJets

section Words

variable {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
variable {N : ℕ} (b : Module.Basis (Fin N) K G)

abbrev U := UniversalEnvelopingAlgebra K G

abbrev inc := UniversalEnvelopingAlgebra.ι (R := K) (L := G)

noncomputable def word (w : List (Fin N)) : U (K := K) (G := G) :=
  (w.map (fun i => inc (b i))).prod

theorem word_cons (i : Fin N) (w : List (Fin N)) :
    word b (i :: w) = inc (b i) * word b w := rfl

theorem word_append (v w : List (Fin N)) :
    word b (v ++ w) = word b v * word b w := by simp [word]

theorem inc_bracket (x y : G) :
    inc (K := K) ⁅x, y⁆ = inc x * inc y - inc y * inc x := by
  let : LieRing (U (K := K) (G := G)) := LieRing.ofAssociativeRing
  exact (UniversalEnvelopingAlgebra.ι K).map_lie x y

noncomputable def words (d : ℕ) : Submodule K (U (K := K) (G := G)) :=
  Submodule.span K { z | ∃ w : List (Fin N), w.length ≤ d ∧ word b w = z }

theorem word_mem (w : List (Fin N)) {d : ℕ} (hw : w.length ≤ d) :
    word b w ∈ words b d := Submodule.subset_span ⟨w, hw, rfl⟩

theorem word_mul_mem {p q : ℕ} {u v : U (K := K) (G := G)}
    (hu : u ∈ words b p) (hv : v ∈ words b q) : u * v ∈ words b (p + q) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      rw [← word_append]
      exact word_mem b _ (by simp only [List.length_append]; omega)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact (words b _).add_mem hx hy
    | smul c x _ hx => rw [Algebra.mul_smul_comm]; exact (words b _).smul_mem c hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact (words b _).add_mem hx hy
  | smul c x _ hx => rw [Algebra.smul_mul_assoc]; exact (words b _).smul_mem c hx

theorem inc_mem (x : G) : inc x ∈ words b 1 := by
  rw [← b.sum_repr x, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  simpa only [word_cons, show word b [] = 1 from rfl, mul_one] using
    word_mem b [i] (d := 1) (by simp)

theorem exists_words (u : U (K := K) (G := G)) : ∃ d, u ∈ words b d := by
  obtain ⟨t, rfl⟩ := Quotient.exists_rep u
  change ∃ d, UniversalEnvelopingAlgebra.mkAlgHom K G t ∈ words b d
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
    refine ⟨0, ?_⟩
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact (words b 0).smul_mem c (word_mem b [] (by simp))
  | ι x => exact ⟨1, inc_mem b x⟩
  | mul u v hu hv =>
    obtain ⟨p, hp⟩ := hu
    obtain ⟨q, hq⟩ := hv
    exact ⟨p+q, by rw [map_mul]; exact word_mul_mem b hp hq⟩
  | add u v hu hv =>
    obtain ⟨p, hp⟩ := hu
    obtain ⟨q, hq⟩ := hv
    have mono : Monotone (words b) := by
      intro p q hpq
      apply Submodule.span_mono
      rintro x ⟨w, hw, rfl⟩
      exact ⟨w, hw.trans hpq, rfl⟩
    exact ⟨max p q, by
      rw [map_add]
      exact (words b _).add_mem (mono (le_max_left _ _) hp) (mono (le_max_right _ _) hq)⟩

theorem words_perm {x y : List (Fin N)} (h : x.Perm y) {d : ℕ} (hd : x.length ≤ d + 1) :
    word b x - word b y ∈ words b d := by
  induction h generalizing d with
  | nil => simp
  | cons i h ih =>
    cases d with
    | zero =>
      have hx : _ = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hd)
      have hy := h.length_eq
      rw [hx] at hy
      have h' := List.length_eq_zero_iff.mp hx
      have h'' := List.length_eq_zero_iff.mp hy.symm
      simp [h', h'']
    | succ d =>
      rw [word_cons, word_cons, ← mul_sub]
      have hgen := word_mem b [i] (d := 1) (by simp)
      have ha := word_mul_mem b hgen (ih (d := d) (Nat.le_of_succ_le_succ hd))
      simpa only [word_cons, show word b [] = 1 from rfl, mul_one, Nat.add_comm 1] using ha
  | swap x y w =>
    simp only [word_cons, ← mul_assoc, ← sub_mul]
    rw [← inc_bracket]
    have ha := word_mul_mem b (inc_mem b ⁅b y, b x⁆)
      (word_mem b w (d := d - 1) (by simp at hd; omega))
    have hlen : 1 + (d - 1) = d := by simp at hd; omega
    rwa [hlen] at ha
  | trans hxy hyz ihx ihy =>
    have hx := ihx hd
    have hy := ihy (hxy.length_eq ▸ hd)
    simpa only [sub_add_sub_cancel] using (words b d).add_mem hx hy

noncomputable def ordered (e : Fin N →₀ ℕ) : U (K := K) (G := G) :=
  word b (e.toMultiset.sort (· ≤ ·))

noncomputable def degree (e : Fin N →₀ ℕ) : ℕ := e.toMultiset.card

noncomputable def orderedSpace (d : ℕ) : Submodule K (U (K := K) (G := G)) :=
  Submodule.span K { z | ∃ e : Fin N →₀ ℕ, degree e ≤ d ∧ ordered b e = z }

theorem words_ordered (d : ℕ) : words b d ≤ orderedSpace b d := by
  induction d with
  | zero =>
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    have h : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    apply Submodule.subset_span
    exact ⟨0, by simp [degree], by simp [ordered]⟩
  | succ d ih =>
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    let e := (↑w : Multiset (Fin N)).toFinsupp
    have hms : e.toMultiset = (↑w : Multiset (Fin N)) := Multiset.toFinsupp_toMultiset _
    have hperm : w.Perm (e.toMultiset.sort (· ≤ ·)) :=
      Quotient.exact ((Multiset.sort_eq _ _).trans hms).symm
    have hd : degree e ≤ d + 1 := by simpa [degree, hms] using hw
    have hmono : orderedSpace b d ≤ orderedSpace b (d + 1) := by
      apply Submodule.span_mono
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨f, hf.trans (Nat.le_succ _), rfl⟩
    have hshort := hmono (ih (words_perm b hperm hw))
    have hmem : ordered b e ∈ orderedSpace b (d+1) :=
      Submodule.subset_span ⟨e, hd, rfl⟩
    change word b w ∈ orderedSpace b (d + 1)
    simpa only [ordered, sub_add_cancel] using (orderedSpace b (d+1)).add_mem hshort hmem

theorem coeffs (u : U (K := K) (G := G)) :
    ∃ c : (Fin N →₀ ℕ) →₀ K, c.sum (fun e k => k • ordered b e) = u := by
  obtain ⟨d, hd⟩ := exists_words b u
  apply Finsupp.mem_span_range_iff_exists_finsupp.mp
  apply (Submodule.span_mono ?_) (words_ordered b d hd)
  rintro _ ⟨a, _, rfl⟩
  exact ⟨a, rfl⟩

end Words

local instance matrixLieRing {K I : Type} [Field K] [Fintype I] [DecidableEq I] :
    LieRing (Matrix I I K) := LieRing.ofAssociativeRing

section VectorFields

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

abbrev Coord (K I : Type) [Field K] := MvPolynomial (I × I) K

noncomputable def coordMatrix : Matrix I I (Coord K I) := fun i j => X (i,j)

noncomputable def right (A : Matrix I I K) : Derivation K (Coord K I) (Coord K I) :=
  mkDerivation K fun ij => ((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) ij.1 ij.2

theorem right_X (A : Matrix I I K) (i j : I) :
    right A (X (i, j)) = ((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) i j := mkDerivation_X _ _ _

theorem right_matrix (A B : Matrix I I K) (M : Matrix I I (Coord K I))
    (hM : ∀ i j, M i j = X (i, j)) (i j : I) :
    right A ((M * B.map (C : K →+* Coord K I)) i j) =
      (((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) * B.map (C : K →+* Coord K I)) i j := by
  simp only [Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul, Matrix.map_apply,
    ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, zero_mul, mul_zero, add_zero,
    zero_add, hM, right_X, Matrix.mul_apply, mul_comm]

theorem right_commutator (A B : Matrix I I K) :
    ⁅right A, right B⁆ = right (A * B - B * A) := by
  apply MvPolynomial.derivation_ext
  rintro ⟨i,j⟩
  rw [Derivation.commutator_apply, right_X, right_matrix A B coordMatrix (fun _ _ => rfl),
    right_X, right_matrix B A coordMatrix (fun _ _ => rfl), right_X,
    Matrix.map_sub, Matrix.map_mul, Matrix.map_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.sub_apply]
  exact map_sub C

noncomputable def atOne : Coord K I →+* K := eval (fun ij => (1 : Matrix I I K) ij.1 ij.2)

noncomputable def centered (f : Matrix I I K →ₗ[K] K) : Coord K I :=
  ∑ i : I, ∑ j : I, C (f (Matrix.single i j 1)) * (X (i,j) - C ((1 : Matrix I I K) i j))

theorem eval_centered (f : Matrix I I K →ₗ[K] K) : atOne (centered f) = 0 := by
  simp [centered, atOne]

theorem eval_right_X (A : Matrix I I K) (i j : I) :
    atOne (right A (X (i,j))) = A i j := by
  simp [atOne, right_X, Matrix.mul_apply, coordMatrix, Matrix.one_apply, ite_mul]

theorem eval_right_centered (f : Matrix I I K →ₗ[K] K) (A : Matrix I I K) :
    atOne (right A (centered f)) = f A := by
  classical
  simp only [centered, map_sum, Derivation.leibniz, smul_eq_mul, map_sub,
    ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, sub_zero, zero_mul, add_zero,
    mul_zero, zero_add, map_mul, eval_right_X]
  have H : (∑ i : I, ∑ j : I, A i j • Matrix.single i j 1) = A := by
    ext i j
    simp [Matrix.single_apply, Matrix.sum_apply, ite_and, mul_ite]
  conv_rhs => rw [← H]
  have hC (c : K) : atOne (algebraMap K (Coord K I) c) = c := by
    simp [atOne, MvPolynomial.algebraMap_eq]
  simp only [map_sum, map_smul, smul_eq_mul, hC, mul_comm]

variable {G : Type} [LieRing G] [LieAlgebra K G]

noncomputable def rightEnd :
    letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
    (G →ₗ⁅K⁆ Matrix I I K) → G →ₗ⁅K⁆ Module.End K (Coord K I) := by
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  intro incl
  refine
    { toFun := fun x => (right (incl x)).toLinearMap
      map_add' := ?_
      map_smul' := ?_
      map_lie' := ?_ }
  · intro x y
    rw [map_add]
    have h : right (incl x + incl y) = right (incl x) + right (incl y) := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      simp only [right_X, Derivation.add_apply, Matrix.map_add _ (map_add C),
        Matrix.mul_add, Matrix.add_apply]
    exact congrArg Derivation.toLinearMap h
  · intro c x
    rw [map_smul]
    have h : right (c • incl x) = c • right (incl x) := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      have hentry (a b : I) : (c • incl x : Matrix I I K) a b = c * incl x a b := rfl
      rw [right_X, Derivation.smul_apply, right_X, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.map_apply, hentry, map_mul]
      simp only [Algebra.smul_def, ← algebraMap_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    exact congrArg Derivation.toLinearMap h
  · intro x y
    have h : incl ⁅x, y⁆ = incl x * incl y - incl y * incl x := incl.map_lie x y
    rw [h]
    exact (congrArg Derivation.toLinearMap (right_commutator (incl x) (incl y))).symm.trans
      Derivation.commutator_coe_linear_map

noncomputable def rep (incl : G →ₗ⁅K⁆ Matrix I I K) :
    U (K := K) (G := G) →ₐ[K] Module.End K (Coord K I) :=
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  UniversalEnvelopingAlgebra.lift K (rightEnd incl)

theorem rep_inc (incl : G →ₗ⁅K⁆ Matrix I I K) (x : G) (p : Coord K I) :
    rep incl (inc x) p = right (incl x) p := by
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  change UniversalEnvelopingAlgebra.lift K (rightEnd incl) _ p = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

end VectorFields


section Jets

variable {K I G : Type} [Field K] [Fintype I] [DecidableEq I]
variable [LieRing G] [LieAlgebra K G]
variable {N : ℕ} (b : Module.Basis (Fin N) K G) (incl : G →ₗ⁅K⁆ Matrix I I K)

theorem word_jet (ell : Coord K I) (he : atOne ell = 0)
    (w : List (Fin N)) (d : ℕ) (hd : w.length ≤ d) :
    ∃ p : Coord K I, rep incl (word b w) (ell ^ d) = ell ^ (d - w.length) * p ∧
      atOne p = (d.descFactorial w.length : K) *
        (w.map fun i => atOne (right (incl (b i)) ell)).prod := by
  induction w with
  | nil =>
    exact ⟨1, by simp [word], by simp [atOne]⟩
  | cons i w ih =>
    obtain ⟨p, hp, hpe⟩ := ih (by simpa using Nat.le_of_succ_le hd)
    let D := right (incl (b i))
    let r := d - w.length
    have hr : r = (r - 1) + 1 := by simp only [r, List.length_cons] at hd ⊢; omega
    have hr' : d - (i :: w).length = r - 1 := by simp only [r, List.length_cons]; omega
    refine ⟨ell * D p + (r : Coord K I) * D ell * p, ?_, ?_⟩
    · rw [word_cons, map_mul, Module.End.mul_apply, hp, rep_inc, hr']
      change D (ell ^ r * p) = _
      rw [D.leibniz, D.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hpow : ell ^ r = ell ^ (r - 1) * ell := by
        conv_lhs => rw [hr, pow_succ]
      rw [hpow]
      ring
    · simp only [map_add, map_mul, he, zero_mul, zero_add, map_natCast, hpe,
        List.length_cons, List.map_cons, List.prod_cons, Nat.descFactorial_succ, Nat.cast_mul]
      ring

theorem multiset_eval (l : Fin N → K) (e : Fin N →₀ ℕ) :
    (e.toMultiset.map l).prod = eval l (monomial e 1) := by
  induction e using Finsupp.induction with
  | zero => simp
  | single_add i n f _ _ ih =>
    rw [add_comm (Finsupp.single i n), Finsupp.toMultiset_add, Multiset.map_add,
      Multiset.prod_add, monomial_add_single, map_mul, map_pow, eval_X, ← ih,
      Finsupp.toMultiset_single]
    have hmap : (Multiset.map l (n • ({i} : Multiset (Fin N)))) =
        n • Multiset.map l {i} :=
      (Multiset.mapAddMonoidHom l).map_nsmul _ _
    rw [hmap, Multiset.prod_nsmul]
    simp

theorem eval_ordered_jet (f : Matrix I I K →ₗ[K] K) (l : Fin N → K)
    (hl : ∀ i, f (incl (b i)) = l i) (e : Fin N →₀ ℕ) (d : ℕ) (hd : degree e ≤ d) :
    atOne (rep incl (ordered b e) ((centered f) ^ d)) =
      if degree e = d then (d.factorial : K) * eval l (monomial e 1) else 0 := by
  classical
  let w := e.toMultiset.sort (· ≤ ·)
  have hlen : w.length = degree e := by
    change w.length = e.toMultiset.card
    rw [← Multiset.coe_card, Multiset.sort_eq]
  obtain ⟨p, hp, hpe⟩ := word_jet b incl (centered f) (eval_centered f) w d (hlen ▸ hd)
  change atOne (rep incl (word b w) ((centered f) ^ d)) = _
  rw [hp, map_mul, map_pow, eval_centered, hlen]
  by_cases he : degree e = d
  · rw [if_pos he, he, Nat.sub_self, pow_zero, one_mul, hpe, hlen, he, Nat.descFactorial_self]
    congr 1
    simp only [eval_right_centered, hl]
    have hm : (w.map l).prod = (e.toMultiset.map l).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq]
    rw [hm, multiset_eval]
  · have hz : d - degree e ≠ 0 := by omega
    rw [if_neg he, zero_pow hz, zero_mul]

include b in
theorem rep_injective [CharZero K] (hincl : Function.Injective incl) :
    Function.Injective (rep incl) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨c, hc⟩ := coeffs b u
  by_contra hne
  have hcs : c.support.Nonempty := by
    by_contra h
    have hz : c = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    exact hne (by simpa [hz] using hc.symm)
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image c.support degree hcs
  let d := degree a
  let p : MvPolynomial (Fin N) K := ∑ f ∈ c.support.filter (fun f => degree f = d),
    monomial f (c f)
  obtain ⟨retract, hretract⟩ :=
    incl.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hincl)
  have hp : p = 0 := by
    apply MvPolynomial.funext
    intro l
    let f : Matrix I I K →ₗ[K] K := (Finsupp.linearCombination K l).comp
      (b.repr.toLinearMap.comp retract)
    have hf (i : Fin N) : f (incl (b i)) = l i := by
      have hl : retract (incl (b i)) = b i :=
        LinearMap.congr_fun hretract (b i)
      change Finsupp.linearCombination K l (b.repr (retract (incl (b i)))) = l i
      rw [hl, b.repr_self]
      simp
    have hz : atOne (rep incl u ((centered f)^d)) = 0 := by simp [hu, atOne]
    rw [← hc, Finsupp.sum] at hz
    have hC (a : K) (q : Coord K I) : atOne (a • q) = a * atOne q := by
      simp [atOne, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hC] at hz
    have hsum : (d.factorial : K) * eval l p = 0 := by
      rw [← hz]
      simp only [p, map_sum, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      rw [eval_ordered_jet b incl f l hf e d (hmax e he)]
      split_ifs <;> simp [eval_monomial] <;> ring
    simpa only [map_zero] using (mul_eq_zero.mp hsum).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  have hpa : p.coeff a = c a := by
    simp [p, coeff_sum, d, ha]
  exact (Finsupp.mem_support_iff.mp ha) (by rw [← hpa, hp, coeff_zero])

end Jets


theorem faithful : OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_Core.H1 := by
  intro K _ _ n
  let L := LieAlgebra.Symplectic.sp (Fin n) K
  exact rep_injective (Module.finBasis K L) L.incl Subtype.val_injective

end TypeCJets

namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2

open scoped Matrix

abbrev Index (n : ℕ) := Fin n ⊕ Fin n

def height {n : ℕ} : Index n → ℤ :=
  Sum.elim (fun i => (n : ℤ) - i.val) (fun i => (i.val : ℤ) - n)

theorem height_injective (n : ℕ) : Function.Injective (@height n) := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      apply congrArg Sum.inl (Fin.ext _)
      change (n : ℤ) - i.val = (n : ℤ) - j.val at hij
      omega
    | inr j =>
      change (n : ℤ) - i.val = (j.val : ℤ) - n at hij
      omega
  | inr i =>
    cases j with
    | inl j =>
      change (i.val : ℤ) - n = (n : ℤ) - j.val at hij
      omega
    | inr j =>
      apply congrArg Sum.inr (Fin.ext _)
      change (i.val : ℤ) - n = (j.val : ℤ) - n at hij
      omega

abbrev L (K : Type) [Field K] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) K

abbrev U (K : Type) [Field K] (n : ℕ) := UniversalEnvelopingAlgebra K (L K n)

def supported {K : Type} [Field K] {n : ℕ} (d : ℤ)
    (A : Matrix (Index n) (Index n) K) : Prop :=
  ∀ i j, height i - height j < d → A i j = 0

theorem mul_supported {K : Type} [Field K] {n : ℕ} {d e : ℤ}
    {A B : Matrix (Index n) (Index n) K}
    (hA : supported d A) (hB : supported e B) : supported (d + e) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : height i - height k < d
  · rw [hA i k hk, zero_mul]
  · rw [hB k j (by omega), mul_zero]

def borel (K : Type) [Field K] (n : ℕ) : LieSubalgebra K (L K n) where
  carrier := { a | supported 0 a.val }
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro a b ha hb i j hij
    change a.val i j + b.val i j = 0
    rw [ha i j hij, hb i j hij, add_zero]
  smul_mem' := by
    intro c a ha i j hij
    change c * a.val i j = 0
    rw [ha i j hij, mul_zero]
  lie_mem' := by
    intro a b ha hb i j hij
    change (a.val * b.val) i j - (b.val * a.val) i j = 0
    rw [mul_supported ha hb i j (by omega), mul_supported hb ha i j (by omega), sub_zero]

def H2 : Prop := ∀ (K : Type) [Field K] (n : ℕ), LieAlgebra.IsSolvable (borel K n)

private theorem derived_support {K : Type} [Field K] {n : ℕ}
    (d : ℕ) (a : borel K n) (ha : a ∈ LieAlgebra.derivedSeries K (borel K n) d) :
    supported (d : ℤ) a.val.val := by
  induction d generalizing a with
  | zero => exact a.property
  | succ d ih =>
    change a ∈ LieAlgebra.derivedSeriesOfIdeal K (borel K n) (d + 1) ⊤ at ha
    rw [LieAlgebra.derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at ha
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      intro i j hij
      have hX := ih x hx
      have hY := ih y hy
      change (x.val.val * y.val.val) i j - (y.val.val * x.val.val) i j = 0
      by_cases hd : d = 0
      · subst d
        by_cases hij' : height i - height j < 0
        · rw [mul_supported hX hY i j (by omega), mul_supported hY hX i j (by omega), sub_zero]
        have hEq : i = j := height_injective n (by omega)
        subst j
        have diag (A B : Matrix (Index n) (Index n) K)
            (hA : supported 0 A) (hB : supported 0 B) :
            (A * B) i i = A i i * B i i := by
          rw [Matrix.mul_apply, Finset.sum_eq_single i]
          · intro k _ hki
            by_cases hk : height i < height k
            · rw [hA i k (by omega), zero_mul]
            · have hne : height k ≠ height i := fun hm => hki (height_injective n hm)
              rw [hB k i (by omega), mul_zero]
          · simp
        rw [diag _ _ hX hY, diag _ _ hY hX, mul_comm, sub_self]
      · rw [mul_supported hX hY i j (by omega), mul_supported hY hX i j (by omega), sub_zero]
    | zero => intro i j _; rfl
    | add x y _ _ hx hy =>
      intro i j hij
      change x.val.val i j + y.val.val i j = 0
      rw [hx i j hij, hy i j hij, add_zero]
    | smul c x _ hx =>
      intro i j hij
      change c * x.val.val i j = 0
      rw [hx i j hij, mul_zero]

theorem prove_H2 : H2 := by
  intro K _ n
  apply LieAlgebra.IsSolvable.mk (R := K) (k := 2 * n + 1)
  apply le_antisymm _ bot_le
  intro a ha
  have hs := derived_support (2 * n + 1) a ha
  change a = 0
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  apply hs
  cases i <;> cases j <;> change _ at * <;> simp only [height, Sum.elim_inl, Sum.elim_inr] <;> omega

end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2

namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

abbrev Index (n : ℕ) := Fin n ⊕ Fin n
abbrev L (K : Type) [Field K] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) K
abbrev U (K : Type) [Field K] (n : ℕ) := UniversalEnvelopingAlgebra K (L K n)

namespace VectorFields

open MvPolynomial

local instance matrixLieRing {K I : Type} [Field K] [Fintype I] [DecidableEq I] :
    LieRing (Matrix I I K) := LieRing.ofAssociativeRing

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

abbrev Coord (K I : Type) [Field K] := MvPolynomial (I × I) K

noncomputable def coordMatrix : Matrix I I (Coord K I) := fun i j => X (i,j)

noncomputable def right (A : Matrix I I K) : Derivation K (Coord K I) (Coord K I) :=
  mkDerivation K fun ij => ((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) ij.1 ij.2

theorem right_X (A : Matrix I I K) (i j : I) :
    right A (X (i, j)) = ((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) i j := mkDerivation_X _ _ _

theorem right_matrix (A B : Matrix I I K) (M : Matrix I I (Coord K I))
    (hM : ∀ i j, M i j = X (i, j)) (i j : I) :
    right A ((M * B.map (C : K →+* Coord K I)) i j) =
      (((coordMatrix : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) * B.map (C : K →+* Coord K I)) i j := by
  simp only [Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul, Matrix.map_apply,
    ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, zero_mul, mul_zero, add_zero,
    zero_add, hM, right_X, Matrix.mul_apply, mul_comm]

theorem right_commutator (A B : Matrix I I K) :
    ⁅right A, right B⁆ = right (A * B - B * A) := by
  apply MvPolynomial.derivation_ext
  rintro ⟨i,j⟩
  rw [Derivation.commutator_apply, right_X, right_matrix A B coordMatrix (fun _ _ => rfl),
    right_X, right_matrix B A coordMatrix (fun _ _ => rfl), right_X,
    Matrix.map_sub, Matrix.map_mul, Matrix.map_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.sub_apply]
  exact map_sub C

variable {G : Type} [LieRing G] [LieAlgebra K G]

noncomputable def rightEnd :
    letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
    (G →ₗ⁅K⁆ Matrix I I K) → G →ₗ⁅K⁆ Module.End K (Coord K I) := by
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  intro incl
  refine
    { toFun := fun x => (right (incl x)).toLinearMap
      map_add' := ?_
      map_smul' := ?_
      map_lie' := ?_ }
  · intro x y
    rw [map_add]
    have h : right (incl x + incl y) = right (incl x) + right (incl y) := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      simp only [right_X, Derivation.add_apply, Matrix.map_add _ (map_add C),
        Matrix.mul_add, Matrix.add_apply]
    exact congrArg Derivation.toLinearMap h
  · intro c x
    rw [map_smul]
    have h : right (c • incl x) = c • right (incl x) := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      have hentry (a b : I) : (c • incl x : Matrix I I K) a b = c * incl x a b := rfl
      rw [right_X, Derivation.smul_apply, right_X, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.map_apply, hentry, map_mul]
      simp only [Algebra.smul_def, ← algebraMap_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    exact congrArg Derivation.toLinearMap h
  · intro x y
    have h : incl ⁅x, y⁆ = incl x * incl y - incl y * incl x := incl.map_lie x y
    rw [h]
    exact (congrArg Derivation.toLinearMap (right_commutator (incl x) (incl y))).symm.trans
      Derivation.commutator_coe_linear_map

noncomputable def rep (incl : G →ₗ⁅K⁆ Matrix I I K) :
    UniversalEnvelopingAlgebra K G →ₐ[K] Module.End K (Coord K I) :=
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  UniversalEnvelopingAlgebra.lift K (rightEnd incl)

theorem rep_inc (incl : G →ₗ⁅K⁆ Matrix I I K) (x : G) (p : Coord K I) :
    rep incl (UniversalEnvelopingAlgebra.ι K x) p = right (incl x) p := by
  letI : LieRing (Module.End K (Coord K I)) := LieRing.ofAssociativeRing
  change UniversalEnvelopingAlgebra.lift K (rightEnd incl) _ p = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

end VectorFields

noncomputable def polyAction (K : Type) [Field K] (n : ℕ) :
    U K n →ₐ[K] Module.End K (VectorFields.Coord K (Index n)) :=
  letI : LieRing (Matrix (Index n) (Index n) K) := LieRing.ofAssociativeRing
  VectorFields.rep (LieAlgebra.Symplectic.sp (Fin n) K).incl

/-- The right action on the matrix coordinate ring is faithful. -/
def H1 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ),
  Function.Injective (polyAction K n)

/-- Polynomials in finite-dimensional simple subrepresentations of the right action. -/
def simpleVectors (K : Type) [Field K] (n : ℕ) : Set (VectorFields.Coord K (Index n)) :=
  {p | ∃ (m : ℕ) (ρ : U K n →ₐ[K] Module.End K (Fin m → K))
      (f : (Fin m → K) →ₗ[K] VectorFields.Coord K (Index n)) (v : Fin m → K),
    (∀ a w, f (ρ a w) = polyAction K n a (f w)) ∧
    (∀ w : Fin m → K, w ≠ 0 → ∀ z : Fin m → K, ∃ a, ρ a w = z) ∧ f v = p}

/-- The polynomial representation is a sum of finite-dimensional simple representations. -/
def H3 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
  Submodule.span K (simpleVectors K n) = ⊤


end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

namespace TensorModels

open scoped Matrix Kronecker
open MvPolynomial

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

abbrev Words (I : Type) : ℕ → Type
  | 0 => Unit
  | d + 1 => (I × I) × Words I d

instance (d : ℕ) : Fintype (Words I d) := by
  induction d with
  | zero => exact (inferInstance : Fintype Unit)
  | succ d ih =>
    letI := ih
    exact (inferInstance : Fintype ((I × I) × Words I d))

instance (d : ℕ) : DecidableEq (Words I d) := by
  induction d with
  | zero => exact (inferInstance : DecidableEq Unit)
  | succ d ih =>
    letI := ih
    exact (inferInstance : DecidableEq ((I × I) × Words I d))

def actionMatrix (A : Matrix I I K) (d : ℕ) : Matrix (Words I d) (Words I d) K :=
  match d with
  | 0 => 0
  | d + 1 =>
    ((1 : Matrix I I K) ⊗ₖ A) ⊗ₖ (1 : Matrix (Words I d) (Words I d) K) +
      (1 : Matrix (I × I) (I × I) K) ⊗ₖ actionMatrix A d

theorem action_succ (A : Matrix I I K) (d : ℕ) :
    actionMatrix A (d+1) =
      ((1 : Matrix I I K) ⊗ₖ A) ⊗ₖ (1 : Matrix (Words I d) (Words I d) K) +
        (1 : Matrix (I × I) (I × I) K) ⊗ₖ actionMatrix A d := rfl

theorem action_add (A B : Matrix I I K) (d : ℕ) :
    actionMatrix (A + B) d = actionMatrix A d + actionMatrix B d := by
  induction d with
  | zero => simp [actionMatrix]
  | succ d ih =>
    simp only [action_succ, ih, Matrix.kronecker_add, Matrix.add_kronecker]
    abel

theorem action_smul (c : K) (A : Matrix I I K) (d : ℕ) :
    actionMatrix (c • A) d = c • actionMatrix A d := by
  induction d with
  | zero => simp [actionMatrix]
  | succ d ih =>
    rw [action_succ, action_succ, ih, Matrix.kronecker_smul, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_add]

theorem action_bracket (A B : Matrix I I K) (d : ℕ) :
    actionMatrix (A * B - B * A) d =
      actionMatrix A d * actionMatrix B d - actionMatrix B d * actionMatrix A d := by
  induction d with
  | zero => simp [actionMatrix]
  | succ d ih =>
    have kl {J J' : Type} (X Y : Matrix J J K) (Z : Matrix J' J' K) :
        (X - Y) ⊗ₖ Z = X ⊗ₖ Z - Y ⊗ₖ Z := by
      ext i j
      simp [Matrix.kronecker_apply, sub_mul]
    have kr {J J' : Type} (X : Matrix J J K) (Y Z : Matrix J' J' K) :
        X ⊗ₖ (Y - Z) = X ⊗ₖ Y - X ⊗ₖ Z := by
      ext i j
      simp [Matrix.kronecker_apply, mul_sub]
    simp only [action_succ, ih, kl, kr, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    abel

theorem action_transpose (A : Matrix I I K) (d : ℕ) :
    actionMatrix Aᵀ d = (actionMatrix A d)ᵀ := by
  induction d with
  | zero => simp [actionMatrix]
  | succ d ih =>
    simp only [action_succ, ih, Matrix.transpose_add, Matrix.kronecker,
      ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

theorem action_map {F : Type} [Field F] (f : K →+* F) (A : Matrix I I K) (d : ℕ) :
    actionMatrix (A.map f) d = (actionMatrix A d).map f := by
  induction d with
  | zero => simp [actionMatrix]
  | succ d ih =>
    have kmap {J J' : Type} (A : Matrix J J K) (B : Matrix J' J' K) :
        (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
      ext i j
      simp [Matrix.kronecker_apply]
    simp only [action_succ, ih, Matrix.map_add _ (map_add f), kmap,
      Matrix.map_one _ (map_zero f) (map_one f)]

local instance matrixLieRing {R J : Type} [Field R] [Fintype J] [DecidableEq J] :
    LieRing (Matrix J J R) := LieRing.ofAssociativeRing

variable {G : Type} [LieRing G] [LieAlgebra K G]

def tensorLie (incl : G →ₗ⁅K⁆ Matrix I I K) (d : ℕ) :
    G →ₗ⁅K⁆ Matrix (Words I d) (Words I d) K where
  toFun x := actionMatrix (incl x) d
  map_add' x y := by rw [map_add, action_add]
  map_smul' c x := by rw [map_smul, action_smul]; rfl
  map_lie' {x y} := by
    change actionMatrix (incl ⁅x, y⁆) d = _
    rw [show incl ⁅x, y⁆ = incl x * incl y - incl y * incl x from incl.map_lie x y]
    exact action_bracket _ _ _

noncomputable def tensorRep (incl : G →ₗ⁅K⁆ Matrix I I K) (d : ℕ) :
    UniversalEnvelopingAlgebra K G →ₐ[K] Matrix (Words I d) (Words I d) K :=
  UniversalEnvelopingAlgebra.lift K (tensorLie incl d)

theorem tensorRep_inc (incl : G →ₗ⁅K⁆ Matrix I I K) (d : ℕ) (x : G) :
    tensorRep incl d (UniversalEnvelopingAlgebra.ι K x) = actionMatrix (incl x) d := by
  unfold tensorRep
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

noncomputable def wordPoly : (d : ℕ) → Words I d → OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.Coord K I
  | 0, _ => 1
  | d + 1, w => X w.1 * wordPoly d w.2

noncomputable def toPoly (d : ℕ) : (Words I d → K) →ₗ[K] OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.Coord K I :=
  Fintype.linearCombination K (wordPoly d)

theorem toPoly_single (d : ℕ) (w : Words I d) :
    toPoly d (Pi.single w 1) = (wordPoly d w : OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.Coord K I) := by
  simp [toPoly, Fintype.linearCombination_apply_single]

def WordRule (K I : Type) [Field K] [Fintype I] [DecidableEq I] : Prop :=
  ∀ (A : Matrix I I K) (d : ℕ) (w : Words I d),
    OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.right A (wordPoly d w) = toPoly d (fun r => actionMatrix A d r w)

theorem tensor_intertwine (hword : WordRule K I) (incl : G →ₗ⁅K⁆ Matrix I I K) (d : ℕ)
    (a : UniversalEnvelopingAlgebra K G) (v : Words I d → K) :
    toPoly d ((tensorRep incl d a) *ᵥ v) = OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.rep incl a (toPoly d v) := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep a
  change toPoly d (tensorRep incl d (UniversalEnvelopingAlgebra.mkAlgHom K G a) *ᵥ v) =
    OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.rep incl (UniversalEnvelopingAlgebra.mkAlgHom K G a) (toPoly d v)
  induction a using TensorAlgebra.induction generalizing v with
  | algebraMap c =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply]
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, map_smul]
  | ι x =>
    rw [show UniversalEnvelopingAlgebra.mkAlgHom K G (TensorAlgebra.ι K x) =
      UniversalEnvelopingAlgebra.ι K x from rfl, tensorRep_inc, OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.rep_inc]
    have heq :
        (toPoly (K := K) d).comp (actionMatrix (incl x) d).mulVecLin =
          (OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.right (incl x)).toLinearMap.comp (toPoly d) := by
      apply (Pi.basisFun K (Words I d)).ext
      intro w
      simp only [Pi.basisFun_apply, LinearMap.comp_apply, toPoly_single,
        Matrix.mulVecLin_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
      change toPoly d (fun i => actionMatrix (incl x) d i w) =
        OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.right (incl x) (wordPoly d w)
      exact (hword (incl x) d w).symm
    exact LinearMap.congr_fun heq v
  | mul a b ha hb =>
    simp only [map_mul, ← Matrix.mulVec_mulVec, Module.End.mul_apply, ha, hb]
  | add a b ha hb =>
    simp only [map_add, Matrix.add_mulVec, LinearMap.add_apply, ha, hb]

end TensorModels



namespace RationalMatrixActions

open scoped Matrix

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [CharZero K]

theorem trace_smul_mul {F : Type} [Field F] (c : F) (A B : Matrix I I F) :
    Matrix.trace ((c • A) * B) = c * Matrix.trace (A * B) := by
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem trace_mul_smul {F : Type} [Field F] (c : F) (A B : Matrix I I F) :
    Matrix.trace (A * (c • B)) = c * Matrix.trace (A * B) := by
  rw [Matrix.trace_mul_comm, trace_smul_mul, Matrix.trace_mul_comm]

theorem trace_map {F E : Type} [Field F] [Field E] (f : F →+* E) (M : Matrix I I F) :
    Matrix.trace (M.map f) = f (Matrix.trace M) := by simp [Matrix.trace]

theorem semisimple_of_rational_form (A : Subalgebra K (Matrix I I K))
    (B : Subalgebra ℚ (Matrix I I ℚ))
    (hB : ∀ b : B, (∀ c : B, Matrix.trace (b.val * c.val) = 0) → b = 0)
    (hinc : ∀ b : B, b.val.map (algebraMap ℚ K) ∈ A)
    (hspan : A.toSubmodule ≤ Submodule.span K (Set.range fun b : B =>
      b.val.map (algebraMap ℚ K))) : IsSemisimpleRing A := by
  classical
  let N := Fin (Module.finrank ℚ B)
  let b : Module.Basis N ℚ B := Module.finBasis ℚ B
  let g : Matrix N N ℚ := fun i j => Matrix.trace ((b i).val * (b j).val)
  have hg : g.det ≠ 0 := by
    apply Matrix.separatingLeft_iff_det_ne_zero.mp
    apply Matrix.separatingLeft_iff_forall_vecMul_eq_zero.mpr
    intro v hv
    let t : B := ∑ i, v i • b i
    have htrace (j : N) : Matrix.trace (t.val * (b j).val) = 0 := by
      have hh := congrFun hv j
      change ∑ i, v i * Matrix.trace ((b i).val * (b j).val) = 0 at hh
      change Matrix.trace ((B.val (∑ i, v i • b i)) * (b j).val) = 0
      rw [map_sum, Matrix.sum_mul, Matrix.trace_sum]
      simpa only [map_smul, Subalgebra.val_apply, trace_smul_mul] using hh
    have ht : t = 0 := by
      apply hB
      intro c
      rw [← b.sum_repr c]
      change Matrix.trace (t.val * B.val (∑ i, b.repr c i • b i)) = 0
      rw [map_sum, Matrix.mul_sum, Matrix.trace_sum]
      simp only [map_smul, Subalgebra.val_apply, trace_mul_smul, htrace, mul_zero,
        Finset.sum_const_zero]
    apply b.equivFun.symm.injective
    rw [map_zero, b.equivFun_symm_apply]
    exact ht
  have hgK : (g.map (algebraMap ℚ K)).det ≠ 0 := by
    change ((algebraMap ℚ K).mapMatrix g).det ≠ 0
    rw [← RingHom.map_det]
    simpa only [map_zero] using (algebraMap ℚ K).injective.ne hg
  let v (i : N) : Matrix I I K := (b i).val.map (algebraMap ℚ K)
  have hbspan : A.toSubmodule ≤ Submodule.span K (Set.range v) := by
    refine hspan.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, rfl⟩
    have hx : x.val.map (algebraMap ℚ K) = ∑ i, (algebraMap ℚ K (b.repr x i)) • v i := by
      conv_lhs => rw [← b.sum_repr x]
      ext i j
      change algebraMap ℚ K ((B.val (∑ k, b.repr x k • b k)) i j) = _
      simp only [map_sum, Subalgebra.val_apply, Subalgebra.coe_smul, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, map_mul, v, Matrix.map_apply]
    change x.val.map (algebraMap ℚ K) ∈ Submodule.span K (Set.range v)
    rw [hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)
  letI : IsArtinianRing A := isArtinian_of_tower K inferInstance
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  apply le_antisymm _ bot_le
  intro a ha
  obtain ⟨x, hx⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp (hbspan a.property)
  let z : N → K := x
  have hre : ∑ i, z i • v i = a.val := by
    rw [Finsupp.sum_fintype x (fun i z => z • v i) (fun i => zero_smul K (v i))] at hx
    exact hx
  have hn (j : N) : IsNilpotent (a.val * v j) := by
    let c : A := ⟨v j, hinc (b j)⟩
    have hac : a * c ∈ Ring.jacobson A := Ideal.mul_mem_right _ _ ha
    obtain ⟨d, hd⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    have hh := Ideal.pow_mem_pow hac d
    rw [Ideal.jacobson_bot] at hd
    rw [hd] at hh
    have ha0 : (a * c) ^ d = 0 := hh
    exact ⟨d, by
      have eq := congrArg (fun a : A => a.val) ha0
      simpa [c, Subalgebra.coe_pow] using eq⟩
  have hvec : z ᵥ* (g.map (algebraMap ℚ K)) = 0 := by
    apply _root_.funext
    intro j
    have hz := (Matrix.isNilpotent_trace_of_isNilpotent (hn j)).eq_zero
    rw [← hre, Matrix.sum_mul, Matrix.trace_sum] at hz
    have he (i : N) : Matrix.trace (v i * v j) = algebraMap ℚ K (g i j) := by
      change Matrix.trace ((b i).val.map (algebraMap ℚ K) *
        (b j).val.map (algebraMap ℚ K)) = _
      rw [← Matrix.map_mul, trace_map]
      try rfl
    simpa only [Matrix.vecMul, dotProduct, Pi.zero_apply, Matrix.map_apply,
      trace_smul_mul, he] using hz
  have hz := Matrix.eq_zero_of_vecMul_eq_zero hgK hvec
  have hza : a.val = 0 := by rw [← hre, hz]; simp
  exact Subtype.ext hza

end RationalMatrixActions

namespace SymplecticTensorForms

open scoped Matrix Kronecker
open TensorModels RationalMatrixActions

local instance matrixLieRing {K I : Type} [Field K] [Fintype I] [DecidableEq I] :
    LieRing (Matrix I I K) := LieRing.ofAssociativeRing

variable {K : Type} [Field K] [CharZero K] {n : ℕ}
abbrev S (K : Type) [Field K] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) K
abbrev J (n : ℕ) := Fin n ⊕ Fin n

theorem block_symplectic {F : Type} [Field F] (a : Matrix (J n) (J n) F) :
    a ∈ S F n ↔ a.toBlocks₁₂ᵀ = a.toBlocks₁₂ ∧
      a.toBlocks₂₁ᵀ = a.toBlocks₂₁ ∧ a.toBlocks₂₂ = -a.toBlocks₁₁ᵀ := by
  simpa only [Matrix.fromBlocks_toBlocks] using
    (OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.symplectic_blocks
      a.toBlocks₁₁ a.toBlocks₁₂ a.toBlocks₂₁ a.toBlocks₂₂)

def flip (a : S K n) : S K n := ⟨a.valᵀ, by
  obtain ⟨h₁₂, h₂₁, h₂₂⟩ := (block_symplectic a.val).mp a.property
  apply (block_symplectic _).mpr
  refine ⟨?_, ?_, ?_⟩
  · change a.val.toBlocks₂₁ᵀᵀ = a.val.toBlocks₂₁ᵀ
    rw [Matrix.transpose_transpose, h₂₁]
  · change a.val.toBlocks₁₂ᵀᵀ = a.val.toBlocks₁₂ᵀ
    rw [Matrix.transpose_transpose, h₁₂]
  · change a.val.toBlocks₂₂ᵀ = -a.val.toBlocks₁₁ᵀᵀ
    rw [h₂₂, Matrix.transpose_neg]⟩

def castLie (a : S ℚ n) : S K n := ⟨a.val.map (algebraMap ℚ K), by
  obtain ⟨h₁₂, h₂₁, h₂₂⟩ := (block_symplectic a.val).mp a.property
  apply (block_symplectic _).mpr
  refine ⟨?_, ?_, ?_⟩
  · change (a.val.toBlocks₁₂ᵀ).map (algebraMap ℚ K) = _
    exact congrArg (fun M => M.map (algebraMap ℚ K)) h₁₂
  · change (a.val.toBlocks₂₁ᵀ).map (algebraMap ℚ K) = _
    exact congrArg (fun M => M.map (algebraMap ℚ K)) h₂₁
  · change a.val.toBlocks₂₂.map (algebraMap ℚ K) = -a.val.toBlocks₁₁ᵀ.map (algebraMap ℚ K)
    rw [h₂₂, Matrix.map_neg _ (map_neg _) ]⟩

def symPart {F : Type} [Field F] (B : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F := fun i j => if i ≤ j then B i j else B j i

theorem symPart_transpose {F : Type} [Field F] (B : Matrix (Fin n) (Fin n) F) :
    (symPart B)ᵀ = symPart B := by
  ext i j
  change (if j ≤ i then B j i else B i j) = (if i ≤ j then B i j else B j i)
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.le, not_le_of_gt h]
  · rfl
  · simp [h.le, not_le_of_gt h]

def project {F : Type} [Field F] (A : Matrix (J n) (J n) F) : S F n :=
  ⟨Matrix.fromBlocks A.toBlocks₁₁ (symPart A.toBlocks₁₂) (symPart A.toBlocks₂₁)
    (-A.toBlocks₁₁ᵀ),
    (OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.symplectic_blocks _ _ _ _).mpr
      ⟨symPart_transpose _, symPart_transpose _, rfl⟩⟩

def projectLinear {F : Type} [Field F] :
    Matrix (J n) (J n) F →ₗ[F] S F n where
  toFun := project
  map_add' A B := by
    apply Subtype.ext
    ext i j
    cases i <;> cases j <;> simp [project, symPart, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁] <;> (first | (split <;> rfl) | abel)
  map_smul' c A := by
    apply Subtype.ext
    ext i j
    cases i <;> cases j <;> simp [project, symPart, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, smul_neg] <;> split <;> rfl

theorem project_self (a : S K n) : projectLinear a.val = a := by
  obtain ⟨h₁₂, h₂₁, h₂₂⟩ := (block_symplectic a.val).mp a.property
  apply Subtype.ext
  have hs (B : Matrix (Fin n) (Fin n) K) (hB : Bᵀ = B) : symPart B = B := by
    ext i j
    change (if i ≤ j then B i j else B j i) = B i j
    split
    · rfl
    · exact congrFun (congrFun hB i) j
  change Matrix.fromBlocks _ (symPart _) (symPart _) _ = a.val
  rw [hs _ h₁₂, hs _ h₂₁, ← h₂₂, Matrix.fromBlocks_toBlocks]

theorem project_map (A : Matrix (J n) (J n) ℚ) :
    project (A.map (algebraMap ℚ K)) = castLie (project A) := by
  apply Subtype.ext
  ext i j
  cases i <;> cases j <;> simp [project, castLie, symPart, Matrix.toBlocks₁₁,
    Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, map_neg] <;> split <;> rfl

theorem span_cast (a : S K n) : a ∈ Submodule.span K (Set.range (castLie : S ℚ n → S K n)) := by
  classical
  have hsum : (∑ i : J n, ∑ j : J n, a.val i j • Matrix.single i j 1) = a.val := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.single_apply, Matrix.sum_apply, ite_and]
  rw [← project_self a, ← hsum, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨project (Matrix.single i j 1), ?_⟩
  rw [← project_map]
  congr 1
  ext k l
  simp [Matrix.single_apply, apply_ite]

noncomputable def rho (K : Type) [Field K] (n d : ℕ) :
    UniversalEnvelopingAlgebra K (S K n) →ₐ[K] Matrix (Words (J n) d) (Words (J n) d) K :=
  tensorRep (S K n).incl d

theorem transpose_range (d : ℕ) (x : UniversalEnvelopingAlgebra K (S K n)) :
    (rho K n d x)ᵀ ∈ (rho K n d).range := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  change (rho K n d (UniversalEnvelopingAlgebra.mkAlgHom K (S K n) x))ᵀ ∈ _
  induction x using TensorAlgebra.induction with
  | algebraMap c =>
    simp only [AlgHom.commutes]
    rw [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one,
      ← Algebra.algebraMap_eq_smul_one]
    exact Subalgebra.algebraMap_mem _ c
  | ι x =>
    change (rho K n d (UniversalEnvelopingAlgebra.ι K x))ᵀ ∈ _
    rw [rho, tensorRep_inc, ← action_transpose]
    refine ⟨UniversalEnvelopingAlgebra.ι K (flip x), ?_⟩
    change tensorRep (S K n).incl d (UniversalEnvelopingAlgebra.ι K (flip x)) = _
    rw [tensorRep_inc]
    rfl
  | mul a b ha hb =>
    rw [map_mul, map_mul, Matrix.transpose_mul]
    exact Subalgebra.mul_mem _ hb ha
  | add a b ha hb =>
    rw [map_add, map_add, Matrix.transpose_add]
    exact Subalgebra.add_mem _ ha hb

theorem rat_trace_self {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℚ)
    (h : Matrix.trace (A * Aᵀ) = 0) : A = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply] at h
  ext i j
  change A i j = 0
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => mul_self_nonneg (A i j)))).mp h i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (A i j))).mp hi j (Finset.mem_univ j))

theorem cast_rho (d : ℕ) (u : UniversalEnvelopingAlgebra ℚ (S ℚ n)) :
    (rho ℚ n d u).map (algebraMap ℚ K) ∈ (rho K n d).range := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep u
  change (rho ℚ n d (UniversalEnvelopingAlgebra.mkAlgHom ℚ (S ℚ n) u)).map _ ∈ _
  induction u using TensorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rw [show (c • (1 : Matrix (Words (J n) d) (Words (J n) d) ℚ)).map
          (algebraMap ℚ K) = algebraMap ℚ K c • 1 by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
  | ι x =>
    refine ⟨UniversalEnvelopingAlgebra.ι K (castLie x), ?_⟩
    change rho K n d (UniversalEnvelopingAlgebra.ι K (castLie x)) =
      (rho ℚ n d (UniversalEnvelopingAlgebra.ι ℚ x)).map (algebraMap ℚ K)
    simp only [rho, tensorRep_inc]
    change actionMatrix (x.val.map (algebraMap ℚ K)) d =
      (actionMatrix x.val d).map (algebraMap ℚ K)
    exact action_map _ _ _
  | mul a b ha hb =>
    rw [map_mul, map_mul, Matrix.map_mul]
    exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb =>
    rw [map_add, map_add, Matrix.map_add _ (map_add _)]
    exact Subalgebra.add_mem _ ha hb

set_option maxHeartbeats 800000 in
theorem semisimple_rho (d : ℕ) : IsSemisimpleRing (rho K n d).range := by
  classical
  let A := (rho K n d).range
  let B := (rho ℚ n d).range
  apply semisimple_of_rational_form A B
  · intro b hb
    have ht : b.valᵀ ∈ B := by
      obtain ⟨u, hu⟩ := b.property
      rw [← hu]
      exact transpose_range d u
    exact Subtype.ext (rat_trace_self _ (hb ⟨b.valᵀ, ht⟩))
  · intro b
    obtain ⟨u, hu⟩ := b.property
    rw [← hu]
    exact cast_rho d u
  · let M : Submonoid (Matrix (Words (J n) d) (Words (J n) d) K) :=
      B.toSubmonoid.map (algebraMap ℚ K).mapMatrix
    have hM : (M : Set _) = Set.range fun b : B => b.val.map (algebraMap ℚ K) := by
      ext z
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨⟨b, hb⟩, rfl⟩
      · rintro ⟨b, rfl⟩
        exact ⟨b.val, b.property, rfl⟩
    rw [← hM, ← M.closure_eq, ← Algebra.adjoin_eq_span]
    intro a ha
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨u, rfl⟩ := Quotient.exists_rep u
    change rho K n d (UniversalEnvelopingAlgebra.mkAlgHom K (S K n) u) ∈ Algebra.adjoin K (M : Set _)
    induction u using TensorAlgebra.induction with
    | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
    | add a b ha hb => rw [map_add, map_add]; exact Subalgebra.add_mem _ ha hb
    | mul a b ha hb => rw [map_mul, map_mul]; exact Subalgebra.mul_mem _ ha hb
    | ι x =>
      let f : S K n →ₗ[K] Matrix (Words (J n) d) (Words (J n) d) K :=
        (tensorLie (S K n).incl d).toLinearMap
      have hfx : rho K n d (UniversalEnvelopingAlgebra.mkAlgHom K (S K n)
          (TensorAlgebra.ι K x)) = f x := by
        rw [show UniversalEnvelopingAlgebra.mkAlgHom K (S K n) (TensorAlgebra.ι K x) =
          UniversalEnvelopingAlgebra.ι K x from rfl, rho, tensorRep_inc]
        rfl
      rw [hfx]
      have hle : Submodule.span K (Set.range (castLie : S ℚ n → S K n)) ≤
          (Algebra.adjoin K (M : Set _)).toSubmodule.comap f := by
        apply Submodule.span_le.mpr
        rintro _ ⟨y, rfl⟩
        change f (castLie y) ∈ Algebra.adjoin K (M : Set _)
        apply Algebra.subset_adjoin
        refine ⟨rho ℚ n d (UniversalEnvelopingAlgebra.ι ℚ y), ⟨_, rfl⟩, ?_⟩
        rw [rho, tensorRep_inc]
        change (actionMatrix y.val d).map (algebraMap ℚ K) = _
        rw [← action_map]
        rfl
      exact hle (span_cast x)

end SymplecticTensorForms


namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

open scoped Matrix
open TensorModels SymplecticTensorForms

local instance matrixLieRing {K I : Type} [Field K] [Fintype I] [DecidableEq I] :
    LieRing (Matrix I I K) := LieRing.ofAssociativeRing

theorem simple_span_stable {K : Type} [Field K] {n : ℕ} (u : U K n)
    {p : VectorFields.Coord K (Index n)} (hp : p ∈ Submodule.span K (simpleVectors K n)) :
    polyAction K n u p ∈ Submodule.span K (simpleVectors K n) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, ρ, f, v, hf, hcyc, rfl⟩ := hp
    apply Submodule.subset_span
    exact ⟨m, ρ, f, ρ u v, hf, hcyc, hf u v⟩
  | zero => simp
  | add p q _ _ hp hq => rw [map_add]; exact (Submodule.span K (simpleVectors K n)).add_mem hp hq
  | smul c p _ hp => rw [map_smul]; exact (Submodule.span K (simpleVectors K n)).smul_mem c hp

theorem toPoly_mem_simple_span {K : Type} [Field K] [CharZero K] {n : ℕ}
    (hword : WordRule K (Index n)) (d : ℕ) (v : Words (Index n) d → K) :
    toPoly d v ∈ Submodule.span K (simpleVectors K n) := by
  classical
  let A := (rho K n d).range
  let V := Words (Index n) d → K
  let ψ : A →ₐ[K] Module.End K V := Matrix.toLinAlgEquiv'.toAlgHom.comp A.val
  letI : Module A V := Module.compHom V ψ.toRingHom
  have hsmul (a : A) (w : V) : a • w = a.val *ᵥ w :=
    Matrix.toLinAlgEquiv'_apply a.val w
  have hscalar (c : K) (w : V) : algebraMap K A c • w = c • w := by
    change ψ (algebraMap K A c) w = c • w
    rw [ψ.commutes, Module.algebraMap_end_apply]
  letI : IsSemisimpleRing A := semisimple_rho d
  let Q : Submodule A V :=
    { carrier := {w | toPoly d w ∈ Submodule.span K (simpleVectors K n)}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change toPoly d (x+y) ∈ Submodule.span K (simpleVectors K n)
        rw [map_add]
        exact (Submodule.span K (simpleVectors K n)).add_mem hx hy
      smul_mem' := by
        intro a w hw
        change toPoly d (a • w) ∈ Submodule.span K (simpleVectors K n)
        obtain ⟨u, hu⟩ := (rho K n d).rangeRestrict_surjective a
        rw [← hu, hsmul]
        change toPoly d (rho K n d u *ᵥ w) ∈ Submodule.span K (simpleVectors K n)
        rw [rho, tensor_intertwine hword]
        exact simple_span_stable u hw }
  change v ∈ Q
  have hQ : (⊤ : Submodule A V) ≤ Q := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top A V]
    apply sSup_le
    intro M hM
    letI : IsSimpleModule A M := hM
    intro w hw
    letI : Module K M := Module.compHom M (algebraMap K A)
    letI : IsScalarTower K A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    letI : SMulCommClass A K M := ⟨fun a c z => by
      change a • ((algebraMap K A c) • z) = (algebraMap K A c) • (a • z)
      rw [← mul_smul, ← mul_smul, Algebra.commutes c a]⟩
    let j : M →ₗ[K] V :=
      { toFun := Subtype.val
        map_add' := fun _ _ => rfl
        map_smul' := fun c z => hscalar c z.val }
    letI : Module.Finite K M := Module.Finite.of_injective j Subtype.val_injective
    letI : Module.Free K M := Module.Free.of_divisionRing K M
    let m := Module.finrank K M
    let e : M ≃ₗ[K] (Fin m → K) := (Module.finBasis K M).equivFun
    let π : A →ₐ[K] Module.End K M := Algebra.lsmul K K M
    let θ : Module.End K M ≃ₐ[K] Module.End K (Fin m → K) := e.conjAlgEquiv K
    let g : U K n →ₐ[K] A := (rho K n d).rangeRestrict
    have hg : Function.Surjective g := (rho K n d).rangeRestrict_surjective
    let ρ := θ.toAlgHom.comp (π.comp g)
    let f : (Fin m → K) →ₗ[K] VectorFields.Coord K (Index n) :=
      (toPoly d).comp (j.comp e.symm.toLinearMap)
    let w' : M := ⟨w, hw⟩
    change toPoly d w ∈ Submodule.span K (simpleVectors K n)
    apply Submodule.subset_span
    refine ⟨m, ρ, f, e w', ?_, ?_, ?_⟩
    · intro a z
      have hρ : e.symm (ρ a z) = π (g a) (e.symm z) := by
        simp [ρ, θ]
      change toPoly d ((e.symm (ρ a z) : M).val) = polyAction K n a (toPoly d ((e.symm z : M).val))
      rw [hρ]
      change toPoly d (g a • (e.symm z : M).val) = _
      rw [hsmul]
      exact tensor_intertwine hword (LieAlgebra.Symplectic.sp (Fin n) K).incl d a _
    · intro z hz y
      have hz' : e.symm z ≠ 0 := by simpa using hz
      obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective (R := A) (M := M)
        hz' (e.symm y)
      obtain ⟨u, hu⟩ := hg a
      refine ⟨u, ?_⟩
      have hact : ρ u z = e (LinearMap.toSpanSingleton A M (e.symm z) (g u)) := rfl
      rw [hact, hu, ha, e.apply_symm_apply]
    · rw [show f (e w') = toPoly d (j (e.symm (e w'))) from rfl, e.symm_apply_apply]
      rfl
  exact hQ Submodule.mem_top

theorem prove_H3
    (wordRule : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), WordRule K (Index n)) : H3 := by
  intro K _ _ _ n _
  apply top_unique
  let T : Set (VectorFields.Coord K (Index n)) :=
    {p | ∃ (d : ℕ) (w : Words (Index n) d), wordPoly d w = p}
  have hT : T ⊆ Submodule.span K (simpleVectors K n) := by
    rintro _ ⟨d, w, rfl⟩
    rw [← toPoly_single]
    exact toPoly_mem_simple_span (wordRule K n) d _
  apply le_trans _ (Submodule.span_le.mpr hT)
  have mem (p : VectorFields.Coord K (Index n)) : p ∈ Submodule.span K T := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one]
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨0, (), rfl⟩
    | add a b ha hb => exact (Submodule.span K T).add_mem ha hb
    | mul_X a i ha =>
      induction ha using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨d, w, rfl⟩ := hp
        exact Submodule.subset_span ⟨d+1, (i,w), mul_comm _ _⟩
      | zero => simp
      | add p q _ _ hp hq => rw [add_mul]; exact (Submodule.span K T).add_mem hp hq
      | smul c p _ hp => rw [smul_mul_assoc]; exact (Submodule.span K T).smul_mem c hp
  intro p _
  exact mem p

end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

namespace TensorModels

open scoped Matrix Kronecker
open MvPolynomial

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

theorem right_word (A : Matrix I I K) (d : ℕ) (w : Words I d) :
    OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.right A (wordPoly d w) = toPoly d (fun r => actionMatrix A d r w) := by
  induction d with
  | zero =>
    change OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.right A 1 = toPoly 0 0
    simp
  | succ d ih =>
    change OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.right A (X w.1 * wordPoly d w.2) = _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih w.2, OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.right_X]
    simp only [toPoly, Fintype.linearCombination_apply, Matrix.mul_apply]
    have hm (r : Words I (d+1)) : actionMatrix A (d+1) r w =
        ((1 : Matrix I I K) ⊗ₖ A) r.1 w.1 *
          (1 : Matrix (Words I d) (Words I d) K) r.2 w.2 +
        (1 : Matrix (I × I) (I × I) K) r.1 w.1 * actionMatrix A d r.2 w.2 := rfl
    simp_rw [hm]
    rw [Fintype.sum_prod_type]
    simp only [wordPoly, add_smul, Finset.sum_add_distrib, Matrix.kronecker_apply,
      Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      ite_smul, zero_smul, Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, if_pos, Matrix.map_apply, OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.coordMatrix]
    simp only [Fintype.linearCombination_apply, Finset.mul_sum, Finset.sum_mul,
      Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [add_comm]
    congr 1
    · conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      have hentry (i : I) :
          Matrix.kroneckerMap (fun a b : K => a * b) 1 A (i,r) w.1 =
            if i = w.1.1 then A r w.1.2 else 0 := by
        change (1 : Matrix I I K) i w.1.1 * A r w.1.2 = _
        rw [Matrix.one_apply]
        split <;> simp
      simp only [hentry, apply_ite, map_zero, mul_ite, ite_mul, mul_zero, zero_mul,
        Fintype.sum_ite_eq']
      ring
    · have collapse (i j : I) (f : I → I → Words I d → OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.VectorFields.Coord K I) :
          (∑ a : I, ∑ b : I, ∑ r : Words I d, if (a,b) = (i,j) then f a b r else 0) =
            ∑ r : Words I d, f i j r := by
        classical
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hb
            apply Finset.sum_eq_zero
            intro r _
            exact if_neg (fun h => hb (congrArg Prod.snd h))
          · simp
        · intro a _ ha
          apply Finset.sum_eq_zero
          intro b _
          apply Finset.sum_eq_zero
          intro r _
          exact if_neg (fun h => ha (congrArg Prod.fst h))
        · simp
      rcases w with ⟨⟨i,j⟩,w⟩
      change (∑ r : Words I d, X (i,j) *
        (C (actionMatrix A d r w) * wordPoly d r)) =
        ∑ a : I, ∑ b : I, ∑ r : Words I d,
          if (a,b) = (i,j) then C (actionMatrix A d r w) *
            (X (a,b) * wordPoly d r) else 0
      rw [collapse]
      apply Finset.sum_congr rfl
      intro r _
      ring

end TensorModels

theorem result : OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H1 :=
  OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_Core.main TypeCJets.faithful OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2.prove_H2
    (OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.prove_H3 (fun _ _ _ _ => TensorModels.right_word))

end Child0

namespace Child1

-- Credit: @bigdegenenergy

open MvPolynomial
open scoped Matrix

namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H2

open OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1

abbrev L (K : Type) [Field K] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) K
abbrev U (K : Type) [Field K] (n : ℕ) := UniversalEnvelopingAlgebra K (L K n)
abbrev P (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K
abbrev ι {K : Type} [Field K] {n : ℕ} : L K n → U K n :=
  fun a => UniversalEnvelopingAlgebra.ι K a

def negative {K : Type} [Field K] {n : ℕ} (a : L K n) : Prop :=
  (∀ i j : Fin n, i ≤ j → a.val (.inl i) (.inl j) = 0) ∧
  (∀ i j : Fin n, a.val (.inl i) (.inr j) = 0)

def positive {K : Type} [Field K] {n : ℕ} (a : L K n) : Prop :=
  (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
  (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)

def remainder (K : Type) [Field K] (n : ℕ) : Submodule K (U K n) :=
  Submodule.span K
    ({z | ∃ (a : L K n) (u : U K n), negative a ∧ z = ι a * u} ∪
     {z | ∃ (a : L K n) (u : U K n), positive a ∧ z = u * ι a})

def shifted {K : Type} [Field K] {n : ℕ} (e : P K n →ₐ[K] U K n) : Prop :=
  ∀ i, ∃ h : L K n, h.val = Matrix.diagonal
      (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
    e (X i) = ι h + algebraMap K (U K n) ((n : K) - i.val)

def verma {K : Type} [Field K] {n : ℕ} (e : P K n →ₐ[K] U K n)
    (x : Fin n → K) : Ideal (U K n) :=
  Ideal.span ({a | ∃ b : L K n, positive b ∧ a = ι b} ∪
    Set.range (fun i => e (X i) - algebraMap K (U K n) (x i)))

noncomputable def cartanGrade {K : Type} [Field K] {n : ℕ}
    (e : P K n →ₐ[K] U K n) : U K n :=
  ∑ i : Fin n, ((n : K) - i.val) • e (X i)

def rootSign {K : Type} [Field K] {n : ℕ} (i : Fin n) (x : Fin n → K)
    (j : Fin n) : K := if i = j then -x j else x j

def rootSwap {K : Type} [Field K] {n : ℕ} (i : Fin n) (x : Fin (n + 1) → K) :
    Fin (n + 1) → K := x ∘ Equiv.swap i.castSucc i.succ


section
variable {K : Type} [Field K] {n : ℕ}

private theorem bottomRight (a : L K n) (i j : Fin n) :
    a.val (.inr i) (.inr j) = -a.val (.inl j) (.inl i) := by
  have ha := a.property
  nth_rw 1 [← Matrix.fromBlocks_toBlocks a.val] at ha
  have h := ((symplectic_blocks _ _ _ _).mp ha).2.2
  exact congrFun (congrFun h i) j

private theorem env_bracket (a b : L K n) :
    ι ⁅a, b⁆ = ι a * ι b - ι b * ι a := by
  let : LieRing (U K n) := LieRing.ofAssociativeRing
  exact (UniversalEnvelopingAlgebra.ι K).map_lie a b

private theorem env_smul (c : K) (a : L K n) : ι (c • a) = c • ι a :=
  (UniversalEnvelopingAlgebra.ι K).map_smul c a

private theorem positive_in_verma (e : P K n →ₐ[K] U K n) (x : Fin n → K) (a : L K n)
    (ha : positive a) : ι a ∈ verma e x :=
  Ideal.subset_span (Or.inl ⟨a, ha, rfl⟩)

end

section Grading

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private def height : Fin n ⊕ Fin n → ℤ :=
  Sum.elim (fun i => (n : ℤ) - i.val) (fun i => i.val - (n : ℤ))

private theorem height_pos (i : Fin n) : 0 < height (.inl i) := by
  change 0 < (n : ℤ) - i.val
  omega

private theorem height_neg (i : Fin n) : height (.inr i) < 0 := by
  change (i.val : ℤ) - n < 0
  omega

private noncomputable def sliceMatrix (a : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (k : ℤ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fun i j => if height i - height j = k then a i j else 0

omit [CharZero K] in
private theorem slice_mem (a : L K n) (k : ℤ) :
    sliceMatrix a.val k ∈ L K n := by
  let A := a.val.toBlocks₁₁
  let B := a.val.toBlocks₁₂
  let C := a.val.toBlocks₂₁
  let D := a.val.toBlocks₂₂
  have hA : a.val = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks a.val).symm
  have ha := a.property
  rw [hA, symplectic_blocks] at ha
  have hB (i j : Fin n) : a.val (.inl j) (.inr i) = a.val (.inl i) (.inr j) :=
    congrFun (congrFun ha.1 i) j
  have hC (i j : Fin n) : a.val (.inr j) (.inl i) = a.val (.inr i) (.inl j) :=
    congrFun (congrFun ha.2.1 i) j
  have hD (i j : Fin n) : a.val (.inr i) (.inr j) = -a.val (.inl j) (.inl i) :=
    congrFun (congrFun ha.2.2 i) j
  nth_rw 1 [← Matrix.fromBlocks_toBlocks (sliceMatrix a.val k)]
  apply (symplectic_blocks _ _ _ _).2
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    change (if height (.inl j) - height (.inr i) = k then a.val (.inl j) (.inr i) else 0) =
      if height (.inl i) - height (.inr j) = k then a.val (.inl i) (.inr j) else 0
    rw [hB, show height (.inl j) - height (.inr i) =
      height (.inl i) - height (.inr j) by simp [height]; ring]
  · ext i j
    change (if height (.inr j) - height (.inl i) = k then a.val (.inr j) (.inl i) else 0) =
      if height (.inr i) - height (.inl j) = k then a.val (.inr i) (.inl j) else 0
    rw [hC, show height (.inr j) - height (.inl i) =
      height (.inr i) - height (.inl j) by simp [height]; ring]
  · ext i j
    change (if height (.inr i) - height (.inr j) = k then a.val (.inr i) (.inr j) else 0) =
      -(if height (.inl j) - height (.inl i) = k then a.val (.inl j) (.inl i) else 0)
    rw [hD, show height (.inr i) - height (.inr j) =
      height (.inl j) - height (.inl i) by simp [height]]
    split_ifs <;> simp

private noncomputable def slice (a : L K n) (k : ℤ) : L K n :=
  ⟨sliceMatrix a.val k, slice_mem a k⟩

private def allHeights (n : ℕ) : Finset ℤ :=
  (Finset.univ : Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n))).image
    (fun ij => height ij.1 - height ij.2)

private theorem slice_sum (a : L K n) : ∑ k ∈ allHeights n, slice a k = a := by
  apply Subtype.ext
  let : LieRing (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := LieRing.ofAssociativeRing
  let f := (LieAlgebra.Symplectic.sp (Fin n) K).incl
  change f (∑ k ∈ allHeights n, slice a k) = _
  rw [map_sum]
  ext i j
  simp only [Matrix.sum_apply]
  change ∑ k ∈ allHeights n, (if height i - height j = k then a.val i j else 0) = a.val i j
  rw [Finset.sum_eq_single_of_mem (height i - height j) ?_ (fun k _ hk => if_neg hk.symm), if_pos rfl]
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩

private theorem slice_eigen (D a : L K n)
    (hD : D.val = Matrix.diagonal (fun i => (height i : K))) (k : ℤ) :
    ⁅D, slice a k⁆ = (k : K) • slice a k := by
  apply Subtype.ext
  change D.val * (slice a k).val - (slice a k).val * D.val = (k : K) • (slice a k).val
  rw [hD]
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
  change (height i : K) * sliceMatrix a.val k i j - sliceMatrix a.val k i j * (height j : K) =
    (k : K) * sliceMatrix a.val k i j
  by_cases hk : height i - height j = k
  · simp only [sliceMatrix, if_pos hk]
    rw [← hk]
    push_cast
    ring
  · simp [sliceMatrix, hk]

private theorem positive_of_eigen (D a : L K n)
    (hD : D.val = Matrix.diagonal (fun i => (height i : K))) {k : ℤ} (hk : 0 < k)
    (ha : ⁅D, a⁆ = (k : K) • a) : positive a := by
  have elem (i j : Fin n ⊕ Fin n) (hd : height i - height j ≤ 0) : a.val i j = 0 := by
    have hv : (D.val * a.val - a.val * D.val) i j = (k : K) * a.val i j :=
      congrArg (fun z : L K n => z.val i j) ha
    rw [hD, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hv
    have hh : (((height i - height j - k : ℤ) : K)) * a.val i j = 0 := by
      push_cast
      linear_combination hv
    exact (mul_eq_zero.mp hh).resolve_left (Int.cast_ne_zero.mpr (by omega))
  constructor
  · intro i j hij
    apply elem
    change ((n : ℤ) - i.val) - ((n : ℤ) - j.val) ≤ 0
    exact sub_nonpos.mpr (by
      have h : j.val ≤ i.val := hij
      omega)
  · intro i j
    apply elem
    have h₁ := height_neg i
    have h₂ := height_pos j
    omega

private theorem slice_of_negative (a : L K n) (ha : negative a) (k : ℤ) (hk : 0 ≤ k) :
    slice a k = 0 := by
  have haD (i j : Fin n) : a.val (.inr i) (.inr j) = -a.val (.inl j) (.inl i) :=
    bottomRight a i j
  apply Subtype.ext
  ext (i | i) (j | j) <;> change sliceMatrix a.val k _ _ = (0 : K)
  · by_cases h : i ≤ j
    · simp [sliceMatrix, ha.1 i j h]
    · have h' : ¬height (.inl i) - height (.inl j) = k := by
        change ¬((n : ℤ) - i.val) - ((n : ℤ) - j.val) = k
        have hh : j.val < i.val := lt_of_not_ge h
        omega
      simp [sliceMatrix, h']
  · simp [sliceMatrix, ha.2]
  · have hh₁ := height_neg i
    have hh₂ := height_pos j
    have hh : ¬height (.inr i) - height (.inl j) = k := by omega
    simp [sliceMatrix, hh]
  · by_cases h : j ≤ i
    · simp [sliceMatrix, haD, ha.1 j i h]
    · have h' : ¬height (.inr i) - height (.inr j) = k := by
        change ¬((i.val : ℤ) - n) - ((j.val : ℤ) - n) = k
        have hh : i.val < j.val := lt_of_not_ge h
        omega
      simp [sliceMatrix, h']

end Grading

section WeightedWords

variable {K : Type} [Field K] {n : ℕ}

private abbrev Letter (D : L K n) :=
  {p : ℤ × L K n // ⁅D, p.2⁆ = (p.1 : K) • p.2}

private def deg {D : L K n} (w : List (Letter D)) : ℤ :=
  (w.map fun a => a.val.1).sum

private noncomputable def word {D : L K n} (w : List (Letter D)) : U K n :=
  (w.map fun a => ι a.val.2).prod

private theorem deg_append {D : L K n} (w v : List (Letter D)) :
    deg (w ++ v) = deg w + deg v := by simp [deg]

private theorem deg_cons {D : L K n} (a : Letter D) (w : List (Letter D)) :
    deg (a :: w) = a.val.1 + deg w := rfl

private theorem word_append {D : L K n} (w v : List (Letter D)) :
    word (w ++ v) = word w * word v := by simp [word]

private theorem word_cons {D : L K n} (a : Letter D) (w : List (Letter D)) :
    word (a :: w) = ι a.val.2 * word w := rfl

private def bracketLetter {D : L K n} (a b : Letter D) : Letter D :=
  ⟨(a.val.1 + b.val.1, ⁅a.val.2, b.val.2⁆), by
    rw [leibniz_lie, a.property, b.property, lie_smul, smul_lie, Int.cast_add, add_smul]⟩

private theorem word_swap {D : L K n} (w v : List (Letter D)) (a b : Letter D) :
    word (w ++ a :: b :: v) - word (w ++ b :: a :: v) =
      word (w ++ bracketLetter a b :: v) := by
  simp only [word_append, word_cons]
  change _ = word w * (ι ⁅a.val.2, b.val.2⁆ * word v)
  rw [env_bracket]
  noncomm_ring

private theorem positive_word {D : L K n} (J : Ideal (U K n))
    (hJ : ∀ a : Letter D, 0 < a.val.1 → ι a.val.2 ∈ J) (w : List (Letter D))
    (hw : 0 < deg w) : word w ∈ J := by
  have h_exists (w : List (Letter D)) (hw : 0 < deg w) : ∃ a ∈ w, 0 < a.val.1 := by
    induction w with
    | nil => simp [deg] at hw
    | cons a w ih =>
      by_cases ha : 0 < a.val.1
      · exact ⟨a, List.mem_cons_self, ha⟩
      · rw [deg_cons] at hw
        obtain ⟨b, hb, hpos⟩ := ih (by omega)
        exact ⟨b, List.mem_cons_of_mem _ hb, hpos⟩
  have hmain (len : ℕ) (w : List (Letter D)) (hlen : w.length = len) (hw : 0 < deg w) :
      word w ∈ J := by
    induction len using Nat.strong_induction_on generalizing w with
    | h len ih =>
      have move (a : Letter D) (ha : 0 < a.val.1) (v u : List (Letter D))
          (hlen : v.length + u.length + 1 = len)
          (hdeg : 0 < deg v + deg u + a.val.1) : word (v ++ a :: u) ∈ J := by
        induction u generalizing v with
        | nil =>
          rw [word_append, word_cons, show word ([] : List (Letter D)) = 1 from rfl, mul_one]
          exact J.mul_mem_left _ (hJ a ha)
        | cons b u iu =>
          have hshort : word (v ++ bracketLetter a b :: u) ∈ J := by
            refine ih (v ++ bracketLetter a b :: u).length ?_ _ rfl ?_
            · simp only [List.length_append, List.length_cons] at hlen ⊢
              omega
            · rw [deg_cons] at hdeg
              rw [deg_append, deg_cons]
              change 0 < deg v + (a.val.1 + b.val.1 + deg u)
              omega
          have hsame := iu (v ++ [b]) (by simp at hlen ⊢; omega) (by
            rw [deg_cons] at hdeg
            rw [deg_append, deg_cons]
            change 0 < deg v + (b.val.1 + 0) + deg u + a.val.1
            omega)
          have hstep : word (v ++ a :: b :: u) - word (v ++ b :: a :: u) ∈ J := by
            rw [word_swap]
            exact hshort
          simpa only [List.append_assoc, List.singleton_append, sub_add_cancel] using
            J.add_mem hstep hsame
      obtain ⟨a, ha, hapos⟩ := h_exists w hw
      obtain ⟨v, u, rfl⟩ := List.append_of_mem ha
      apply move a hapos v u
      · simp at hlen
        omega
      · rw [deg_append, deg_cons] at hw
        omega
  exact hmain w.length w rfl hw

private theorem words_span {D : L K n}
    (hgen : ∀ a : L K n, ι a ∈ Submodule.span K (Set.range (word (D := D)))) :
    Submodule.span K (Set.range (word (D := D))) = ⊤ := by
  let S := Submodule.span K (Set.range (word (D := D)))
  have hword (w : List (Letter D)) : word w ∈ S := Submodule.subset_span ⟨w, rfl⟩
  have hmul {a b : U K n} (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S := by
    refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ S)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
    · rintro _ _ ⟨l, rfl⟩ ⟨r, rfl⟩
      rw [← word_append]
      exact hword (l ++ r)
    · intro _ _
      simpa only [zero_mul] using S.zero_mem
    · intro _ _
      simpa only [mul_zero] using S.zero_mem
    · intro x y z _ _ _ hx hy
      rw [add_mul]
      exact S.add_mem hx hy
    · intro x y z _ _ _ hy hz
      rw [mul_add]
      exact S.add_mem hy hz
    · intro c x y _ _ hw
      rw [smul_mul_assoc]
      exact S.smul_mem c hw
    · intro c x y _ _ hw
      rw [mul_smul_comm]
      exact S.smul_mem c hw
  apply top_unique
  intro z hz
  clear hz
  change z ∈ S
  obtain ⟨a, rfl⟩ := Quotient.exists_rep z
  change UniversalEnvelopingAlgebra.mkAlgHom K (L K n) a ∈ S
  induction a using TensorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes]
    simpa only [Algebra.smul_def, mul_one] using S.smul_mem c (show (1 : U K n) ∈ S from hword [])
  | ι x => exact hgen x
  | mul a b ha hb => rw [map_mul]; exact hmul ha hb
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb

private noncomputable def ad (D : L K n) : Module.End K (U K n) :=
  LinearMap.mulLeft K (ι D) - LinearMap.mulRight K (ι D)

private theorem ad_apply (D : L K n) (u : U K n) : ad D u = ι D * u - u * ι D := rfl

private theorem ad_mul (D : L K n) (u v : U K n) :
    ad D (u * v) = ad D u * v + u * ad D v := by
  simp only [ad_apply]
  noncomm_ring

private theorem ad_env (D a : L K n) : ad D (ι a) = ι ⁅D, a⁆ := (env_bracket D a).symm

private theorem ad_word {D : L K n} (w : List (Letter D)) :
    ad D (word w) = (deg w : K) • word w := by
  induction w with
  | nil =>
    simp [ad_apply, word, deg]
  | cons a w ih =>
    rw [word_cons, deg_cons, ad_mul, ad_env, a.property, env_smul, ih,
      smul_mul_assoc, mul_smul_comm, Int.cast_add, add_smul]

end WeightedWords

section DegreeZero

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
private theorem ad_preserves_verma (D : L K n)
    (hD : D.val = Matrix.diagonal (fun i => (height i : K)))
    (e : P K n →ₐ[K] U K n) (x : Fin n → K) (hCartan : ∀ i, ad D (e (X i)) = 0) :
    ∀ t ∈ verma e x, ad D t ∈ verma e x := by
  intro t ht
  let J := verma e x
  refine Submodule.span_induction (p := fun y _ => ad D y ∈ J) ?_ ?_ ?_ ?_ ht
  · rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · rw [ad_env]
      apply positive_in_verma
      constructor
      · intro u v huv
        change (D.val * a.val - a.val * D.val) (Sum.inl u) (Sum.inl v) = 0
        simp [hD, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ha.1 u v huv]
      · intro u v
        change (D.val * a.val - a.val * D.val) (Sum.inr u) (Sum.inl v) = 0
        simp [hD, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ha.2 u v]
    · rw [map_sub, hCartan, ad_apply, ← Algebra.commutes, sub_self, sub_zero]
      exact J.zero_mem
  · simpa only [map_zero] using J.zero_mem
  · intro a b _ _ ha hb
    rw [map_add]
    exact J.add_mem ha hb
  · intro a b hb hab
    change ad D (a * b) ∈ J
    rw [ad_mul]
    exact J.add_mem (J.mul_mem_left _ hb) (J.mul_mem_left _ hab)

private theorem quotient_remainder (D : L K n)
    (hD : D.val = Matrix.diagonal (fun i => (height i : K)))
    (e : P K n →ₐ[K] U K n) (x : Fin n → K) (hCartan : ∀ i, ad D (e (X i)) = 0)
    {t : U K n} (ht : t ∈ remainder K n) (he : ad D t = 0) : t ∈ verma e x := by
  let J := (verma e x).restrictScalars K
  let E : Module.End K (U K n ⧸ J) := J.mapQ J (ad D) (ad_preserves_verma D hD e x hCartan)
  have hE (u : U K n) : E (J.mkQ u) = J.mkQ (ad D u) := rfl
  let W := ⨆ (r : K) (_ : r ≠ 0), E.eigenspace r
  have notzeroEigen (t : U K n) (k : ℤ) (hk : k ≠ 0) (hker : ad D t = (k : K) • t) :
      J.mkQ t ∈ W := by
    apply Submodule.mem_iSup_of_mem (k : K)
    apply Submodule.mem_iSup_of_mem (Int.cast_ne_zero.mpr hk)
    rw [Module.End.mem_eigenspace_iff, hE, hker, map_smul]
  have hmodZero (t : U K n) (ht : t ∈ verma e x) : J.mkQ t ∈ W := by
    have hq : J.mkQ t = 0 := (Submodule.Quotient.mk_eq_zero J).mpr ht
    rw [hq]
    exact W.zero_mem
  have hwords : Submodule.span K (Set.range (word (D := D))) = ⊤ := by
    apply words_span
    intro a
    rw [← slice_sum a]
    change (UniversalEnvelopingAlgebra.ι K) (∑ k ∈ allHeights n, slice a k) ∈ _
    rw [map_sum]
    apply Submodule.sum_mem
    intro k _
    let l : Letter D := ⟨(k, slice a k), slice_eigen D a hD k⟩
    refine Submodule.subset_span ⟨[l], ?_⟩
    simp [word, l, ι]
  have hwpos (w : List (Letter D)) (h : 0 < deg w) : word w ∈ verma e x := by
    refine positive_word (verma e x) (fun a ha => positive_in_verma e x _ ?_) w h
    exact positive_of_eigen D _ hD ha a.property
  have hneg (a : L K n) (ha : negative a) (u : U K n) : J.mkQ (ι a * u) ∈ W := by
    have hu : u ∈ Submodule.span K (Set.range (word (D := D))) := hwords.symm ▸ trivial
    refine Submodule.span_induction (p := fun u _ => J.mkQ (ι a * u) ∈ W) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨w, rfl⟩
      rw [← slice_sum a]
      change J.mkQ ((UniversalEnvelopingAlgebra.ι K) (∑ k ∈ allHeights n, slice a k) * word w) ∈ W
      rw [map_sum, Finset.sum_mul, map_sum]
      apply Submodule.sum_mem
      intro k _
      by_cases hkn : 0 ≤ k
      · simp [slice_of_negative a ha k hkn]
      · by_cases hkw : k + deg w = 0
        · exact hmodZero _ ((verma e x).mul_mem_left _ (hwpos w (by omega)))
        · apply notzeroEigen _ _ hkw
          rw [ad_mul, ad_env, slice_eigen D a hD, env_smul, ad_word, smul_mul_assoc,
            mul_smul_comm, Int.cast_add, add_smul]
    · simp
    · intro u v _ _ hu hv
      rw [mul_add, map_add]
      exact W.add_mem hu hv
    · intro k u _ hu
      rw [mul_smul_comm, map_smul]
      exact W.smul_mem k hu
  have hspan : remainder K n ≤ W.comap J.mkQ := by
    apply Submodule.span_le.mpr
    rintro _ (⟨a, u, ha, rfl⟩ | ⟨a, u, ha, rfl⟩)
    · exact hneg a ha u
    · exact hmodZero _ ((verma e x).mul_mem_left u (positive_in_verma e x a ha))
  have htE : J.mkQ t ∈ E.eigenspace 0 := by
    rw [Module.End.mem_eigenspace_iff, hE, he, map_zero, zero_smul]
  have hdis : Disjoint (E.eigenspace 0) W :=
    (Module.End.eigenspaces_iSupIndep E).disjoint_biSup
      (y := {r : K | r ≠ 0}) (by simp)
  have hq : J.mkQ t = 0 := Submodule.disjoint_def.mp hdis _ htE (hspan ht)
  exact (Submodule.Quotient.mk_eq_zero J).mp hq

private theorem grade_mod_verma (e : P K n →ₐ[K] U K n) (he : shifted e)
    (t : U K n) (hcom : Commute (cartanGrade e) t) (ht : t ∈ remainder K n) (x : Fin n → K) :
    t ∈ verma e x := by
  choose h hh heq using he
  let ρ (i : Fin n) : K := (n : K) - i.val
  let D : L K n := ∑ i, ρ i • h i
  have hD : D.val = Matrix.diagonal (fun i => (height i : K)) := by
    let : LieRing (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := LieRing.ofAssociativeRing
    let f := (LieAlgebra.Symplectic.sp (Fin n) K).incl
    change f (∑ i, ρ i • h i) = _
    rw [map_sum]
    simp_rw [map_smul]
    change (∑ i, ρ i • (h i).val) = _
    simp_rw [hh]
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst j
        simp [Matrix.sum_apply, ρ, height, mul_ite]
      · simp [Matrix.sum_apply, hij]
    · simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply]
    · by_cases hij : i = j
      · subst j
        simp [Matrix.sum_apply, ρ, height, mul_ite]
      · simp [Matrix.sum_apply, hij]
  let b := ∑ i : Fin n, ρ i * ρ i
  have hsc (i : Fin n) : ρ i • algebraMap K (U K n) (ρ i) = algebraMap K (U K n) (ρ i * ρ i) := by
    rw [Algebra.smul_def, map_mul]
  have hDι : ι D = ∑ i : Fin n, ρ i • ι (h i) := by
    change (UniversalEnvelopingAlgebra.ι K) (∑ i : Fin n, ρ i • h i) = _
    simp only [map_sum, map_smul, ι]
  have hgD : cartanGrade e = ι D + algebraMap K (U K n) b := by
    change ∑ i : Fin n, ρ i • e (X i) = _
    simp only [heq, ← show ∀ i, ρ i = (n : K) - i.val from fun _ => rfl,
      smul_add, Finset.sum_add_distrib, hsc, hDι, b, map_sum]
  have ad_grade (u : U K n) : ad D u = cartanGrade e * u - u * cartanGrade e := by
    rw [ad_apply, hgD, mul_add, add_mul, Algebra.commutes b u]
    abel
  have hCartan (i : Fin n) : ad D (e (X i)) = 0 := by
    have hr : cartanGrade e = e (∑ j : Fin n, ρ j • X j) := by
      simp only [cartanGrade, map_sum, map_smul, ρ]
    rw [ad_grade, hr, ← map_mul, ← map_mul, mul_comm, sub_self]
  exact quotient_remainder D hD e x hCartan ht (by rw [ad_grade, hcom.eq, sub_self])

end DegreeZero

end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H2

theorem result : OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H2]
  intro K _ _ _ n _ e he t hcom ht x
  exact OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H2.grade_mod_verma e he t hcom ht x

end Child1

namespace Child2

-- Credit: @bigdegenenergy

open scoped TensorProduct Matrix

namespace OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1

local instance assocLie (A : Type) [Ring A] : LieRing A := LieRing.ofAssociativeRing

private abbrev Env (K : Type) [Field K] (G : Type) [LieRing G] [LieAlgebra K G] :=
  UniversalEnvelopingAlgebra K G

private def inclusion {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N : LieSubalgebra K G) : Env K N →ₐ[K] Env K G :=
  UniversalEnvelopingAlgebra.lift K ((UniversalEnvelopingAlgebra.ι K).comp N.incl)

@[simp] theorem inclusion_gen {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N : LieSubalgebra K G) (a : N) :
    inclusion N (UniversalEnvelopingAlgebra.ι K a) = UniversalEnvelopingAlgebra.ι K (a : G) := by
  simp [inclusion]

private def product {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N B : LieSubalgebra K G) : Env K N ⊗[K] Env K B →ₗ[K] Env K G :=
  (LinearMap.mul' K (Env K G)).comp
    (TensorProduct.map (inclusion N).toLinearMap (inclusion B).toLinearMap)

@[simp] theorem product_tmul {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N B : LieSubalgebra K G) (a : Env K N) (b : Env K B) :
    product N B (a ⊗ₜ[K] b) = inclusion N a * inclusion B b := rfl

def H2 : Prop :=
  ∀ (K G : Type) [Field K] [LieRing G] [LieAlgebra K G]
    (N B : LieSubalgebra K G), N.toSubmodule ⊔ B.toSubmodule = ⊤ →
      Function.Surjective (product N B)

section Matrices

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

private def Supported (w : I → ℤ) (d : ℤ) (A : Matrix I I K) : Prop :=
  ∀ i j, w i - w j < d → A i j = 0

omit [DecidableEq I] in
theorem supported_mul {w : I → ℤ} {d e : ℤ} {A B : Matrix I I K}
    (ha : Supported w d A) (hb : Supported w e B) : Supported w (d + e) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : w i - w l < d
  · rw [ha i l hl, zero_mul]
  · rw [hb l j (by omega), mul_zero]

private def triangular (w : I → ℤ) (d : ℤ) (hd : 0 ≤ d) : LieSubalgebra K (Matrix I I K) where
  carrier := { A | Supported w d A }
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro a b ha hb i j hij
    change a i j + b i j = 0
    rw [ha i j hij, hb i j hij, add_zero]
  smul_mem' := by
    intro c a ha i j hij
    change c * a i j = 0
    rw [ha i j hij, mul_zero]
  lie_mem' := by
    intro a b ha hb i j hij
    change (a * b) i j - (b * a) i j = 0
    rw [supported_mul ha hb i j (by omega), supported_mul hb ha i j (by omega), sub_zero]

private abbrev Lower (w : I → ℤ) : LieSubalgebra K (Matrix I I K) := triangular w 1 (by omega)
private abbrev Upper (w : I → ℤ) : LieSubalgebra K (Matrix I I K) := triangular (-w) 0 (by omega)

theorem triangular_disjoint (w : I → ℤ) :
    Disjoint (Lower (K := K) w).toSubmodule (Upper (K := K) w).toSubmodule := by
  rw [Submodule.disjoint_def]
  intro a ha hb
  change Supported w 1 a at ha
  change Supported (-w) 0 a at hb
  ext i j
  change a i j = 0
  by_cases h : w i ≤ w j
  · exact ha i j (by omega)
  · apply hb
    simp only [Pi.neg_apply]
    omega

theorem triangular_sup (w : I → ℤ) :
    (Lower (K := K) w).toSubmodule ⊔ (Upper (K := K) w).toSubmodule = ⊤ := by
  apply top_unique
  intro a _
  let l : Matrix I I K := fun i j => if w j < w i then a i j else 0
  rw [Submodule.mem_sup]
  refine ⟨l, ?_, a - l, ?_, add_sub_cancel _ _⟩
  · change Supported w 1 l
    intro i j h
    exact if_neg (by omega)
  · change Supported (-w) 0 (a - l)
    intro i j h
    simp only [Pi.neg_apply] at h
    change a i j - l i j = 0
    simp [l, show w j < w i by omega]

private def lowerEntry (w : I → ℤ) (i j : I) (h : w i - w j = 1) :
    Lower (K := K) w →ₗ⁅K⁆ K where
  toFun a := a.val i j
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  map_lie' := by
    intro a b
    change (a.val * b.val) i j - (b.val * a.val) i j =
      a.val i j * b.val i j - b.val i j * a.val i j
    have ha : Supported w 1 a.val := a.property
    have hb : Supported w 1 b.val := b.property
    rw [supported_mul ha hb i j (by omega), supported_mul hb ha i j (by omega), mul_comm, sub_self, sub_self]

theorem upper_diag_mul (w : I → ℤ) (hw : Function.Injective w)
    (a b : Upper (K := K) w) (i : I) :
    (a.val * b.val) i i = a.val i i * b.val i i := by
  have ha : Supported (-w) 0 a.val := a.property
  have hb : Supported (-w) 0 b.val := b.property
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    have hj' : w j ≠ w i := fun he => hj (hw he)
    by_cases h : w j < w i
    · rw [ha i j (by simp only [Pi.neg_apply]; omega), zero_mul]
    · rw [hb j i (by simp only [Pi.neg_apply]; omega), mul_zero]
  · simp

private def upperDiag (w : I → ℤ) (hw : Function.Injective w) {F : Type} [Fintype F]
    (idx : F → I) (c : F → K) : Upper (K := K) w →ₗ⁅K⁆ K where
  toFun a := ∑ j, c j * a.val (idx j) (idx j)
  map_add' := by
    intro a b
    change (∑ j, c j * (a.val (idx j) (idx j) + b.val (idx j) (idx j))) = _
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro s a
    change (∑ j, c j * (s * a.val (idx j) (idx j))) = s * ∑ j, c j * a.val (idx j) (idx j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  map_lie' := by
    intro a b
    change (∑ j, c j * ((a.val * b.val) (idx j) (idx j) - (b.val * a.val) (idx j) (idx j))) = _
    simp only [upper_diag_mul w hw, mul_comm (b.val _ _) (a.val _ _), sub_self, mul_zero,
      Finset.sum_const_zero, LieRing.of_associative_ring_bracket, mul_comm (_ : K), sub_self]

end Matrices

/-- The injective part of ordered triangular factorization for matrices. -/
def H1 : Prop :=
  ∀ (K I : Type) [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    (w : I → ℤ), Function.Injective w →
      Function.Injective (product (Lower (K := K) w) (Upper w))

section Test

variable {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
variable (N B : LieSubalgebra K G)

private def testTensor (ψ : Env K N →ₐ[K] K) (χ : Env K B →ₐ[K] K) :
    Env K N ⊗[K] Env K B →ₗ[K] K :=
  (LinearMap.mul' K K).comp (TensorProduct.map ψ.toLinearMap χ.toLinearMap)

theorem testTensor_tmul (ψ : Env K N →ₐ[K] K) (χ : Env K B →ₐ[K] K)
    (a : Env K N) (b : Env K B) : testTensor N B ψ χ (a ⊗ₜ[K] b) = ψ a * χ b := rfl

theorem exists_test (h : Function.Bijective (product N B))
    (ψ : Env K N →ₐ[K] K) (χ : Env K B →ₐ[K] K) :
    ∃ E : Env K G →ₗ[K] K, (∀ a, E (inclusion N a) = ψ a) ∧
      ∀ z b, E (z * inclusion B b) = E z * χ b := by
  let e := LinearEquiv.ofBijective (product N B) h
  let E := (testTensor N B ψ χ).comp e.symm.toLinearMap
  have eval_prod (t : Env K N ⊗[K] Env K B) : E (product N B t) = testTensor N B ψ χ t := by
    change testTensor N B ψ χ (e.symm (e t)) = _
    rw [e.symm_apply_apply]
  refine ⟨E, fun a => ?_, fun z b => ?_⟩
  · have hk := eval_prod (a ⊗ₜ[K] (1 : Env K B))
    simpa only [product_tmul, map_one, mul_one, testTensor_tmul] using hk
  · obtain ⟨t, rfl⟩ := h.2 z
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      rw [product_tmul, mul_assoc, ← map_mul, ← product_tmul, eval_prod, testTensor_tmul,
        ← product_tmul, eval_prod, testTensor_tmul, map_mul, mul_assoc]
    | add a c ha hc => simp only [map_add, add_mul] at *; rw [ha, hc]

end Test

open MvPolynomial

private abbrev Ind (n : ℕ) := Fin n ⊕ Fin n
private abbrev Symp (K : Type) [Field K] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) K

private def height {n : ℕ} : Ind n → ℤ :=
  Sum.elim (fun i => (i.val : ℤ)) (fun i => 2 * (n : ℤ) - 1 - i.val)

theorem height_injective (n : ℕ) : Function.Injective (@height n) := by
  intro i j h
  rcases i with i | i <;> rcases j with j | j
  · exact congrArg Sum.inl (Fin.ext (by change (i.val : ℤ) = j.val at h; omega))
  · change (i.val : ℤ) = 2 * (n : ℤ) - 1 - j.val at h
    omega
  · change 2 * (n : ℤ) - 1 - i.val = (j.val : ℤ) at h
    omega
  · exact congrArg Sum.inr (Fin.ext (by
      change 2 * (n : ℤ) - 1 - i.val = 2 * (n : ℤ) - 1 - j.val at h
      omega))

section Symplectic

variable {K : Type} [Field K] {n : ℕ}

private def pos (a : Symp K n) : Prop :=
  (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
  (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)

private def shifted (e : MvPolynomial (Fin n) K →ₐ[K] Env K (Symp K n)) : Prop :=
  ∀ i, ∃ h : Symp K n, h.val = Matrix.diagonal
    (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
    e (X i) = UniversalEnvelopingAlgebra.ι K h +
      algebraMap K (Env K (Symp K n)) ((n : K) - i.val)

private def verma (e : MvPolynomial (Fin n) K →ₐ[K] Env K (Symp K n)) (x : Fin n → K) :
    Ideal (Env K (Symp K n)) :=
  Ideal.span
    ({a | ∃ b : Symp K n, pos b ∧ a = UniversalEnvelopingAlgebra.ι K b} ∪
      Set.range (fun i => e (X i) - algebraMap K _ (x i)))

theorem pos_upper (a : Symp K n) (ha : pos a) : Supported (-height) 0 a.val := by
  have hblocks : a.val.toBlocks₂₂ = -a.val.toBlocks₁₁ᵀ := by
    have hb := (OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.symplectic_blocks _ _ _ _).mp
      (show Matrix.fromBlocks a.val.toBlocks₁₁ a.val.toBlocks₁₂ a.val.toBlocks₂₁
        a.val.toBlocks₂₂ ∈ Symp K n by rw [Matrix.fromBlocks_toBlocks]; exact a.property)
    exact hb.2.2
  intro i j hij
  rcases i with i | i <;> rcases j with j | j
  · change -(i.val : ℤ) - -(j.val : ℤ) < 0 at hij
    exact ha.1 i j (by change j.val ≤ i.val; omega)
  · change -(i.val : ℤ) - -(2 * (n : ℤ) - 1 - j.val) < 0 at hij
    omega
  · exact ha.2 i j
  · change -(2 * (n : ℤ) - 1 - i.val) - -(2 * (n : ℤ) - 1 - j.val) < 0 at hij
    change a.val.toBlocks₂₂ i j = 0
    rw [hblocks]
    change -a.val (.inl j) (.inl i) = 0
    rw [ha.1 j i (by change i.val ≤ j.val; omega), neg_zero]

theorem diagonal_upper (c : Ind n → K) :
    Supported (-height) 0 (Matrix.diagonal c) := by
  intro i j hij
  apply Matrix.diagonal_apply_ne
  intro h
  subst j
  exact (lt_irrefl (0 : ℤ)) (by simpa only [sub_self] using hij)

private def ambient (K : Type) [Field K] (n : ℕ) :
    Env K (Symp K n) →ₐ[K] Env K (Matrix (Ind n) (Ind n) K) :=
  inclusion (Symp K n)

theorem separate [CharZero K] (inj : H1) (surj : H2)
    (e : MvPolynomial (Fin n) K →ₐ[K] Env K (Symp K n)) (he : shifted e)
    (x : Fin n → K) (r : Symp K n) (hr : Supported height 1 r.val)
    (i j : Ind n) (hgap : height i - height j = 1) (hentry : r.val i j = 1) (p : ℕ) :
    UniversalEnvelopingAlgebra.ι K r ^ p ∉ verma e x := by
  let N : LieSubalgebra K (Matrix (Ind n) (Ind n) K) := Lower height
  let B : LieSubalgebra K (Matrix (Ind n) (Ind n) K) := Upper height
  let ψ := UniversalEnvelopingAlgebra.lift K (lowerEntry (K := K) height i j hgap)
  let χ : Env K B →ₐ[K] K := UniversalEnvelopingAlgebra.lift K
    (upperDiag height (height_injective n) Sum.inl (fun t : Fin n => x t - ((n : K) - t.val)))
  have hp : Function.Bijective (product N B) :=
    ⟨inj K _ height (height_injective n), surj K _ N B (triangular_sup height)⟩
  obtain ⟨E, hN, hB⟩ := exists_test N B hp ψ χ
  let F := ambient K n
  let J₀ : Ideal (Env K (Symp K n)) :=
    { carrier := {a | ∀ z, E (F z * F a) = 0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb z
        rw [map_add, mul_add, map_add, ha z, hb z, add_zero]
      smul_mem' := by
        intro z a ha u
        change E (F u * F (z * a)) = 0
        rw [map_mul F z a, ← mul_assoc, ← map_mul F u z]
        exact ha (u * z) }
  have hJ : verma e x ≤ J₀ := by
    apply Ideal.span_le.mpr
    rintro _ (⟨a, ha, rfl⟩ | ⟨t, rfl⟩)
    · let b : B := ⟨a.val, pos_upper a ha⟩
      have hrel : F (UniversalEnvelopingAlgebra.ι K a) =
          inclusion B (UniversalEnvelopingAlgebra.ι K b) := by
        simp only [F, ambient, inclusion_gen]; rfl
      have hchi : χ (UniversalEnvelopingAlgebra.ι K b) = 0 := by
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
        change (∑ l : Fin n, (x l - ((n : K) - l.val)) * a.val (.inl l) (.inl l)) = 0
        simp [ha.1 _ _ le_rfl]
      intro z
      rw [hrel, hB, hchi, mul_zero]
    · obtain ⟨a, ha, hshift⟩ := he t
      let b : B := ⟨a.val, ha ▸ diagonal_upper _⟩
      have hrel : F (UniversalEnvelopingAlgebra.ι K a) =
          inclusion B (UniversalEnvelopingAlgebra.ι K b) := by
        simp only [F, ambient, inclusion_gen]; rfl
      have hchi : χ (UniversalEnvelopingAlgebra.ι K b) = x t - ((n : K) - t.val) := by
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
        change (∑ l : Fin n, (x l - ((n : K) - l.val)) * a.val (.inl l) (.inl l)) = _
        simp [ha, Matrix.diagonal_apply_eq, mul_ite]
      let b' := UniversalEnvelopingAlgebra.ι K b +
        algebraMap K (Env K B) ((n : K) - t.val) - algebraMap K (Env K B) (x t)
      have hb' : χ b' = 0 := by
        have hscalar (c : K) : χ (algebraMap K (Env K B) c) = c := χ.commutes c
        dsimp only [b']
        rw [map_sub, map_add, hchi, hscalar, hscalar, sub_add_cancel, sub_self]
      have hrel' : F (e (X t) - algebraMap K _ (x t)) = inclusion B b' := by
        simp only [hshift, b', map_sub, map_add, AlgHom.commutes, hrel]
      intro z
      rw [hrel', hB, hb', mul_zero]
  let a : N := ⟨r.val, hr⟩
  have hrel : F (UniversalEnvelopingAlgebra.ι K r) =
      inclusion N (UniversalEnvelopingAlgebra.ι K a) := by
    simp only [F, ambient, inclusion_gen]; rfl
  intro hmem
  have hzero : E (F 1 * F (UniversalEnvelopingAlgebra.ι K r ^ p)) = 0 := hJ hmem 1
  rw [map_one, one_mul, map_pow, hrel, ← map_pow, hN, map_pow,
    UniversalEnvelopingAlgebra.lift_ι_apply] at hzero
  change (r.val i j) ^ p = 0 at hzero
  rw [hentry, one_pow] at hzero
  exact one_ne_zero hzero

end Symplectic

theorem main : H1 → H2 → OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 K _ _ _ k _
  dsimp only
  intro e he x m
  constructor
  · intro i _
    let a : Symp K (k + 1) :=
      ⟨Matrix.fromBlocks (Matrix.single i.succ i.castSucc 1) 0 0
        (-Matrix.single i.castSucc i.succ 1),
        (OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.symplectic_blocks _ _ _ _).2
          (by simp [Matrix.transpose_single])⟩
    have hgap : height (.inl i.succ) - height (.inl i.castSucc) = 1 := by
      change ((i.val + 1 : ℕ) : ℤ) - (i.val : ℤ) = 1
      omega
    have ha : Supported height 1 a.val := by
      intro p q hp
      rcases p with p | p <;> rcases q with q | q
      · change Matrix.single i.succ i.castSucc (1 : K) p q = 0
        apply Matrix.single_apply_of_ne
        rintro ⟨rfl, rfl⟩
        omega
      · rfl
      · rfl
      · change -Matrix.single i.castSucc i.succ (1 : K) p q = 0
        rw [Matrix.single_apply_of_ne, neg_zero]
        rintro ⟨rfl, rfl⟩
        change (2 * ((k + 1 : ℕ) : ℤ) - 1 - i.val) -
          (2 * ((k + 1 : ℕ) : ℤ) - 1 - ((i.val + 1 : ℕ) : ℤ)) < 1 at hp
        omega
    exact separate h1 h2 e he x a ha (.inl i.succ) (.inl i.castSucc) hgap
      (Matrix.single_apply_same ..) (m + 1)
  · intro _
    let j := Fin.last k
    let a : Symp K (k + 1) :=
      ⟨Matrix.fromBlocks 0 0 (Matrix.single j j 1) 0,
        (OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.symplectic_blocks _ _ _ _).2
          (by simp [Matrix.transpose_single])⟩
    have hgap : height (.inr j) - height (.inl j) = 1 := by
      change (2 * ((k + 1 : ℕ) : ℤ) - 1 - (k : ℤ)) - (k : ℤ) = 1
      omega
    have ha : Supported height 1 a.val := by
      intro p q hp
      rcases p with p | p <;> rcases q with q | q
      · rfl
      · rfl
      · change Matrix.single j j (1 : K) p q = 0
        apply Matrix.single_apply_of_ne
        rintro ⟨rfl, rfl⟩
        omega
      · rfl
    exact separate h1 h2 e he x a ha (.inr j) (.inl j) hgap
      (Matrix.single_apply_same ..) (m + 1)

end OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1


-- Credit: @bigdegenenergy

open scoped TensorProduct Matrix
namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1

local instance assocLie (A : Type) [Ring A] : LieRing A := LieRing.ofAssociativeRing

abbrev Env (K : Type) [Field K] (G : Type) [LieRing G] [LieAlgebra K G] :=
  UniversalEnvelopingAlgebra K G

def inclusion {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N : LieSubalgebra K G) : Env K N →ₐ[K] Env K G :=
  UniversalEnvelopingAlgebra.lift K ((UniversalEnvelopingAlgebra.ι K).comp N.incl)

@[simp] theorem inclusion_gen {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N : LieSubalgebra K G) (a : N) :
    inclusion N (UniversalEnvelopingAlgebra.ι K a) = UniversalEnvelopingAlgebra.ι K (a : G) := by
  simp [inclusion]

def product {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N B : LieSubalgebra K G) : Env K N ⊗[K] Env K B →ₗ[K] Env K G :=
  (LinearMap.mul' K (Env K G)).comp
    (TensorProduct.map (inclusion N).toLinearMap (inclusion B).toLinearMap)

@[simp] theorem product_tmul {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N B : LieSubalgebra K G) (a : Env K N) (b : Env K B) :
    product N B (a ⊗ₜ[K] b) = inclusion N a * inclusion B b := rfl

section Matrices

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

def Supported (w : I → ℤ) (d : ℤ) (A : Matrix I I K) : Prop :=
  ∀ i j, w i - w j < d → A i j = 0

theorem supported_mul {w : I → ℤ} {d e : ℤ} {A B : Matrix I I K}
    (ha : Supported w d A) (hb : Supported w e B) : Supported w (d + e) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : w i - w l < d
  · rw [ha i l hl, zero_mul]
  · rw [hb l j (by omega), mul_zero]

def triangular (w : I → ℤ) (d : ℤ) (hd : 0 ≤ d) : LieSubalgebra K (Matrix I I K) where
  carrier := { A | Supported w d A }
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro a b ha hb i j hij
    change a i j + b i j = 0
    rw [ha i j hij, hb i j hij, add_zero]
  smul_mem' := by
    intro c a ha i j hij
    change c * a i j = 0
    rw [ha i j hij, mul_zero]
  lie_mem' := by
    intro a b ha hb i j hij
    change (a * b) i j - (b * a) i j = 0
    rw [supported_mul ha hb i j (by omega), supported_mul hb ha i j (by omega), sub_zero]

abbrev Lower (w : I → ℤ) : LieSubalgebra K (Matrix I I K) := triangular w 1 (by omega)
abbrev Upper (w : I → ℤ) : LieSubalgebra K (Matrix I I K) := triangular (-w) 0 (by omega)

end Matrices
theorem env_word_induction {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (P : Env K G → Prop)
    (h1 : P 1) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (s : K) a, P a → P (s • a))
    (hstep : ∀ (x : G) a, P a → P (UniversalEnvelopingAlgebra.ι K x * a)) :
    ∀ a, P a := by
  let mk := UniversalEnvelopingAlgebra.mkAlgHom K G
  have hs (a : TensorAlgebra K G) : ∀ b, P b → P (mk a * b) := by
    induction a using TensorAlgebra.induction with
    | algebraMap s =>
      intro b hb
      rw [mk.commutes, ← Algebra.smul_def]
      exact hsmul s b hb
    | ι x => exact hstep x
    | mul a b ha hb =>
      intro c hc
      rw [map_mul, mul_assoc]
      exact ha _ (hb _ hc)
    | add a b ha hb =>
      intro c hc
      rw [map_add, add_mul]
      exact hadd _ _ (ha _ hc) (hb _ hc)
  intro a
  have hmk : Function.Surjective mk :=
    RingCon.mkₐ_surjective (α := K) (UniversalEnvelopingAlgebra.ringCon K G)
  obtain ⟨t, ht⟩ := hmk a
  have h := hs t 1 h1
  rw [mul_one, ht] at h
  exact h

section Ordered

variable {K G A : Type} [Field K] [LieRing G] [LieAlgebra K G]

def word (b : A → G) (l : List A) : Env K G :=
  (l.map fun a => UniversalEnvelopingAlgebra.ι K (b a)).prod

@[simp] theorem word_nil (b : A → G) : word (K := K) b [] = 1 := rfl

@[simp] theorem word_cons (b : A → G) (a : A) (l : List A) :
    word (K := K) b (a :: l) = UniversalEnvelopingAlgebra.ι K (b a) * word b l := rfl

@[simp] theorem word_append (b : A → G) (l l' : List A) :
    word (K := K) b (l ++ l') = word b l * word b l' := by
  simp [word]

def shorter (b : A → G) (d : ℕ) : Submodule K (Env K G) :=
  Submodule.span K {u | ∃ l : List A, l.length < d ∧ u = word b l}

theorem shorter_mono (b : A → G) {d e : ℕ} (hle : d ≤ e) :
    shorter (K := K) b d ≤ shorter b e := by
  apply Submodule.span_mono
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l, lt_of_lt_of_le hl hle, rfl⟩

theorem left_shorter (b : A → G) (a : A) {u : Env K G} {d : ℕ}
    (hu : u ∈ shorter b d) : word b [a] * u ∈ shorter b (d + 1) := by
  apply Submodule.span_induction (p := fun u _ => word b [a] * u ∈ shorter b (d + 1)) _ _ _ _ hu
  · rintro _ ⟨l, hl, rfl⟩
    rw [← word_append]
    exact Submodule.subset_span ⟨a :: l, by simp only [List.length_cons]; omega, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [mul_add]
    exact (shorter b (d + 1)).add_mem hx hy
  · intro s y _ hy
    rw [mul_smul_comm]
    exact (shorter b (d + 1)).smul_mem s hy

theorem prepend_spanned (b : A → G) (l : List A) {v : G}
    (hv : v ∈ Submodule.span K (Set.range b)) :
    UniversalEnvelopingAlgebra.ι K v * word b l ∈ shorter b (l.length + 2) := by
  apply Submodule.span_induction
    (p := fun v _ => UniversalEnvelopingAlgebra.ι K v * word b l ∈ shorter b (l.length + 2)) _ _ _ _ hv
  · rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨a :: l, by simp only [List.length_cons]; omega, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add, add_mul]
    exact (shorter b _).add_mem hx hy
  · intro s y _ hy
    rw [map_smul, smul_mul_assoc]
    exact (shorter b _).smul_mem s hy

theorem word_perm_shorter (b : A → G) (hb : Submodule.span K (Set.range b) = ⊤)
    {l l' : List A} (hp : l.Perm l') :
    word (K := K) b l - word b l' ∈ shorter b l.length := by
  induction hp with
  | nil => simp
  | cons a h ih =>
    simpa only [List.length_cons, word_cons, word_nil, mul_one, mul_sub] using left_shorter b a ih
  | swap a c l =>
    simp only [word_cons, List.length_cons, ← mul_assoc, ← sub_mul]
    have he := (UniversalEnvelopingAlgebra.ι K (L := G)).map_lie (x := b c) (y := b a)
    change UniversalEnvelopingAlgebra.ι K ⁅b c, b a⁆ =
      UniversalEnvelopingAlgebra.ι K (b c) * UniversalEnvelopingAlgebra.ι K (b a) -
      UniversalEnvelopingAlgebra.ι K (b a) * UniversalEnvelopingAlgebra.ι K (b c) at he
    rw [← he]
    exact prepend_spanned b l (hb.symm ▸ Submodule.mem_top)
  | trans h g ih ig =>
    rw [← h.length_eq] at ig
    simpa only [sub_add_sub_cancel] using (shorter b _).add_mem ih ig

abbrev Ordered (A : Type) [LE A] := {l : List A // l.Pairwise (· ≤ ·)}

theorem ordered_span (b : A → G) [LinearOrder A]
    (hb : Submodule.span K (Set.range b) = ⊤) :
    Submodule.span K (Set.range (fun a : Ordered A => word (K := K) b a.val)) = ⊤ := by
  let R := Submodule.span K (Set.range (fun a : Ordered A => word (K := K) b a.val))
  have mem_word (d : ℕ) (l : List A) (hlen : l.length = d) : word b l ∈ R := by
    induction d using Nat.strong_induction_on generalizing l with
    | h d ih =>
      let t := l.mergeSort (fun a c => a ≤ c)
      have ht : t.Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
      have hm : word b t ∈ R := Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩
      have hsub : shorter b d ≤ R := by
        apply Submodule.span_le.mpr
        rintro _ ⟨u, hu, rfl⟩
        exact ih u.length hu u rfl
      have hp : l.Perm t := (List.mergeSort_perm _ _).symm
      have hδ := word_perm_shorter b hb hp
      rw [hlen] at hδ
      simpa only [sub_add_cancel] using R.add_mem (hsub hδ) hm
  have hstep (x : G) (u : Env K G) (hu : u ∈ R) :
      UniversalEnvelopingAlgebra.ι K x * u ∈ R := by
    have hx : x ∈ Submodule.span K (Set.range b) := hb.symm ▸ Submodule.mem_top
    apply Submodule.span_induction
      (p := fun x _ => UniversalEnvelopingAlgebra.ι K x * u ∈ R) _ _ _ _ hx
    · rintro _ ⟨a, rfl⟩
      apply Submodule.span_induction
        (p := fun u _ => UniversalEnvelopingAlgebra.ι K (b a) * u ∈ R) _ _ _ _ hu
      · rintro _ ⟨l, rfl⟩
        exact mem_word _ (a :: l.val) rfl
      · simp
      · intro y z _ _ hy hz
        rw [mul_add]
        exact R.add_mem hy hz
      · intro s y _ hy
        rw [mul_smul_comm]
        exact R.smul_mem s hy
    · simp
    · intro y z _ _ hy hz
      rw [map_add, add_mul]
      exact R.add_mem hy hz
    · intro s y _ hy
      rw [map_smul, smul_mul_assoc]
      exact R.smul_mem s hy
  apply top_unique
  intro u _
  exact env_word_induction (fun u => u ∈ R) (mem_word 0 [] rfl)
    (fun _ _ => R.add_mem) (fun s _ => R.smul_mem s) hstep u

end Ordered
namespace Symbol

open MvPolynomial

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable {A : Type}

abbrev Label (I : Type) := I × I
abbrev Q (K I : Type) [Field K] := MvPolynomial (Label I ⊕ Label I) K
abbrev P (K I : Type) [Field K] := MvPolynomial (Label I) K

noncomputable def coordinates : Matrix I I (Q K I) := fun i j => X (.inl (i, j))

noncomputable def deriv (a : Matrix I I K) : Derivation K (Q K I) (Q K I) :=
  mkDerivation K (Sum.elim (fun ij => ((coordinates : Matrix I I (Q K I)) * a.map (C : K →+* Q K I)) ij.1 ij.2) 0)

@[simp] theorem deriv_matrix (a : Matrix I I K) (i j : I) :
    deriv a (X (.inl (i,j))) = ((coordinates : Matrix I I (Q K I)) * a.map (C : K →+* Q K I)) i j :=
  mkDerivation_X _ _ _

@[simp] theorem deriv_symbol (a : Matrix I I K) (ij : Label I) :
    deriv a (X (.inr ij)) = 0 := mkDerivation_X _ _ _

theorem deriv_matrix_mul (a b : Matrix I I K) (i j : I) :
    deriv a (((coordinates : Matrix I I (Q K I)) * b.map (C : K →+* Q K I)) i j) =
      (((coordinates : Matrix I I (Q K I)) * a.map (C : K →+* Q K I) * b.map (C : K →+* Q K I))) i j := by
  simp only [Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul, Matrix.map_apply,
    ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, zero_mul, mul_zero, add_zero,
    zero_add, coordinates, deriv_matrix, Matrix.mul_apply, mul_comm]

noncomputable def matrixEnd : Matrix I I K →ₗ⁅K⁆ Module.End K (Q K I) where
  toFun a := (deriv a).toLinearMap
  map_add' a b := by
    have h : deriv (a + b) = deriv a + deriv b := by
      apply MvPolynomial.derivation_ext
      intro x
      rcases x with ⟨i,j⟩ | ij
      · simp only [deriv_matrix, Derivation.add_apply, Matrix.map_add _ (map_add C),
          Matrix.mul_add, Matrix.add_apply]
      · simp only [deriv_symbol, Derivation.add_apply, add_zero]
    exact congrArg Derivation.toLinearMap h
  map_smul' c a := by
    have h : deriv (c • a) = c • deriv a := by
      apply MvPolynomial.derivation_ext
      intro x
      rcases x with ⟨i,j⟩ | ij
      · rw [deriv_matrix, Derivation.smul_apply, deriv_matrix, Matrix.mul_apply, Matrix.mul_apply]
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
        simp only [Algebra.smul_def, ← algebraMap_eq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      · simp only [deriv_symbol, Derivation.smul_apply, smul_zero]
    exact congrArg Derivation.toLinearMap h
  map_lie' {a b} := by
    have h : ⁅deriv a, deriv b⁆ = deriv (a * b - b * a) := by
      apply MvPolynomial.derivation_ext
      intro x
      rcases x with ⟨i,j⟩ | ij
      · rw [Derivation.commutator_apply, deriv_matrix, deriv_matrix_mul,
          deriv_matrix, deriv_matrix_mul, deriv_matrix, Matrix.map_sub, Matrix.map_mul,
          Matrix.map_mul, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Matrix.sub_apply]
        exact map_sub C
      · simp only [Derivation.commutator_apply, deriv_symbol, map_zero, sub_zero]
    exact (congrArg Derivation.toLinearMap h).symm.trans Derivation.commutator_coe_linear_map

noncomputable def representation : Env K (Matrix I I K) →ₐ[K] Module.End K (Q K I) :=
  UniversalEnvelopingAlgebra.lift K matrixEnd

theorem representation_gen (a : Matrix I I K) (f : Q K I) :
    representation (UniversalEnvelopingAlgebra.ι K a) f = deriv a f := by
  rw [representation, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

noncomputable def ev : Q K I →ₐ[K] P K I :=
  aeval (Sum.elim (fun ij => if ij.1 = ij.2 then 1 else 0) X)

noncomputable def testPoly : Q K I :=
  ∑ ij : Label I, (X (.inl ij) - C (if ij.1 = ij.2 then 1 else 0)) * X (.inr ij)

theorem ev_test : ev (testPoly : Q K I) = 0 := by
  simp [ev, testPoly]

theorem ev_deriv_test (a : Matrix I I K) :
    ev (deriv a testPoly) = ∑ ij : Label I, C (a ij.1 ij.2) * X ij := by
  rw [testPoly, map_sum, map_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  simp only [Derivation.leibniz, smul_eq_mul, deriv_symbol, mul_zero, zero_add, add_zero,
    map_sub, ← algebraMap_eq, Derivation.map_algebraMap, sub_zero, deriv_matrix, map_mul,
    ev, aeval_X, Sum.elim_inr]
  rw [mul_comm (X (i,j))]
  congr 1
  rw [Matrix.mul_apply, map_sum]
  simp [coordinates, Matrix.map_apply, Matrix.one_apply]

theorem ev_deriv_single (i j : I) :
    ev (deriv (Matrix.single i j (1 : K)) testPoly) = X (i,j) := by
  rw [ev_deriv_test, Finset.sum_eq_single (i,j)]
  · simp
  · rintro ⟨k,l⟩ _ h
    rw [Matrix.single_apply_of_ne, map_zero, zero_mul]
    rintro ⟨rfl, rfl⟩
    exact h rfl
  · simp

theorem power_remainder (b : A → Matrix I I K) (l : List A) (d : ℕ) (f : Q K I) :
    ∃ r : Q K I, representation (word b l) (f ^ (d + l.length)) =
      (((d + l.length).descFactorial l.length : ℕ) : Q K I) *
        f ^ d * (l.map (fun a => deriv (b a) f)).prod + f ^ (d + 1) * r := by
  induction l generalizing d with
  | nil => exact ⟨0, by simp [Module.End.one_apply]⟩
  | cons a l ih =>
    obtain ⟨r, hr⟩ := ih (d + 1)
    have hn : d + (a :: l).length = d + 1 + l.length := by simp only [List.length_cons]; omega
    let c : ℕ := (d + 1 + l.length).descFactorial l.length
    let s : Q K I := (l.map fun a => deriv (b a) f).prod
    let D := deriv (b a)
    change representation (word b l) (f ^ (d + 1 + l.length)) =
      (c : Q K I) * f ^ (d + 1) * s + f ^ (d + 2) * r at hr
    have hd1 : D (f ^ (d + 1)) = (d + 1 : Q K I) * f ^ d * D f := by
      simp [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_assoc]
    have hd2 : D (f ^ (d + 2)) = (d + 2 : Q K I) * f ^ (d + 1) * D f := by
      simp [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_assoc]
    have hc : D (c : Q K I) = 0 := by
      rw [← map_natCast (algebraMap K (Q K I)), D.map_algebraMap]
    refine ⟨(c : Q K I) * D s + f * D r + (d + 2 : Q K I) * D f * r, ?_⟩
    rw [hn, word_cons, map_mul, Module.End.mul_apply, representation_gen, hr]
    change D _ = _
    rw [map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, hd1, hd2, hc]
    simp only [List.length_cons, List.map_cons, List.prod_cons, smul_eq_mul, zero_mul, mul_zero,
      add_zero, Nat.descFactorial_succ, show d + 1 + l.length - l.length = d + 1 by omega,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ _ (d + 1)]
    refold_let c s D
    ring

def term (ij : Label I) : Matrix I I K := Matrix.single ij.1 ij.2 1

theorem eval_word {l : List (Label I)} {d : ℕ} (h : l.length ≤ d) :
    ev (representation (word (term (K := K)) l) (testPoly ^ d)) =
      if l.length = d then ((d.factorial : ℕ) : P K I) * (l.map X).prod else 0 := by
  let k := d - l.length
  have hd : d = k + l.length := by omega
  obtain ⟨r, hr⟩ := power_remainder (K := K) term l k testPoly
  rw [← hd] at hr
  rw [hr, map_add, map_mul, map_mul, map_mul, map_natCast, map_pow, map_pow,
    ev_test, zero_pow (by omega : k + 1 ≠ 0), zero_mul, add_zero, map_list_prod]
  simp only [List.map_map, Function.comp_def, term, ev_deriv_single]
  split_ifs with he
  · have hk : k = 0 := by omega
    simp [hk, he, Nat.descFactorial_self]
  · simp [zero_pow (by omega : k ≠ 0)]

end Symbol
section Independent

open MvPolynomial

variable {K I T : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

noncomputable def exponent (l : List (I × I)) : (I × I) →₀ ℕ :=
  Multiset.toFinsupp (l : Multiset (I × I))

theorem prod_X_eq (l : List (I × I)) :
    (l.map (X : I × I → Symbol.P K I)).prod = monomial (exponent l) 1 := by
  induction l with
  | nil => simp [exponent, List.prod_nil, ← C_apply]
  | cons a l ih =>
    have ht : exponent (a :: l) = exponent l + Finsupp.single a 1 := by
      change Multiset.toFinsupp (a ::ₘ (l : Multiset (I × I))) = _
      rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, add_comm]
      rfl
    simp only [List.map_cons, List.prod_cons, ht, monomial_add_single, pow_one, ih, mul_comm]

theorem word_independent (w : T → List (I × I)) (hw : Function.Injective (exponent ∘ w)) :
    LinearIndependent K (fun t => word (K := K) (Symbol.term (K := K)) (w t)) := by
  classical
  rw [linearIndependent_iff']
  intro s c he t ht
  by_contra hct
  let s' := s.filter (fun i => c i ≠ 0)
  have hs' : s'.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, hct⟩⟩
  obtain ⟨q, hq, hmax⟩ := s'.exists_max_image (fun i => (w i).length) hs'
  let d := (w q).length
  let E : Env K (Matrix I I K) →ₗ[K] K :=
    (lcoeff K (exponent (w q))).comp
      (Symbol.ev.toLinearMap.comp ((LinearMap.applyₗ (R := K) (Symbol.testPoly ^ d)).comp
        Symbol.representation.toLinearMap))
  have eval (i : T) (hi : i ∈ s') :
      E (word (K := K) (Symbol.term (K := K)) (w i)) = if i = q then (d.factorial : K) else 0 := by
    change coeff (exponent (w q)) (Symbol.ev
      (Symbol.representation (word Symbol.term (w i)) (Symbol.testPoly ^ d))) = _
    rw [Symbol.eval_word (hmax i hi)]
    by_cases h : i = q
    · subst i
      rw [if_pos rfl, if_pos rfl, prod_X_eq, ← map_natCast C, coeff_C_mul,
        coeff_monomial, if_pos rfl, mul_one]
    · rw [if_neg h]
      split_ifs
      · have hh : exponent (w q) ≠ exponent (w i) := fun he => h (hw he.symm)
        rw [prod_X_eq, ← map_natCast C, coeff_C_mul, coeff_monomial, if_neg (Ne.symm hh), mul_zero]
      · exact coeff_zero _
  have hsum : ∑ i ∈ s', c i • word (K := K) (Symbol.term (K := K)) (w i) = 0 := by
    rw [← he]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hs
    have hz : c i = 0 := Classical.not_not.mp (fun h => hs (Finset.mem_filter.mpr ⟨hi, h⟩))
    rw [hz, zero_smul]
  have hz := congrArg E hsum
  simp only [map_sum, map_zero, map_smul, smul_eq_mul] at hz
  have hsum' : ∑ i ∈ s', c i * E (word (K := K) (Symbol.term (K := K)) (w i)) =
      c q * (d.factorial : K) := by
    rw [Finset.sum_eq_single_of_mem q hq]
    · rw [eval q hq, if_pos rfl]
    · intro i hi hne
      rw [eval i hi, if_neg hne, mul_zero]
  rw [hsum'] at hz
  exact (Finset.mem_filter.mp hq).2
    ((mul_eq_zero.mp hz).resolve_right (Nat.cast_ne_zero.mpr d.factorial_ne_zero))

end Independent

section TensorSpan

variable {K U V A B : Type} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]

theorem span_pairs (u : A → U) (v : B → V) (hu : Submodule.span K (Set.range u) = ⊤)
    (hv : Submodule.span K (Set.range v) = ⊤) :
    Submodule.span K (Set.range (fun p : A × B => u p.1 ⊗ₜ[K] v p.2)) = ⊤ := by
  let R := Submodule.span K (Set.range (fun p : A × B => u p.1 ⊗ₜ[K] v p.2))
  have htmul (a : U) (b : V) : a ⊗ₜ[K] b ∈ R := by
    have ha : a ∈ Submodule.span K (Set.range u) := hu.symm ▸ Submodule.mem_top
    have hb : b ∈ Submodule.span K (Set.range v) := hv.symm ▸ Submodule.mem_top
    apply Submodule.span_induction (p := fun a _ => a ⊗ₜ[K] b ∈ R) _ _ _ _ ha
    · rintro _ ⟨i, rfl⟩
      apply Submodule.span_induction (p := fun b _ => u i ⊗ₜ[K] b ∈ R) _ _ _ _ hb
      · rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨(i, j), rfl⟩
      · simp
      · intro x y _ _ hx hy
        rw [TensorProduct.tmul_add]
        exact R.add_mem hx hy
      · intro z x _ hx
        rw [TensorProduct.tmul_smul]
        exact R.smul_mem z hx
    · simp
    · intro x y _ _ hx hy
      rw [TensorProduct.add_tmul]
      exact R.add_mem hx hy
    · intro z x _ hx
      rw [← TensorProduct.smul_tmul']
      exact R.smul_mem z hx
  apply top_unique
  rw [← TensorProduct.span_tmul_eq_top]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, b, rfl⟩
  exact htmul a b

end TensorSpan

section MatrixBasis

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

abbrev IndL (w : I → ℤ) := {p : I × I // w p.2 < w p.1}
abbrev IndU (w : I → ℤ) := {p : I × I // ¬ w p.2 < w p.1}

def basisL (w : I → ℤ) (p : IndL w) : Lower (K := K) w :=
  ⟨Symbol.term p.val, by
    intro i j h
    apply Matrix.single_apply_of_ne
    intro he
    have hp := p.property
    rw [he.1, he.2] at hp
    omega⟩

def basisU (w : I → ℤ) (p : IndU w) : Upper (K := K) w :=
  ⟨Symbol.term p.val, by
    intro i j h
    apply Matrix.single_apply_of_ne
    intro he
    have hp := p.property
    rw [he.1, he.2] at hp
    simp only [Pi.neg_apply] at h
    omega⟩

theorem span_singles (S : LieSubalgebra K (Matrix I I K)) (p : I × I → Prop)
    [DecidablePred p] (b : {q // p q} → S)
    (hb : ∀ q, (b q).val = Symbol.term q.val)
    (hs : ∀ (a : S) i j, ¬ p (i,j) → a.val i j = 0) :
    Submodule.span K (Set.range b) = ⊤ := by
  apply top_unique
  intro a _
  let u : I × I → S := fun q => if h : p q then a.val q.1 q.2 • b ⟨q,h⟩ else 0
  have hu : ∀ q, u q ∈ Submodule.span K (Set.range b) := by
    intro q
    by_cases h : p q
    · dsimp only [u]
      rw [dif_pos h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · simp [u, h]
  have he : a = ∑ q, u q := by
    apply Subtype.ext
    ext i j
    change a.val i j = S.incl (∑ q, u q) i j
    rw [map_sum, Matrix.sum_apply, Finset.sum_eq_single_of_mem (i,j) (Finset.mem_univ _)]
    · change a.val i j = (u (i,j)).val i j
      by_cases h : p (i,j)
      · dsimp only [u]
        rw [dif_pos h]
        change a.val i j = a.val i j * (b ⟨(i,j),h⟩).val i j
        rw [hb, Symbol.term, Matrix.single_apply_same, mul_one]
      · simp [u, h, hs a i j h]
    · rintro ⟨l,k⟩ _ hne
      by_cases h : p (l,k)
      · dsimp only [u]
        rw [dif_pos h]
        change a.val l k * ((b ⟨(l,k), h⟩).val i j) = 0
        rw [hb, Symbol.term, Matrix.single_apply_of_ne, mul_zero]
        exact fun he => hne (Prod.ext he.1 he.2)
      · simp [u, h]
  rw [he]
  exact Submodule.sum_mem _ (fun q _ => hu q)

theorem span_basisL (w : I → ℤ) : Submodule.span K (Set.range (basisL (K := K) w)) = ⊤ :=
  span_singles _ _ (basisL w) (fun _ => rfl) (by
    intro a i j h
    change ¬ w j < w i at h
    exact a.property i j (by omega))

theorem span_basisU (w : I → ℤ) : Submodule.span K (Set.range (basisU (K := K) w)) = ⊤ :=
  span_singles _ _ (basisU w) (fun _ => rfl) (by
    intro a i j h
    change ¬ ¬ w j < w i at h
    exact a.property i j (by simp only [Pi.neg_apply]; omega))

theorem inclusion_word {G A : Type} [LieRing G] [LieAlgebra K G] (S : LieSubalgebra K G)
    (b : A → S) (labels : A → I × I) (f : I × I → G)
    (hb : ∀ a, (b a : G) = f (labels a)) (l : List A) :
    inclusion S (word b l) = word f (l.map labels) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [word_cons, map_mul, inclusion_gen, List.map_cons, hb, ih]

theorem split_exponent_injective (w : I → ℤ) [LinearOrder (IndL w)] [LinearOrder (IndU w)] :
    Function.Injective (fun p : Ordered (IndL w) × Ordered (IndU w) =>
      exponent (p.1.val.map Subtype.val ++ p.2.val.map Subtype.val)) := by
  intro p q h
  have hm := Multiset.toFinsupp.injective h
  have hp : (p.1.val.map Subtype.val ++ p.2.val.map Subtype.val).Perm
      (q.1.val.map Subtype.val ++ q.2.val.map Subtype.val) :=
    Multiset.coe_eq_coe.mp hm
  let lower : I × I → Bool := fun a => decide (w a.2 < w a.1)
  have hl (l : List (IndL w)) :
      (l.map Subtype.val).filter lower = l.map Subtype.val := by
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact decide_eq_true b.property
  have hu (l : List (IndU w)) :
      (l.map Subtype.val).filter lower = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    simpa only [lower, decide_eq_true_eq] using b.property
  have hl' (l : List (IndL w)) :
      (l.map Subtype.val).filter (fun a => !lower a) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    simp [lower, b.property]
  have hu' (l : List (IndU w)) :
      (l.map Subtype.val).filter (fun a => !lower a) = l.map Subtype.val := by
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    simp [lower, b.property]
  apply Prod.ext <;> apply Subtype.ext
  · apply List.Perm.eq_of_pairwise' p.1.property q.1.property
    apply (List.map_perm_map_iff Subtype.val_injective).mp
    simpa only [List.filter_append, hl, hu, List.append_nil] using hp.filter lower
  · apply List.Perm.eq_of_pairwise' p.2.property q.2.property
    apply (List.map_perm_map_iff Subtype.val_injective).mp
    simpa only [List.filter_append, hl', hu', List.nil_append] using hp.filter (fun a => !lower a)

theorem triangular_injective_ordered [CharZero K] (w : I → ℤ)
    [LinearOrder (IndL w)] [LinearOrder (IndU w)] :
    Function.Injective (product (Lower (K := K) w) (Upper w)) := by
  classical
  let u (v : Ordered (IndL w)) := word (K := K) (basisL (K := K) w) v.val
  let v (v : Ordered (IndU w)) := word (K := K) (basisU (K := K) w) v.val
  let p (q : Ordered (IndL w) × Ordered (IndU w)) := u q.1 ⊗ₜ[K] v q.2
  let M := product (Lower (K := K) w) (Upper w)
  have hu : Submodule.span K (Set.range u) = ⊤ := ordered_span _ (span_basisL w)
  have hv : Submodule.span K (Set.range v) = ⊤ := ordered_span _ (span_basisU w)
  have hp : Submodule.span K (Set.range p) = ⊤ := span_pairs u v hu hv
  let labels (q : Ordered (IndL w) × Ordered (IndU w)) :=
    q.1.val.map Subtype.val ++ q.2.val.map Subtype.val
  have hlabels : Function.Injective (exponent ∘ labels) := split_exponent_injective w
  have he : M ∘ p = (fun q => word (K := K) Symbol.term (labels q)) := by
    funext q
    dsimp only [Function.comp_apply, M, p, u, v, labels]
    rw [product_tmul, inclusion_word _ _ Subtype.val Symbol.term (fun _ => rfl),
      inclusion_word _ _ Subtype.val Symbol.term (fun _ => rfl), word_append]
  have hi : LinearIndependent K (M ∘ p) := he.symm ▸ word_independent labels hlabels
  change Function.Injective M
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hpre : Function.Surjective (Finsupp.linearCombination K p) :=
    LinearMap.range_eq_top.mp ((Finsupp.range_linearCombination K (v := p)).trans hp)
  obtain ⟨c, hc⟩ := hpre z
  have hz' : Finsupp.linearCombination K (M ∘ p) c = 0 := by
    rw [← Finsupp.apply_linearCombination K, hc]
    exact hz
  rw [← hc, linearIndependent_iff.mp hi c hz', map_zero]

theorem triangular_injective : OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro K I _ _ _ _ w _
  classical
  letI : LinearOrder (IndL w) := LinearOrder.lift'
    (Fintype.equivFin (IndL w)) (Fintype.equivFin (IndL w)).injective
  letI : LinearOrder (IndU w) := LinearOrder.lift'
    (Fintype.equivFin (IndU w)) (Fintype.equivFin (IndU w)).injective
  exact triangular_injective_ordered w

end MatrixBasis
end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1


-- Credit: @bigdegenenergy

open scoped TensorProduct
namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2

local instance assocLie (A : Type) [Ring A] : LieRing A := LieRing.ofAssociativeRing

abbrev Env (K : Type) [Field K] (G : Type) [LieRing G] [LieAlgebra K G] :=
  UniversalEnvelopingAlgebra K G

def inclusion {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N : LieSubalgebra K G) : Env K N →ₐ[K] Env K G :=
  UniversalEnvelopingAlgebra.lift K ((UniversalEnvelopingAlgebra.ι K).comp N.incl)

@[simp] theorem inclusion_gen {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N : LieSubalgebra K G) (a : N) :
    inclusion N (UniversalEnvelopingAlgebra.ι K a) = UniversalEnvelopingAlgebra.ι K (a : G) := by
  simp [inclusion]

def product {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N B : LieSubalgebra K G) : Env K N ⊗[K] Env K B →ₗ[K] Env K G :=
  (LinearMap.mul' K (Env K G)).comp
    (TensorProduct.map (inclusion N).toLinearMap (inclusion B).toLinearMap)

@[simp] theorem product_tmul {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (N B : LieSubalgebra K G) (a : Env K N) (b : Env K B) :
    product N B (a ⊗ₜ[K] b) = inclusion N a * inclusion B b := rfl

theorem env_word_induction {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]
    (P : Env K G → Prop)
    (h1 : P 1) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (s : K) a, P a → P (s • a))
    (hstep : ∀ (x : G) a, P a → P (UniversalEnvelopingAlgebra.ι K x * a)) :
    ∀ a, P a := by
  let mk := UniversalEnvelopingAlgebra.mkAlgHom K G
  have hs (a : TensorAlgebra K G) : ∀ b, P b → P (mk a * b) := by
    induction a using TensorAlgebra.induction with
    | algebraMap s =>
      intro b hb
      rw [mk.commutes, ← Algebra.smul_def]
      exact hsmul s b hb
    | ι x => exact hstep x
    | mul a b ha hb =>
      intro c hc
      rw [map_mul, mul_assoc]
      exact ha _ (hb _ hc)
    | add a b ha hb =>
      intro c hc
      rw [map_add, add_mul]
      exact hadd _ _ (ha _ hc) (hb _ hc)
  intro a
  have hmk : Function.Surjective mk :=
    RingCon.mkₐ_surjective (α := K) (UniversalEnvelopingAlgebra.ringCon K G)
  obtain ⟨t, ht⟩ := hmk a
  have h := hs t 1 h1
  rw [mul_one, ht] at h
  exact h

theorem enveloping_surjective : OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro K G _ _ _ N B hsum
  let R := (product N B).range
  have pure_mem (a : Env K N) (b : Env K B) : inclusion N a * inclusion B b ∈ R :=
    ⟨a ⊗ₜ[K] b, product_tmul N B a b⟩
  have n_left (a : Env K N) {z : Env K G} (hz : z ∈ R) : inclusion N a * z ∈ R := by
    obtain ⟨t, rfl⟩ := hz
    induction t using TensorProduct.induction_on with
    | zero => simp [R]
    | tmul c d =>
      rw [product_tmul, ← mul_assoc, ← map_mul]
      exact pure_mem _ _
    | add c d hc hd =>
      rw [map_add, mul_add]
      exact R.add_mem hc hd
  have decompose (y : G) : ∃ a : N, ∃ b : B, (a : G) + (b : G) = y := by
    have hy : y ∈ N.toSubmodule ⊔ B.toSubmodule := hsum.symm ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hy
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩
  have b_pure (a : Env K N) : ∀ (y : B) (b : Env K B),
      UniversalEnvelopingAlgebra.ι K (y : G) * (inclusion N a * inclusion B b) ∈ R := by
    induction a using env_word_induction with
    | h1 =>
      intro y b
      simpa only [map_one, one_mul, inclusion_gen, map_mul] using
        pure_mem 1 (UniversalEnvelopingAlgebra.ι K y * b)
    | hadd a c ha hc =>
      intro y b
      rw [map_add, add_mul, mul_add]
      exact R.add_mem (ha y b) (hc y b)
    | hsmul s a ha =>
      intro y b
      rw [map_smul, smul_mul_assoc, mul_smul_comm]
      exact R.smul_mem s (ha y b)
    | hstep x a ha =>
      intro y b
      let i : G →ₗ⁅K⁆ Env K G := UniversalEnvelopingAlgebra.ι K
      obtain ⟨n, b₀, hbr⟩ := decompose ⁅(y : G), (x : G)⁆
      have hswap : i (y : G) * i (x : G) =
          i (x : G) * i (y : G) + (i (n : G) + i (b₀ : G)) := by
        rw [← map_add, hbr, i.map_lie]
        change _ = _ + (_ - _)
        abel
      rw [map_mul, inclusion_gen, mul_assoc (i (x : G)), ← mul_assoc (i (y : G)), hswap,
        add_mul, add_mul, mul_assoc (i (x : G)) (i (y : G))]
      refine R.add_mem ?_ (R.add_mem ?_ (ha b₀ b))
      · rw [← inclusion_gen N x]
        exact n_left _ (ha y b)
      · rw [← inclusion_gen N n]
        exact n_left _ (pure_mem a b)
  have b_left (y : B) {z : Env K G} (hz : z ∈ R) :
      UniversalEnvelopingAlgebra.ι K (y : G) * z ∈ R := by
    obtain ⟨t, rfl⟩ := hz
    induction t using TensorProduct.induction_on with
    | zero => simp [R]
    | tmul a b => simpa only [product_tmul] using b_pure a y b
    | add a b ha hb =>
      rw [map_add, mul_add]
      exact R.add_mem ha hb
  intro z
  apply env_word_induction (fun z => z ∈ R) _ _ _ _ z
  · simpa only [map_one, mul_one] using pure_mem 1 1
  · exact fun a b => R.add_mem
  · exact fun s a => R.smul_mem s
  · intro y a ha
    obtain ⟨n, b, rfl⟩ := decompose y
    simp only [map_add, add_mul]
    exact R.add_mem (inclusion_gen N n ▸ n_left _ ha) (b_left b ha)
end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2

theorem result : OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H3 :=
  OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1.main
    OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1.triangular_injective
    OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2.enveloping_surjective

end Child2

namespace Child3

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H4

open MvPolynomial
open scoped Matrix
open OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1

abbrev L (K : Type) [Field K] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) K
abbrev U (K : Type) [Field K] (n : ℕ) := UniversalEnvelopingAlgebra K (L K n)
abbrev P (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K
abbrev ι {K : Type} [Field K] {n : ℕ} : L K n → U K n :=
  fun a => UniversalEnvelopingAlgebra.ι K a

def positive {K : Type} [Field K] {n : ℕ} (a : L K n) : Prop :=
  (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
  (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)

def shifted {K : Type} [Field K] {n : ℕ} (e : P K n →ₐ[K] U K n) : Prop :=
  ∀ i, ∃ h : L K n, h.val = Matrix.diagonal
      (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
    e (X i) = ι h + algebraMap K (U K n) ((n : K) - i.val)

def verma {K : Type} [Field K] {n : ℕ} (e : P K n →ₐ[K] U K n)
    (x : Fin n → K) : Ideal (U K n) :=
  Ideal.span ({a | ∃ b : L K n, positive b ∧ a = ι b} ∪
    Set.range (fun i => e (X i) - algebraMap K (U K n) (x i)))

section LongRoot

variable {K : Type} [Field K] {n : ℕ}

/-- A positive element whose `(p, q)` entry vanishes. -/
def good (p q : Fin n ⊕ Fin n) (t : L K n) : Prop := positive t ∧ t.val p q = 0

noncomputable def longRoot (j : Fin n) : L K n :=
  ⟨Matrix.fromBlocks 0 0 (Matrix.single j j 1) 0, by
    simp [symplectic_blocks, Matrix.transpose_single]⟩

noncomputable def shortRoot (i j : Fin n) : L K n :=
  ⟨Matrix.fromBlocks (Matrix.single j i 1) 0 0 (-Matrix.single i j 1), by
    simp [symplectic_blocks, Matrix.transpose_single]⟩

private theorem longRoot_eq (j : Fin n) :
    (longRoot (K := K) j).val = Matrix.single (.inr j) (.inl j) 1 := by
  ext (a | a) (b | b) <;> simp [longRoot, Matrix.single]

private theorem bottomRight (a : L K n) (i j : Fin n) :
    a.val (.inr i) (.inr j) = -a.val (.inl j) (.inl i) := by
  have ha := a.property
  nth_rw 1 [← Matrix.fromBlocks_toBlocks a.val] at ha
  have h := ((symplectic_blocks _ _ _ _).mp ha).2.2
  exact congrFun (congrFun h i) j

private theorem diagonal_single (d : Fin n ⊕ Fin n → K) (u v : Fin n ⊕ Fin n) :
    Matrix.diagonal d * Matrix.single u v 1 - Matrix.single u v 1 * Matrix.diagonal d =
      (d u - d v) • Matrix.single u v 1 := by
  ext a b
  by_cases hu : u = a <;> by_cases hv : v = b <;>
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single, hu, hv]

private theorem single_comm (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (u v s t : Fin n ⊕ Fin n) :
    (M * Matrix.single u v (1 : K) - Matrix.single u v (1 : K) * M) s t =
      (if t = v then M s u else 0) - (if s = u then M v t else 0) := by
  rw [Matrix.sub_apply]
  by_cases hs : s = u <;> by_cases ht : t = v <;>
    simp [hs, ht, Matrix.mul_single_apply_of_ne, Matrix.single_mul_apply_of_ne]

private theorem cartan_long (i j : Fin n) (h : L K n)
    (hh : h.val = Matrix.diagonal
      (Sum.elim (fun s => if i = s then 1 else 0) (fun s => if i = s then -1 else 0))) :
    ⁅h, longRoot (K := K) j⁆ = (if i = j then (-2 : K) else 0) • longRoot (K := K) j := by
  apply Subtype.ext
  change h.val * (longRoot (K := K) j).val - (longRoot (K := K) j).val * h.val =
    _ • (longRoot (K := K) j).val
  rw [longRoot_eq, hh, diagonal_single]
  simp only [Sum.elim_inl, Sum.elim_inr]
  split_ifs <;> norm_num

-- The `(inl j, inr j)` component of `⁅a, longRoot j⁆` is cancelled by the coroot.
private theorem long_deviation (j : Fin n) (hj : ∀ i : Fin n, i ≤ j) (h : L K n)
    (hh : h.val = Matrix.diagonal
      (Sum.elim (fun s => if j = s then 1 else 0) (fun s => if j = s then -1 else 0)))
    (a : L K n) (ha : positive a) :
    good (.inl j) (.inr j) (⁅a, longRoot j⁆ - a.val (.inl j) (.inr j) • h) := by
  refine ⟨⟨fun i k hk => ?_, fun i k => ?_⟩, ?_⟩ <;>
    change (a.val * (longRoot (K := K) j).val - (longRoot (K := K) j).val * a.val) _ _ -
      _ * h.val _ _ = _ <;>
    rw [longRoot_eq, single_comm, hh]
  · by_cases he : k = j
    · subst he
      obtain rfl := le_antisymm (hj i) hk
      simp
    · simp [he, Matrix.diagonal_apply]
      aesop
  · simp [bottomRight, fun b => ha.1 j b (hj b)]
  · simp

private theorem shortRoot_eq (i j : Fin n) :
    (shortRoot (K := K) i j).val =
      Matrix.single (.inl j) (.inl i) 1 - Matrix.single (.inr i) (.inr j) 1 := by
  ext (a | a) (b | b) <;> simp [shortRoot, Matrix.single]

private theorem short_apply (i j : Fin n) (a : L K n) (s b : Fin n ⊕ Fin n) :
    (⁅a, shortRoot (K := K) i j⁆ : L K n).val s b =
      ((if b = .inl i then a.val s (.inl j) else 0) -
        (if s = .inl j then a.val (.inl i) b else 0)) -
      ((if b = .inr j then a.val s (.inr i) else 0) -
        (if s = .inr i then a.val (.inr j) b else 0)) := by
  change (a.val * (shortRoot (K := K) i j).val - (shortRoot (K := K) i j).val * a.val) s b = _
  rw [shortRoot_eq, Matrix.mul_sub, Matrix.sub_mul, sub_sub_sub_comm, Matrix.sub_apply,
    single_comm, single_comm]

private theorem cartan_short (i j k : Fin n) (h : L K n)
    (hh : h.val = Matrix.diagonal
      (Sum.elim (fun s => if k = s then 1 else 0) (fun s => if k = s then -1 else 0))) :
    ⁅h, shortRoot (K := K) i j⁆ =
      (((if k = j then 1 else 0) - if k = i then 1 else 0 : K)) • shortRoot i j := by
  apply Subtype.ext
  change h.val * (shortRoot (K := K) i j).val - (shortRoot (K := K) i j).val * h.val =
    _ • (shortRoot (K := K) i j).val
  rw [shortRoot_eq, hh, Matrix.mul_sub, Matrix.sub_mul, sub_sub_sub_comm, diagonal_single,
    diagonal_single, smul_sub]
  simp only [Sum.elim_inl, Sum.elim_inr]
  split_ifs <;> norm_num

private theorem short_deviation (i j : Fin n) (hij : i < j)
    (hne₁ : ∀ k : Fin n, k < j → k ≤ i) (hne₂ : ∀ k : Fin n, i < k → j ≤ k)
    (hi hj : L K n)
    (hhi : hi.val = Matrix.diagonal
      (Sum.elim (fun s => if i = s then 1 else 0) (fun s => if i = s then -1 else 0)))
    (hhj : hj.val = Matrix.diagonal
      (Sum.elim (fun s => if j = s then 1 else 0) (fun s => if j = s then -1 else 0)))
    (a : L K n) (ha : positive a) :
    good (.inl i) (.inl j) (⁅a, shortRoot i j⁆ - a.val (.inl i) (.inl j) • (hi - hj)) := by
  let c := a.val (.inl i) (.inl j)
  let t := ⁅a, shortRoot i j⁆ - c • (hi - hj)
  have ht (s b : Fin n ⊕ Fin n) :
      t.val s b = (⁅a, shortRoot i j⁆ : L K n).val s b - c * (hi.val s b - hj.val s b) := rfl
  have hfirst (u v : Fin n) (hvu : v ≤ u) :
      (if v = i then a.val (.inl u) (.inl j) else 0) = if u = i ∧ v = i then c else 0 := by
    by_cases hv : v = i
    · subst v
      by_cases hu : u = i
      · simp [hu, c]
      · simp [hu, ha.1 u j (hne₂ u (hvu.lt_of_ne' hu))]
    · simp [hv]
  have hsecond (u v : Fin n) (hvu : v ≤ u) :
      (if u = j then a.val (.inl i) (.inl v) else 0) = if u = j ∧ v = j then c else 0 := by
    by_cases hu : u = j
    · subst u
      by_cases hv : v = j
      · simp [hv, c]
      · simp [hv, ha.1 i v (hne₁ v (hvu.lt_of_ne hv))]
    · simp [hu]
  refine ⟨⟨fun u v hvu => ?_, fun u v => ?_⟩, ?_⟩ <;> rw [ht, short_apply, hhi, hhj]
  · simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte, sub_zero, hfirst _ _ hvu,
      hsecond _ _ hvu, Matrix.diagonal_apply, Sum.elim_inl]
    by_cases huv : u = v
    · subst v
      simp [eq_comm]
      split_ifs <;> ring
    · simp [huv, show ¬(u = i ∧ v = i) by aesop, show ¬(u = j ∧ v = j) by aesop]
  · simp [ha.2]
  · simp [hij.ne, hij.ne.symm]

end LongRoot

section Powers

variable {K R : Type} [Field K] [Ring R] [Algebra K R]

private theorem cartan_power_mem (J : Ideal R) (f h : R) (d a : K)
    (hh : h * f = f * h + d • f) (ha : h - algebraMap K R a ∈ J) (r : ℕ) :
    (h - algebraMap K R (a + (r : K) * d)) * f ^ r ∈ J := by
  induction r with
  | zero => simpa using ha
  | succ r ih =>
    convert J.mul_mem_left f ih using 1
    simp only [Algebra.algebraMap_eq_smul_one, pow_succ', ← mul_assoc, sub_mul, mul_sub, hh,
      add_mul, smul_mul_assoc, mul_smul_comm, one_mul, Nat.cast_succ]
    module

private theorem raising_power_mod (J : Ideal R) (f h a t : R) (c w : K)
    (hh : h * f = f * h + (-2 : K) • f)
    (ha : a * f = f * a + t + c • h)
    (haJ : a ∈ J) (htJ : ∀ k : ℕ, t * f ^ k ∈ J) (hJ : h - algebraMap K R w ∈ J)
    (r : ℕ) :
    a * f ^ (r + 1) - (c * ((r : K) + 1) * (w - (r : K))) • f ^ r ∈ J := by
  induction r with
  | zero =>
    convert J.add_mem (J.add_mem (J.mul_mem_left f haJ) (htJ 0)) (J.smul_of_tower_mem c hJ)
      using 1
    simp only [zero_add, pow_one, ha, pow_zero, mul_one, Nat.cast_zero,
      Algebra.algebraMap_eq_smul_one]
    module
  | succ r ih =>
    convert J.add_mem (J.add_mem (J.mul_mem_left f ih) (htJ (r + 1)))
      (J.smul_of_tower_mem c (cartan_power_mem J f h _ w hh hJ (r + 1))) using 1
    rw [pow_succ' f (r + 1), ← mul_assoc a f _, ha, add_mul, add_mul, mul_assoc,
      smul_mul_assoc]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← pow_succ' f, Nat.cast_add,
      Nat.cast_one, Algebra.algebraMap_eq_smul_one, one_mul]
    module

end Powers


section Singular

variable {K : Type} [Field K] {n : ℕ}

private theorem env_bracket (a b : L K n) :
    ι ⁅a, b⁆ = ι a * ι b - ι b * ι a := by
  let : LieRing (U K n) := LieRing.ofAssociativeRing
  exact (UniversalEnvelopingAlgebra.ι K).map_lie a b

private theorem env_smul (c : K) (a : L K n) : ι (c • a) = c • ι a :=
  (UniversalEnvelopingAlgebra.ι K).map_smul c a

private theorem env_sub (a b : L K n) : ι (a - b) = ι a - ι b :=
  (UniversalEnvelopingAlgebra.ι K).map_sub a b

private theorem cartan_in_verma (e : P K n →ₐ[K] U K n) (x : Fin n → K)
    (h : Fin n → L K n)
    (he : ∀ i, e (X i) = ι (h i) + algebraMap K (U K n) ((n : K) - i.val)) (i : Fin n) :
    ι (h i) - algebraMap K (U K n) (x i - ((n : K) - i.val)) ∈ verma e x := by
  have ht : e (X i) - algebraMap K (U K n) (x i) ∈ verma e x :=
    Ideal.subset_span (Or.inr ⟨i, rfl⟩)
  rw [map_sub]
  convert ht using 1
  rw [he]
  abel

private theorem positive_in_verma (e : P K n →ₐ[K] U K n) (x : Fin n → K) (a : L K n)
    (ha : positive a) : ι a ∈ verma e x :=
  Ideal.subset_span (Or.inl ⟨a, ha, rfl⟩)

private theorem root_singular (e : P K n →ₐ[K] U K n) (x y : Fin n → K)
    (m : ℕ) (F H : L K n) (h : Fin n → L K n) (d : Fin n → K) (p q : Fin n ⊕ Fin n)
    (he : ∀ i, e (X i) = ι (h i) + algebraMap K (U K n) ((n : K) - i.val))
    (hy : ∀ i, y i = x i + ((m + 1 : ℕ) : K) * d i)
    (hCartan : ∀ i, ⁅h i, F⁆ = d i • F) (hH : ⁅H, F⁆ = (-2 : K) • F)
    (hHm : ι H - algebraMap K (U K n) (m : K) ∈ verma e x)
    (hdev : ∀ a : L K n, positive a → good p q (⁅a, F⁆ - a.val p q • H)) :
    ∀ b ∈ verma e y, b * ι F ^ (m + 1) ∈ verma e x := by
  let J := verma e x
  have order (a : L K n) : ι a * ι F = ι F * ι a + ι ⁅a, F⁆ := by
    rw [env_bracket]
    abel
  have hzero (r : ℕ) : ∀ t, good p q t → ι t * ι F ^ r ∈ J := by
    induction r with
    | zero => exact fun t ht => by simpa using positive_in_verma e x t ht.1
    | succ r ih =>
      intro t ht
      rw [pow_succ', ← mul_assoc, order, add_mul, mul_assoc]
      exact J.add_mem (J.mul_mem_left _ (ih t ht)) (ih _ (by simpa [ht.2] using hdev t ht.1))
  suffices hle : verma e y ≤ Submodule.comap (LinearMap.mulRight (U K n) (ι F ^ (m + 1))) J from
    fun b hb => hle hb
  apply Ideal.span_le.mpr
  rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
  · simpa using raising_power_mod J _ (ι H) (ι a) _ (a.val p q) m (by rw [order, hH, env_smul])
      (by rw [order, env_sub, env_smul, add_assoc, sub_add_cancel]) (positive_in_verma e x a ha)
      (fun r => hzero r _ (hdev a ha)) hHm m
  · change (e (X i) - _) * ι F ^ (m + 1) ∈ J
    rw [hy]
    refine cartan_power_mem J _ (e (X i)) (d i) (x i) ?_ (Ideal.subset_span (Or.inr ⟨i, rfl⟩)) _
    rw [he, add_mul, mul_add, order, hCartan, env_smul, Algebra.commutes, add_right_comm]

end Singular

section Walls

variable {K : Type} [Field K] {n : ℕ}

private theorem long_singular (e : P K (n + 1) →ₐ[K] U K (n + 1))
    (he : shifted e) (x : Fin (n + 1) → K) (m : ℕ)
    (hx : x (Fin.last n) = ((m + 1 : ℕ) : K)) :
    ∀ b ∈ verma e (fun j => if Fin.last n = j then -x j else x j),
      b * ι (longRoot (Fin.last n)) ^ (m + 1) ∈ verma e x := by
  choose h hh heq using he
  refine root_singular e x _ m _ _ h _ _ _ heq (fun k => ?_) (fun k => cartan_long k _ _ (hh k))
    (by rw [cartan_long _ _ _ (hh _), if_pos rfl]) ?_ (long_deviation _ Fin.le_last _ (hh _))
  · rcases eq_or_ne k (Fin.last n) with rfl | hk
    · rw [if_pos rfl, if_pos rfl, hx]
      ring
    · simp [hk, hk.symm]
  · convert cartan_in_verma e x h heq (Fin.last n) using 3
    simp [hx]

private theorem short_singular (e : P K (n + 1) →ₐ[K] U K (n + 1))
    (he : shifted e) (s : Fin n) (x : Fin (n + 1) → K) (m : ℕ)
    (hx : x s.castSucc = x s.succ + ((m + 1 : ℕ) : K)) :
    ∀ b ∈ verma e (x ∘ Equiv.swap s.castSucc s.succ),
      b * ι (shortRoot s.castSucc s.succ) ^ (m + 1) ∈ verma e x := by
  choose h hh heq using he
  have hij := s.castSucc_lt_succ
  refine root_singular e x _ m _ _ h _ _ _ heq (fun k => ?_)
    (fun k => cartan_short _ _ k _ (hh k)) ?_ ?_ (short_deviation _ _ hij
      (fun _ => Fin.le_castSucc_iff.2) (fun _ => Fin.castSucc_lt_iff_succ_le.1) _ _ (hh _) (hh _))
  · rcases eq_or_ne k s.castSucc with rfl | h1
    · simp [hij.ne, hx]
      ring
    rcases eq_or_ne k s.succ with rfl | h2
    · simp [hij.ne', hx]
    simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [sub_lie, cartan_short _ _ _ _ (hh _), cartan_short _ _ _ _ (hh _), ← sub_smul]
    norm_num [hij.ne, hij.ne']
  · have := (verma e x).sub_mem (cartan_in_verma e x h heq s.castSucc)
      (cartan_in_verma e x h heq s.succ)
    rw [sub_sub_sub_comm, ← env_sub, ← map_sub] at this
    convert this using 3
    simp [hx]
    ring

end Walls

end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H4

theorem result : OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H4 := by
  exact fun K _ _ _ n _ e he x m =>
    ⟨fun i => OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H4.short_singular e he i x m,
      OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H4.long_singular e he x m⟩

end Child3

theorem OMA.solution : OMA.R_mo_365710_R1_H4_R1_H1_R1.H2 :=
  OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.main Child0.result Child1.result Child2.result Child3.result
