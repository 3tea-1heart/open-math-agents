import OMAReductions.R_oeis_a351984_R1
import Mathlib

/-!
# Counting symmetric maximizers in a two-sided permutation orbit

Credit: @Aranduil
Source: https://oeis.org/A351984 (Stefano Spezia), parent reduction by @PaulClark4AWC.
The idea of separating orbit and stabilizer questions was noted by @kkvirani
in step note 3156581. Independent row and column permutations and their
symmetry test were discussed by @perturbedmuffin in the root notes.

Let S be the stabilizer of A under two independent permutations, and let T
consist of permutations p with (p,p⁻¹) in S. Count pairs of permutations
giving symmetric matrices in two ways. Each symmetric matrix in the orbit
accounts for exactly |S| pairs, while for each column permutation the
possible row permutations are in bijection with T.

Thus each two-sided orbit contributes at most n! symmetric maximizers.
It contributes exactly n! if and only if all its stabilizing pairs at A
have inverse components. This allows multiple ordinary conjugacy orbits
inside one two-sided orbit, as happens at sizes 3 and 5.
-/

namespace OMA.R_oeis_a351984_R1_H2_R1

open OMA.S_oeis_a351984

variable {n : ℕ}

/-- All maximizers have the same two-sided permutation orbit. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → ∀ A B : BinaryMatrix n, Maximizer A → Maximizer B →
    ∃ p q : Equiv.Perm (Fin n), ∀ i j, B i j = A (p i) (q j)

/-- The row and column permutations of a stabilizing pair are inverses. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → ∀ A : BinaryMatrix n, Maximizer A →
    ∀ p q : Equiv.Perm (Fin n), (∀ i j, A (p i) (q j) = A i j) → q = p⁻¹


/-- Count a family of presentations by grouping them according to their image.
The fiber over the base point can be transported to every other fiber. -/
theorem count_by_image {G X : Type} [Group G] (f : G → X) (P : X → Prop)
    (fiber : ∀ g h : G, f (g * h⁻¹) = f 1 ↔ f g = f h) :
    Nat.card {B : X // P B ∧ ∃ g, f g = B} * Nat.card {s : G // f s = f 1} =
      Nat.card {g : G // P (f g)} := by
  let O := {B : X // P B ∧ ∃ g, f g = B}
  let S := {s : G // f s = f 1}
  let Y := {g : G // P (f g)}
  let rep (B : O) := Classical.choose B.property.2
  have rep_spec (B : O) : f (rep B) = B.val := Classical.choose_spec B.property.2
  have show_image (B : O) (s : S) : f (s.val * rep B) = B.val := by
    rw [← rep_spec B, ← fiber, mul_inv_cancel_right]
    exact s.property
  let byImage (x : O × S) : Y := ⟨x.2.val * rep x.1, by rw [show_image]; exact x.1.property.1⟩
  rw [← Nat.card_prod]
  apply Nat.card_eq_of_bijective byImage
  constructor
  · rintro ⟨B,s⟩ ⟨C,t⟩ h
    have he : s.val * rep B = t.val * rep C := congrArg Subtype.val h
    have hb : B = C := Subtype.ext (by
      have := congrArg f he
      rwa [show_image, show_image] at this)
    subst C
    have hs : s = t := Subtype.ext (mul_right_cancel he)
    rw [hs]
  · intro y
    let B : O := ⟨f y.val, y.property, y.val, rfl⟩
    have hs : f (y.val * (rep B)⁻¹) = f 1 := (fiber _ _).mpr (rep_spec B).symm
    refine ⟨⟨B, ⟨_, hs⟩⟩, Subtype.ext ?_⟩
    change y.val * (rep B)⁻¹ * rep B = y.val
    simp

/-- Count the same presentations by their second component. -/
theorem count_by_column {G : Type} [Group G] (R : G × G → Prop) (T : G → Prop)
    (test : ∀ p q : G, R (p*q,q) ↔ T p) :
    Nat.card {g // R g} = Nat.card {p // T p} * Nat.card G := by
  let byColumn (x : {p // T p} × G) : {g // R g} :=
    ⟨(x.1.val*x.2, x.2), (test _ _).mpr x.1.property⟩
  rw [← Nat.card_prod]
  symm
  apply Nat.card_eq_of_bijective byColumn
  constructor
  · rintro ⟨p,q⟩ ⟨s,t⟩ h
    have he : (p.val*q, q) = (s.val*t, t) := congrArg Subtype.val h
    have hq : q = t := congrArg Prod.snd he
    subst t
    have hp : p = s := Subtype.ext (mul_right_cancel (congrArg Prod.fst he))
    rw [hp]
  · rintro ⟨⟨p,q⟩, h⟩
    have ht : T (p * q⁻¹) := by
      apply (test _ q).mp
      rwa [inv_mul_cancel_right]
    refine ⟨⟨⟨_, ht⟩, q⟩, Subtype.ext ?_⟩
    change (p * q⁻¹ * q, q) = (p, q)
    rw [inv_mul_cancel_right]

/-- At most one inverse partner for each first component. The inclusion of
the inverse pairs is onto precisely when every member has this form. -/
theorem inverse_pairs {G : Type} [Group G] [Finite G] (S : G × G → Prop) :
    Nat.card {p : G // S (p,p⁻¹)} ≤ Nat.card {g // S g} ∧
    (Nat.card {p : G // S (p,p⁻¹)} = Nat.card {g // S g} ↔
      ∀ p q : G, S (p,q) → q = p⁻¹) := by
  let incl (p : {p : G // S (p,p⁻¹)}) : {g // S g} := ⟨(p.val,p.val⁻¹), p.property⟩
  have hi : Function.Injective incl := by
    intro p q h
    exact Subtype.ext (congrArg (fun s : {g // S g} => s.val.1) h)
  refine ⟨Nat.card_le_card_of_injective incl hi, ?_, ?_⟩
  · intro he p q hf
    have bij := (Nat.bijective_iff_injective_and_card incl).mpr ⟨hi, he⟩
    obtain ⟨m, hm⟩ := bij.2 ⟨(p,q), hf⟩
    have hp : m.val = p := congrArg (fun s : {g // S g} => s.val.1) hm
    have hq : m.val⁻¹ = q := congrArg (fun s : {g // S g} => s.val.2) hm
    exact hq.symm.trans (congrArg Inv.inv hp)
  · intro hyp
    apply Nat.card_eq_of_bijective incl
    refine ⟨hi, ?_⟩
    rintro ⟨⟨p,q⟩, h⟩
    have hq := hyp p q h
    subst q
    exact ⟨⟨p,h⟩, rfl⟩

theorem real_shuffle (A : BinaryMatrix n) (g : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    realMatrix (A.submatrix g.1 g.2) = (realMatrix A).submatrix g.1 g.2 := rfl

theorem shuffle_nonsingular {A : BinaryMatrix n} (hd : (realMatrix A).det ≠ 0)
    (g : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : (realMatrix (A.submatrix g.1 g.2)).det ≠ 0 := by
  rw [real_shuffle, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_submatrix_equiv, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact hd

theorem score_shuffle (A : BinaryMatrix n) (g : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    score (A.submatrix g.1 g.2) = score A := by
  unfold score
  rw [real_shuffle, Matrix.inv_submatrix_equiv]
  simp only [Matrix.submatrix_apply]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ((realMatrix A)⁻¹ (g.2 i) j)^2 :=
      Finset.sum_congr rfl fun i _ =>
        Equiv.sum_comp g.1 fun j => ((realMatrix A)⁻¹ (g.2 i) j)^2
    _ = _ := Equiv.sum_comp g.2 fun i => ∑ j : Fin n, ((realMatrix A)⁻¹ i j)^2

theorem exists_maximizer (m : ℕ) : ∃ A : BinaryMatrix m, Maximizer A := by
  classical
  let I : BinaryMatrix m := fun i j => decide (i = j)
  have he : realMatrix I = 1 := by
    ext i j
    simp [realMatrix, I, Matrix.one_apply]
  have hi : Admissible I := by
    refine ⟨fun i j => ?_, by rw [he, Matrix.det_one]; exact one_ne_zero⟩
    simp [I, eq_comm]
  let : Nonempty {A : BinaryMatrix m // Admissible A} := ⟨⟨I, hi⟩⟩
  obtain ⟨A, hA⟩ := Finite.exists_max fun B : {M : BinaryMatrix m // Admissible M} => score B.val
  exact ⟨A.val, A.property, fun B hb => hA ⟨B, hb⟩⟩

/-- The contribution of one two-sided orbit to the count of maximizers,
with a sharp upper bound and the equality criterion. -/
theorem orbit_count {A : BinaryMatrix n} (ha : Maximizer A) :
    let G := Equiv.Perm (Fin n)
    let f := fun g : G × G => A.submatrix g.1 g.2
    let O := {B : BinaryMatrix n // Maximizer B ∧ ∃ g, f g = B}
    let S := {g : G × G // f g = A}
    let T := {p : G // f (p,p⁻¹) = A}
    Nat.card O * Nat.card S = Nat.card T * n.factorial ∧
    Nat.card O ≤ n.factorial ∧
    (Nat.card O = n.factorial ↔ ∀ p q : G, f (p,q) = A → q = p⁻¹) := by
  intro G f O S T
  have fid : f 1 = A := rfl
  have fiber (g h : G × G) : f (g * h⁻¹) = f 1 ↔ f g = f h := by
    constructor
    · intro he
      have hh := congrArg (fun B : BinaryMatrix n => B.submatrix h.1 h.2) he
      change f (g * h⁻¹ * h) = f (1 * h) at hh
      rwa [inv_mul_cancel_right, one_mul] at hh
    · intro he
      have hh := congrArg (fun B : BinaryMatrix n => B.submatrix h.1.symm h.2.symm) he
      change f (g * h⁻¹) = f (h * h⁻¹) at hh
      rwa [mul_inv_cancel] at hh
  have twist (p q : G) : Maximizer (f (p*q,q)) ↔ f (p,p⁻¹) = A := by
    constructor
    · intro h
      ext i j
      have e := h.1.1 (q.symm i) (q.symm (p.symm j))
      change A (p (q (q.symm i))) (q (q.symm (p.symm j))) =
        A (p (q (q.symm (p.symm j)))) (q (q.symm i)) at e
      rw [q.apply_symm_apply, q.apply_symm_apply, p.apply_symm_apply] at e
      exact e.trans (ha.1.1 j i)
    · intro h
      refine ⟨⟨?_, shuffle_nonsingular ha.1.2 (p*q,q)⟩, ?_⟩
      · intro i j
        have e := congrFun (congrFun h (q i)) (p (q j))
        change A (p (q i)) (p.symm (p (q j))) = A (q i) (p (q j)) at e
        rw [Equiv.symm_apply_apply] at e
        exact e.trans (ha.1.1 _ _)
      · intro B hb
        exact (ha.2 B hb).trans_eq (score_shuffle A (p*q,q)).symm
  have count : Nat.card O * Nat.card S = Nat.card T * n.factorial := by
    have h := (count_by_image f Maximizer fiber).trans
      (count_by_column (fun g => Maximizer (f g)) (fun p => f (p,p⁻¹) = A) twist)
    have hG : Nat.card G = n.factorial := by
      unfold G
      rw [Nat.card_perm]
      simp
    rw [hG, fid] at h
    exact h
  have sub := inverse_pairs (fun g => f g = A)
  have spos : 0 < Nat.card S := by
    let : Nonempty S := ⟨⟨1, fid⟩⟩
    exact Nat.card_pos
  refine ⟨count, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ spos
    rw [count, Nat.mul_comm n.factorial]
    exact Nat.mul_le_mul_right _ sub.1
  · rw [← sub.2]
    constructor
    · intro he
      rw [he, Nat.mul_comm n.factorial] at count
      exact (Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n) count).symm
    · intro he
      change Nat.card T = Nat.card S at he
      rw [he, Nat.mul_comm (Nat.card S)] at count
      exact Nat.eq_of_mul_eq_mul_right spos count

theorem main : H1 → H2 → OMA.R_oeis_a351984_R1.H2 := by
  intro single stabilizer m hm
  obtain ⟨A, ha⟩ := exists_maximizer m
  let G := Equiv.Perm (Fin m)
  let f := fun g : G × G => A.submatrix g.1 g.2
  let O := {B : BinaryMatrix m // Maximizer B ∧ ∃ g, f g = B}
  have all (B : BinaryMatrix m) (hb : Maximizer B) : ∃ g, f g = B := by
    obtain ⟨p,q,h⟩ := single m hm A B ha hb
    exact ⟨(p,q), Matrix.ext fun i j => (h i j).symm⟩
  have eq : Nat.card {B : BinaryMatrix m // Maximizer B} = Nat.card O := by
    apply Nat.card_congr
    exact {
      toFun := fun B => ⟨B.val, B.property, all B.val B.property⟩
      invFun := fun B => ⟨B.val, B.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
  rw [eq]
  apply (orbit_count ha).2.2.mpr
  intro p q h
  exact stabilizer m hm A ha p q (fun i j => congrFun (congrFun h i) j)

end OMA.R_oeis_a351984_R1_H2_R1
