import OMAStatements.S_mo_441077
import Mathlib
-- Credit: @pankajarm

namespace OMA.X441077
open OMA.S_mo_441077 MonoidAlgebra

universe u

noncomputable section
variable {R : Type u} [NonUnitalRing R] {I : Type u} {E : EnoughIdempotents R I} {ι : Type u}
  (s : ι → FGProjMorphism E)

abbrev F := MonoidAlgebra ℤ (FreeSemigroup (R ⊕ (Σ α, Fin (s α).m × Fin (s α).n)))

def g x := (single (.of x) 1 : F s)

def f {T : Type u} [NonUnitalRing T] (φ : R →ₙ+* T) (h : ∀ α, IsInvertedBy φ (s α)) :
    F s →ₙₐ[ℤ] T :=
  liftMagma ℤ (FreeSemigroup.lift (Sum.elim φ fun p => (h p.1).choose p.2.1 p.2.2))

def c : RingCon (F s) where
  r x y := ∀ (T : Type u) [NonUnitalRing T] (φ : R →ₙ+* T) h, f s φ h x = f s φ h y
  iseqv := ⟨fun _ _ _ _ _ => rfl, fun a T _ φ h => (a T φ h).symm,
    fun a b T _ φ h => (a T φ h).trans (b T φ h)⟩
  add' a b T _ φ h := by simp only [map_add, a T φ h, b T φ h]
  mul' a b T _ φ h := by simp only [map_mul, a T φ h, b T φ h]

def bar {T : Type u} [NonUnitalRing T] (φ : R →ₙ+* T) (h : ∀ α, IsInvertedBy φ (s α)) :
    (c s).Quotient →ₙ+* T where
  toFun := Quotient.lift (f s φ h) fun _ _ k => k T φ h
  map_mul' x y := Quotient.inductionOn₂ x y (map_mul (f s φ h))
  map_zero' := map_zero (f s φ h)
  map_add' x y := Quotient.inductionOn₂ x y (map_add (f s φ h))

theorem ext' {x y : (c s).Quotient}
    (H : ∀ (T : Type u) [NonUnitalRing T] (φ : R →ₙ+* T) h, bar s φ h x = bar s φ h y) : x = y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound H

theorem bar_g {T : Type u} [NonUnitalRing T] (φ : R →ₙ+* T) (h : ∀ α, IsInvertedBy φ (s α)) x :
    bar s φ h (g s x) = Sum.elim φ (fun p => (h p.1).choose p.2.1 p.2.2) x := by
  change f s φ h (g s x) = _
  simp [f, g]

def lam : R →ₙ+* (c s).Quotient where
  toFun r := g s (.inl r)
  map_mul' a b := ext' s fun T _ φ h => by simp [bar_g]
  map_zero' := ext' s fun T _ φ h => by simp [bar_g]
  map_add' a b := ext' s fun T _ φ h => by simp [bar_g]

theorem bar_lam {T : Type u} [NonUnitalRing T] (φ : R →ₙ+* T) (h : ∀ α, IsInvertedBy φ (s α)) r :
    bar s φ h (lam s r) = φ r := bar_g s φ h _

def N α a b := (g s (.inr ⟨α, a, b⟩) : (c s).Quotient)

theorem N_spec α : (∀ a b, ∑ a', lam s ((s α).srcIdem a a') * N s α a' b = N s α a b) ∧
    (∀ a b, ∑ b', N s α a b' * lam s ((s α).tgtIdem b' b) = N s α a b) ∧
    (∀ b b', ∑ a, lam s ((s α).mat b a) * N s α a b' = lam s ((s α).tgtIdem b b')) ∧
    ∀ a a', ∑ b, N s α a b * lam s ((s α).mat b a') = lam s ((s α).srcIdem a a') := by
  have k : ∀ (T : Type u) [NonUnitalRing T] (φ : R →ₙ+* T) h a b,
    bar s φ h (N s α a b) = (h α).choose a b := fun T _ φ h a b => bar_g s φ h _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> refine ext' s fun T _ φ h => ?_ <;>
    simp [bar_lam, k, (h α).choose_spec]

theorem uniq {T : Type u} [NonUnitalRing T] (ψ χ : (c s).Quotient →ₙ+* T)
    (H : ∀ r, ψ (lam s r) = χ (lam s r)) α a b : ψ (N s α a b) = χ (N s α a b) := by
  obtain ⟨h1, h2, h3, h4⟩ := N_spec s α
  refine (congrArg ψ (h2 a b)).symm.trans (Eq.trans ?_ (congrArg χ (h1 a b)))
  simp only [map_sum, map_mul, H]
  simp only [← h3, map_sum, map_mul]
  simp only [← H]
  simp only [← h4, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem gen (G : NonUnitalSubring (c s).Quotient) (H : ∀ x, ↑(g s x) ∈ G) y : y ∈ G := by
  induction y using Quotient.inductionOn with | h y =>
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact zero_mem G
  | add a b ha hb => exact add_mem ha hb
  | single m n =>
    have k : ∀ m, ((single m 1 : F s) : (c s).Quotient) ∈ G := fun m => by
      induction m with
      | ih1 x => exact H x
      | ih2 x y hx hy =>
        rw [show single (.of x * y) (1 : ℤ) = single (.of x) 1 * single y 1 by simp]
        exact mul_mem hx hy
    rw [show single m n = n • single m 1 by simp]
    exact zsmul_mem (k m) n

theorem ee {K : Finset I} {i} (hi : i ∈ K) :
    (∑ j ∈ K, E.e j) * E.e i = E.e i ∧ E.e i * (∑ j ∈ K, E.e j) = E.e i :=
  ⟨by rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ h => E.orth j i h) (absurd hi), E.idem],
    by rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ h => E.orth i j h.symm) (absurd hi), E.idem]⟩

theorem ab {u v r : R} (h : u * r = r) (k : v * u = u) : v * r = r := by rw [← h, ← mul_assoc, k]

theorem ab' {u v r : R} (h : r * u = r) (k : u * v = u) : r * v = r := by rw [← h, mul_assoc, k]

theorem good y : ∀ᶠ K in Filter.atTop,
    lam s (∑ i ∈ K, E.e i) * y = y ∧ y * lam s (∑ i ∈ K, E.e i) = y := by
  refine gen s
    { carrier := {y | ∀ᶠ K in Filter.atTop,
        lam s (∑ i ∈ K, E.e i) * y = y ∧ y * lam s (∑ i ∈ K, E.e i) = y}
      zero_mem' := by simp
      add_mem' := fun h k => (Filter.Eventually.and h k).mono fun K ⟨h, k⟩ =>
        ⟨by rw [mul_add, h.1, k.1], by rw [add_mul, h.2, k.2]⟩
      mul_mem' := fun h k => (Filter.Eventually.and h k).mono fun K ⟨h, k⟩ =>
        ⟨by rw [← mul_assoc, h.1], by rw [mul_assoc, k.2]⟩
      neg_mem' := fun h => Filter.Eventually.mono h fun K h =>
        ⟨(mul_neg _ _).trans (congrArg _ h.1), (neg_mul _ _).trans (congrArg _ h.2)⟩ } (fun x => ?_) y
  rcases x with r | ⟨α, a, b⟩
  · obtain ⟨F0, h1, h2⟩ := E.enough r
    filter_upwards [Filter.eventually_ge_atTop F0] with K hK
    change lam s _ * lam s r = lam s r ∧ lam s r * lam s _ = lam s r
    simp only [← map_mul]
    rw [ab h1, ab' h2]
    · exact ⟨rfl, rfl⟩
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj => (ee (hK hj)).2
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj => (ee (hK hj)).1
  · filter_upwards [Filter.eventually_ge_atTop {(s α).srcIdx a},
      Filter.eventually_ge_atTop {(s α).tgtIdx b}] with K hs ht
    change _ * N s α a b = N s α a b ∧ N s α a b * _ = N s α a b
    obtain ⟨h1, h2, -⟩ := N_spec s α
    constructor
    · rw [← h1 a b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [← mul_assoc, ← map_mul, ab ((s α).srcIdem_corner a a').1 (ee (hs (by simp))).1]
    · rw [← h2 a b, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [mul_assoc, ← map_mul, ab' ((s α).tgtIdem_corner b' b).2 (ee (ht (by simp))).2]

end

end OMA.X441077

open OMA.X441077 in
theorem OMA.solution : type_of% @OMA.S_mo_441077.main := by
  intro R _ I E ι s
  refine ⟨(c s).Quotient, inferInstance,
    ⟨fun i => lam s (E.e i), fun i => ?_, fun i j h => ?_, fun y => ?_⟩, lam s, fun _ => rfl,
    fun α => ⟨_, N_spec s α⟩,
    fun T _ _ φ _ h => ⟨bar s φ h, bar_lam s φ h, fun ψ hψ => ?_⟩⟩
  · rw [← map_mul, E.idem]
  · rw [← map_mul, E.orth i j h, map_zero]
  · obtain ⟨F0, H⟩ := Filter.eventually_atTop.1 (good s y)
    exact ⟨F0, by simpa only [map_sum] using H F0 le_rfl⟩
  · have H r : ψ (lam s r) = bar s φ h (lam s r) := (hψ r).trans (bar_lam s φ h r).symm
    refine NonUnitalRingHom.ext fun y => gen s (NonUnitalRingHom.eqLocus ψ (bar s φ h)) (fun x => ?_) y
    rcases x with r | ⟨α, a, b⟩
    · exact H r
    · exact uniq s _ _ H α a b
