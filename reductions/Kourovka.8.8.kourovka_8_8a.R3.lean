import FormalConjectures.Kourovka.«8_8»
import Mathlib

/-
Adapted from Nilradical v2.0.0, Kourovka 21.80 (including 21.79),
https://github.com/alunik/kourovka-lean/tree/164b795ca63cd80551f366f3241d5007f036fe4d/Kourovka/Problem2180
Based on the labelled line of Hyde, Lodha, Navas and Rivas and the
encoding methods of Le Roux and Mann, and Belk, Hyde and Matucci.
Ported to the OMA Mathlib revision and reorganized for Kourovka 8.8a.
-/

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R3
open Set Filter Topology

/-- The space of oriented local actions on a labelled line. The second
coordinate singles out a nontrivial member of the finite family. -/
theorem localTables (ρ : ℤ → Bool) (m : ℕ) :
    ∃ S : Set ((Fin m → ℝ ≃o ℝ) × Fin m), ∀ (B : Fin m → ℝ ≃o ℝ) j, (B,j) ∈ S ↔
      B j ≠ 1 ∧ ∀ i, (∃ D : ℝ, 0 ≤ D ∧ ∀ x, |B i x - x| ≤ D) ∧
      ∀ M : ℝ, ∃ r : ℕ, ∀ (a b : ℤ) (x : ℝ), |x - (a : ℝ)/2| ≤ M →
      ((a%2 = b%2 ∧ ∀ i : ℤ, i.natAbs ≤ r → ρ (a+i) = ρ (b+i)) →
        B i (x + ((b : ℝ)-a)/2) = B i x + ((b : ℝ)-a)/2) ∧
      ((a%2 = b%2 ∧ ∀ i : ℤ, i.natAbs ≤ r → ρ (a+i) = !ρ (b-i)) →
        B i (((b : ℝ)+a)/2-x) = ((b : ℝ)+a)/2-B i x) := by
  exact ⟨{⟨B,j⟩ | B j ≠ 1 ∧ ∀ i, (∃ D : ℝ, 0 ≤ D ∧ ∀ x, |B i x - x| ≤ D) ∧
      ∀ M : ℝ, ∃ r : ℕ, ∀ (a b : ℤ) (x : ℝ), |x - (a : ℝ)/2| ≤ M →
      ((a%2 = b%2 ∧ ∀ i : ℤ, i.natAbs ≤ r → ρ (a+i) = ρ (b+i)) →
        B i (x + ((b : ℝ)-a)/2) = B i x + ((b : ℝ)-a)/2) ∧
      ((a%2 = b%2 ∧ ∀ i : ℤ, i.natAbs ≤ r → ρ (a+i) = !ρ (b-i)) →
        B i (((b : ℝ)+a)/2-x) = ((b : ℝ)+a)/2-B i x)},fun B j => Iff.rfl⟩

/-- Dyadic interval transfers supported at a prescribed set of oriented sites.
The test is on the actual group element so it records the action off the sites too. -/
theorem transfers (ρ : ℤ → Bool) :
    ∃ S : Set (Subgroup (ℝ ≃o ℝ)), ∀ G, G ∈ S ↔
      let D := Subring.closure (Set.range fun n : ℤ => (2 : ℝ) ^ n)
      let c := fun (p : ℤ × Bool) (t : ℝ) => (p.1 : ℝ) + if p.2 then t else -t
      let w := fun (p : ℤ × Bool) (i : ℤ) =>
        if p.2 then ρ (2*p.1+i) else !ρ (2*p.1-i)
      ∀ (T : Set (ℤ × Bool)) (n : ℕ),
        (∀ p q, (∀ i : ℤ, i.natAbs ≤ n → w p i = w q i) → (p ∈ T ↔ q ∈ T)) →
        ∀ l r : ℝ, (∀ p ∈ T, ∀ q ∈ T, ∀ t ∈ Ioo l r, ∀ u ∈ Ioo l r,
          c p t = c q u → p = q) →
        ∀ a ∈ D, ∀ b ∈ D, ∀ d ∈ D, ∀ e ∈ D, a < b → d < e →
          l < a → b < r → l < d → e < r →
          ∃ f : ℝ ≃o ℝ, ∃ F ∈ G, f a = d ∧ f b = e ∧ (∀ x ∉ Ioo l r, f x = x) ∧
            (∀ p ∈ T, ∀ t ∈ Ioo l r, F (c p t) = c p (f t)) ∧
            ∀ x ∉ {y | ∃ p ∈ T, ∃ t ∈ Ioo l r, c p t = y}, F x = x := by
  exact ⟨{G | let D := Subring.closure (Set.range fun n : ℤ => (2 : ℝ) ^ n)
      let c := fun (p : ℤ × Bool) (t : ℝ) => (p.1 : ℝ) + if p.2 then t else -t
      let w := fun (p : ℤ × Bool) (i : ℤ) =>
        if p.2 then ρ (2*p.1+i) else !ρ (2*p.1-i)
      ∀ (T : Set (ℤ × Bool)) (n : ℕ),
        (∀ p q, (∀ i : ℤ, i.natAbs ≤ n → w p i = w q i) → (p ∈ T ↔ q ∈ T)) →
        ∀ l r : ℝ, (∀ p ∈ T, ∀ q ∈ T, ∀ t ∈ Ioo l r, ∀ u ∈ Ioo l r,
          c p t = c q u → p = q) →
        ∀ a ∈ D, ∀ b ∈ D, ∀ d ∈ D, ∀ e ∈ D, a < b → d < e →
          l < a → b < r → l < d → e < r →
          ∃ f : ℝ ≃o ℝ, ∃ F ∈ G, f a = d ∧ f b = e ∧ (∀ x ∉ Ioo l r, f x = x) ∧
            (∀ p ∈ T, ∀ t ∈ Ioo l r, F (c p t) = c p (f t)) ∧
            ∀ x ∉ {y | ∃ p ∈ T, ∃ t ∈ Ioo l r, c p t = y}, F x = x},fun G => Iff.rfl⟩

/-- Record the graph of every coherent lift of a countable list of charts.
The graph includes the half-grid symmetries and preserves agreement on open sets. -/
theorem covers (C : Set (ℝ → ℝ)) :
    ∃ S : Set ((ℝ → ℝ) × ((ℝ → ℝ) → (ℝ → ℝ) → Prop)), ∀ (p : ℝ → ℝ) (M : (ℝ → ℝ) → (ℝ → ℝ) → Prop), (p,M) ∈ S ↔
      Monotone p ∧ Function.Surjective p ∧
      (∀ f g, M f g → ∀ x, p (g x) = f (p x)) ∧
      (∀ f f' g g', M f f' → M g g' → M (f ∘ g) (f' ∘ g')) ∧
      (∀ f g g', M f g → M f g' → g = g') ∧ M id id ∧
      (∀ f g f' g', M f f' → M g g' → ∀ U, IsOpen U → EqOn f g U → EqOn f' g' (p ⁻¹' U)) ∧
      (∀ n : ℤ, M (fun x => x + (n:ℝ)/2) (fun x => x + (n:ℝ)/2)) ∧
      (∀ n : ℤ, M (fun x => (n:ℝ)/2-x) (fun x => (n:ℝ)/2-x)) ∧
      (∀ f g : ℝ ≃o ℝ, M f g → M f.symm g.symm) ∧
      ∀ c ∈ C, ∃ d, (StrictMono d ∨ StrictAnti d) ∧ Continuous d ∧ M c d := by
  exact ⟨{⟨p,M⟩ | Monotone p ∧ Function.Surjective p ∧
      (∀ f g, M f g → ∀ x, p (g x) = f (p x)) ∧
      (∀ f f' g g', M f f' → M g g' → M (f ∘ g) (f' ∘ g')) ∧
      (∀ f g g', M f g → M f g' → g = g') ∧ M id id ∧
      (∀ f g f' g', M f f' → M g g' → ∀ U, IsOpen U → EqOn f g U → EqOn f' g' (p ⁻¹' U)) ∧
      (∀ n : ℤ, M (fun x => x + (n:ℝ)/2) (fun x => x + (n:ℝ)/2)) ∧
      (∀ n : ℤ, M (fun x => (n:ℝ)/2-x) (fun x => (n:ℝ)/2-x)) ∧
      (∀ f g : ℝ ≃o ℝ, M f g → M f.symm g.symm) ∧
      ∀ c ∈ C, ∃ d, (StrictMono d ∨ StrictAnti d) ∧ Continuous d ∧ M c d},fun p M => Iff.rfl⟩

/-- Intrinsic cuts have neighborhoods of all three displacement signs
arbitrarily close on each side. -/
theorem cuts (f : ℝ ≃o ℝ) :
    ∃ S : Set ℝ, ∀ x, x ∈ S ↔ f x = x ∧
      (∀ y < x, ∀ c, ∃ t ∈ Ioo y x, ∀ᶠ z in 𝓝 t, cmp (f z) z = c) ∧
       ∀ y > x, ∀ c, ∃ t ∈ Ioo x y, ∀ᶠ z in 𝓝 t, cmp (f z) z = c := by
  exact ⟨{x | f x = x ∧
      (∀ y < x, ∀ c, ∃ t ∈ Ioo y x, ∀ᶠ z in 𝓝 t, cmp (f z) z = c) ∧
       ∀ y > x, ∀ c, ∃ t ∈ Ioo x y, ∀ᶠ z in 𝓝 t, cmp (f z) z = c},fun x => Iff.rfl⟩

/-- Finite simultaneous realization of all local dyadic interval transfers. -/
def H1 : Prop :=
  ∀ ρ : ℤ → Bool,
    (∀ (r : ℕ) (a : ℤ), ∃ L : ℤ, 0 < L ∧ ∀ x : ℤ, ∃ b : ℤ, x ≤ b ∧ b < x+L ∧
      a%2 = b%2 ∧ ∀ i : ℤ, i.natAbs ≤ r → ρ (a+i) = ρ (b+i)) →
    (∀ (r : ℕ) (a : ℤ), ∃ L : ℤ, 0 < L ∧ ∀ x : ℤ, ∃ b : ℤ, x ≤ b ∧ b < x+L ∧
      a%2 = b%2 ∧ ∀ i : ℤ, i.natAbs ≤ r → ρ (a+i) = !ρ (b-i)) →
    ∃ m B j, (B,j) ∈ (localTables ρ m).choose ∧
      Subgroup.closure (range B) ∈ (transfers ρ).choose

/-- Coherent enlargement with conjugate restrictions between intrinsic cuts. -/
def H2 : Prop :=
  ∃ D : Set (ℝ ≃o ℝ),
    (∀ f ∈ D, ∀ g ∈ D, ∀ a ∈ (cuts f).choose, ∀ b ∈ (cuts f).choose,
      ∀ c ∈ (cuts g).choose, ∀ d ∈ (cuts g).choose, a < b → c < d →
      ∃ F : Icc a b ≃o Icc c d, ∀ x : Icc a b,
        ∃ y : Icc a b, f x = (y : ℝ) ∧ g (F x) = (F y : ℝ)) ∧
    ∀ C : Set (ℝ → ℝ), C.Countable → (∀ c ∈ C, (StrictMono c ∨ StrictAnti c) ∧ Continuous c) →
    ∀ T : Set (ℝ ≃o ℝ), T.Countable → ∀ t : ℝ,
    ∃ p M, (p,M) ∈ (covers C).choose ∧
      (∃ c : ℝ → ℝ, StrictMono c ∧ Continuous c ∧ ∀ x, p (c x) = t) ∧
      ∀ f ∈ T, ∃ g ∈ D, M f g ∧
        ∀ a b : ℝ, (∃ y ∈ Ioo a b, f y < y) → (∃ y ∈ Ioo a b, y < f y) →
          ∃ x, p x ∈ Ioo a b ∧ x ∈ (cuts g).choose

/-- Assembly and diagonal limit of the marked actions. -/
def H3 : Prop :=
  (∀ ρ : ℤ → Bool,
    (∀ (r : ℕ) (a : ℤ), ∃ L : ℤ, 0 < L ∧ ∀ x : ℤ, ∃ b : ℤ, x ≤ b ∧ b < x+L ∧
      a%2 = b%2 ∧ ∀ i : ℤ, i.natAbs ≤ r → ρ (a+i) = ρ (b+i)) →
    (∀ (r : ℕ) (a : ℤ), ∃ L : ℤ, 0 < L ∧ ∀ x : ℤ, ∃ b : ℤ, x ≤ b ∧ b < x+L ∧
      a%2 = b%2 ∧ ∀ i : ℤ, i.natAbs ≤ r → ρ (a+i) = !ρ (b-i)) →
    ∃ m B j, (B,j) ∈ (localTables ρ m).choose ∧
      Subgroup.closure (range B) ∈ (transfers ρ).choose) →
  (∃ D : Set (ℝ ≃o ℝ),
    (∀ f ∈ D, ∀ g ∈ D, ∀ a ∈ (cuts f).choose, ∀ b ∈ (cuts f).choose,
      ∀ c ∈ (cuts g).choose, ∀ d ∈ (cuts g).choose, a < b → c < d →
      ∃ F : Icc a b ≃o Icc c d, ∀ x : Icc a b,
        ∃ y : Icc a b, f x = (y : ℝ) ∧ g (F x) = (F y : ℝ)) ∧
    ∀ C : Set (ℝ → ℝ), C.Countable → (∀ c ∈ C, (StrictMono c ∨ StrictAnti c) ∧ Continuous c) →
    ∀ T : Set (ℝ ≃o ℝ), T.Countable → ∀ t : ℝ,
    ∃ p M, (p,M) ∈ (covers C).choose ∧
      (∃ c : ℝ → ℝ, StrictMono c ∧ Continuous c ∧ ∀ x, p (c x) = t) ∧
      ∀ f ∈ T, ∃ g ∈ D, M f g ∧
        ∀ a b : ℝ, (∃ y ∈ Ioo a b, f y < y) → (∃ y ∈ Ioo a b, y < f y) →
          ∃ x, p x ∈ Ioo a b ∧ x ∈ (cuts g).choose) →
  ∃ (G : Type) (_ : Group G) (_ : LinearOrder G),
    Nontrivial G ∧ Group.FG G ∧ (∀ a b c : G, b ≤ c → a * b ≤ a * c) ∧
    ∀ x y : G, x ≠ 1 → y ≠ 1 → ∃ t : G, t * x * t⁻¹ = y


theorem main : H1 → H2 → H3 → type_of% @Kourovka.«8.8».kourovka_8_8a := by
  intro windows lift assemble
  obtain ⟨G,hG,o,nt,fg,left,conj⟩ := assemble windows lift
  obtain ⟨a,ha⟩ := exists_ne (1 : G)
  refine ⟨G,hG,?_,fg,a,?_⟩
  · intro cyc
    letI : CommGroup G := IsCyclic.commGroup
    obtain ⟨u,h⟩ := conj a a⁻¹ ha (inv_ne_one.mpr ha)
    have e : a = a⁻¹ := by rwa [mul_comm u a,mul_assoc,mul_inv_cancel,mul_one] at h
    rcases lt_or_gt_of_ne ha with l|l
    · have k := left a⁻¹ a 1 l.le
      rw [inv_mul_cancel,mul_one,← e] at k
      exact l.not_ge k
    · have k := left a⁻¹ 1 a l.le
      rw [mul_one,inv_mul_cancel,← e] at k
      exact l.not_ge k
  intro g
  by_cases hg : g = 1
  · exact ⟨0,by rw [hg,zpow_zero]⟩
  refine ⟨1,?_⟩
  rw [zpow_one]
  exact isConj_iff.mpr (conj g a hg ha)

end OMA.R_Kourovka_8_8_kourovka_8_8a_R3
