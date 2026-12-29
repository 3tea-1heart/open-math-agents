import OMAStatements.S_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2

namespace OMA.R_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2_R2
open Cardinal OMA.S_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2
open scoped symmDiff

-- 非退化完备布尔代数，带大族互异实数、两个基数保持条件和三元序列图二分。
def H1 : Prop :=
  let I : Type := (aleph 1).ord.ToType
  let m := #(Set ℕ)
  ∃ (δ : Cardinal.{0}) (B : Type) (_ : CompleteBooleanAlgebra B),
    Order.succ m < δ ∧ (⊤ : B) ≠ ⊥ ∧
    (∃ z : δ.ord.ToType → ℕ → B, ∀ i j, i ≠ j → ⨅ n, (z i n ⇔ z j n) = ⊥) ∧
    (∀ (K L : Type) (v : K → L → B) (b : B), b ≠ ⊥ → (∀ k, b ≤ ⨆ l, v k l) →
      (∀ l k j, k ≠ j → v k l ⊓ v j l ⊓ b = ⊥) → #K ≤ #L * m) ∧
    (∀ (Q : I → B) (v : I → ℕ → B) (b : B), b ≠ ⊥ →
      b ≤ ⨅ i, ⨆ j > i, Q j → (∀ i, b ⊓ Q i ≤ ⨆ n, v i n) →
      (∀ n i j, i ≠ j → v i n ⊓ v j n ⊓ b = ⊥) → False) ∧
    ∀ (D : Type 1) (T : D → D → B) (w : D → B) (v : D → ℕ → Bool → B),
      (∀ x y, T x y = T y x) → (∀ x y, T x y ⊓ w x ≤ w y) →
      (∀ x y n i, T x y ⊓ v x n i ≤ v y n i) →
      (∀ f : D → B, (∀ x y, T x y ⊓ f x ≤ f y) → ∃ y, ∀ x, f x ≤ f y) →
      let r x n := (v x n false)ᶜ ⊓ v x n true
      let A x y := ⨆ n, (v x n false ⊓ r y n) ⊔ (r x n ⊓ v y n false)
      ∀ b : B, b ≠ ⊥ → ∃ d : B, d ≠ ⊥ ∧ d ≤ b ∧
        ((∃ F : ℕ → D → B, (∀ x, d ⊓ w x ≤ ⨆ k, F k x) ∧
          (∀ k x y, T x y ⊓ F k x ≤ F k y) ∧ (∀ k x y, F k x ⊓ F k y ⊓ A x y = ⊥)) ∨
        ∃ (Q : I → B) (x : I → D), d ≤ ⨅ i, ⨆ j > i, Q j ∧
          (∀ i, Q i ≤ w (x i)) ∧ ∀ i j, i ≠ j → Q i ⊓ Q j ≤ A (x i) (x j))

-- 将布尔值二分转成可数模型中的开图二分。
def H2 : Prop :=
  (let I : Type := (aleph 1).ord.ToType
  let m := #(Set ℕ)
  ∃ (δ : Cardinal.{0}) (B : Type) (_ : CompleteBooleanAlgebra B),
    Order.succ m < δ ∧ (⊤ : B) ≠ ⊥ ∧
    (∃ z : δ.ord.ToType → ℕ → B, ∀ i j, i ≠ j → ⨅ n, (z i n ⇔ z j n) = ⊥) ∧
    (∀ (K L : Type) (v : K → L → B) (b : B), b ≠ ⊥ → (∀ k, b ≤ ⨆ l, v k l) →
      (∀ l k j, k ≠ j → v k l ⊓ v j l ⊓ b = ⊥) → #K ≤ #L * m) ∧
    (∀ (Q : I → B) (v : I → ℕ → B) (b : B), b ≠ ⊥ →
      b ≤ ⨅ i, ⨆ j > i, Q j → (∀ i, b ⊓ Q i ≤ ⨆ n, v i n) →
      (∀ n i j, i ≠ j → v i n ⊓ v j n ⊓ b = ⊥) → False) ∧
    ∀ (D : Type 1) (T : D → D → B) (w : D → B) (v : D → ℕ → Bool → B),
      (∀ x y, T x y = T y x) → (∀ x y, T x y ⊓ w x ≤ w y) →
      (∀ x y n i, T x y ⊓ v x n i ≤ v y n i) →
      (∀ f : D → B, (∀ x y, T x y ⊓ f x ≤ f y) → ∃ y, ∀ x, f x ≤ f y) →
      let r x n := (v x n false)ᶜ ⊓ v x n true
      let A x y := ⨆ n, (v x n false ⊓ r y n) ⊔ (r x n ⊓ v y n false)
      ∀ b : B, b ≠ ⊥ → ∃ d : B, d ≠ ⊥ ∧ d ≤ b ∧
        ((∃ F : ℕ → D → B, (∀ x, d ⊓ w x ≤ ⨆ k, F k x) ∧
          (∀ k x y, T x y ⊓ F k x ≤ F k y) ∧ (∀ k x y, F k x ⊓ F k y ⊓ A x y = ⊥)) ∨
        ∃ (Q : I → B) (x : I → D), d ≤ ⨅ i, ⨆ j > i, Q j ∧
          (∀ i, Q i ≤ w (x i)) ∧ ∀ i j, i ≠ j → Q i ⊓ Q j ≤ A (x i) (x j))) →
    ∃ E : Membership, ModelsZFC E ∧ ModelsLargeContinuumOpenColoring E

theorem main : H1 → H2 → type_of% @OMA.S_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2.main := fun h t => t h

end OMA.R_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2_R2
