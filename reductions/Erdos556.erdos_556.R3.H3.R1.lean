import OMAReductions.R_Erdos556_erdos_556_R3

/- 九边形的弦上的双色圈，缺一种颜色的顶点集上界，以及稠密图的二部核。 -/
namespace OMA.R_Erdos556_erdos_556_R3_H3_R1

def H1 : Prop :=
  ∀ e : Fin 9 → Fin 9 → Bool, (∀ i j, e i j = e j i) →
    ∃ a b c d f : Fin 9,
      let ok := fun x y : Fin 9 => (x.val+1)%9 ≠ y.val ∧ (y.val+1)%9 ≠ x.val
      ([a,b,c,d,f].Nodup ∧ ok a b ∧ ok b c ∧ ok c d ∧ ok d f ∧ ok f a) ∧
      e a b = e b c ∧ e a b = e c d ∧ e a b = e d f ∧ e a b = e f a

def H2 : Prop :=
  (∀ e : Fin 9 → Fin 9 → Bool, (∀ i j, e i j = e j i) →
    ∃ a b c d f : Fin 9,
      let ok := fun x y : Fin 9 => (x.val+1)%9 ≠ y.val ∧ (y.val+1)%9 ≠ x.val
      ([a,b,c,d,f].Nodup ∧ ok a b ∧ ok b c ∧ ok c d ∧ ok d f ∧ ok f a) ∧
      e a b = e b c ∧ e a b = e c d ∧ e a b = e d f ∧ e a b = e f a) →
  ∀ c : Fin 25 → Fin 25 → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin 7 → Fin 25) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) = k) →
    ∀ (r : Fin 3) (A : Finset (Fin 25)),
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → c a b ≠ r) → A.card ≤ 10

def H3 : Prop :=
  (∀ c : Fin 25 → Fin 25 → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin 7 → Fin 25) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) = k) →
    ∀ (r : Fin 3) (A : Finset (Fin 25)),
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → c a b ≠ r) → A.card ≤ 10) →
  ∀ c : Fin 25 → Fin 25 → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin 7 → Fin 25) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % 7, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k

theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R3.H3 := by
  intro h hs finish
  exact ⟨h,finish (hs h)⟩

end OMA.R_Erdos556_erdos_556_R3_H3_R1
