import OMAReductions.R_Erdos556_erdos_556_R3_H4_R1

namespace OMA.R_Erdos556_erdos_556_R3_H4_R1_H4_R1

def H1 : Prop :=
  ∀ k m : ℕ, 10 ≤ k → k ≤ 15 →
    ∀ G : SimpleGraph (Fin m), ∀ [DecidableRel G.Adj], ∀ H : Finset (Fin m),
    let e := fun S : Finset (Fin m) => (∑ i ∈ S, (S.filter (G.Adj i)).card) / 2
    let cyc := fun (S : Finset (Fin m)) (n : ℕ) => ∃ f : Fin n → Fin m, Function.Injective f ∧
      (∀ i, f i ∈ S) ∧ ∀ i, G.Adj (f i) (f ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    H.card ≤ 8*k+1 → ¬cyc H (2*k+1) →
    (H.card ≤ 4*k → e H ≤ k*H.card) ∧
    ((12 ≤ k → ∀ R ⊂ H, e R + k * H.card < e H + k * R.card) →
      (∀ T ⊆ H, (¬∃ n, 3 ≤ n ∧ n%2=1 ∧ cyc T n) → e T ≤ k*T.card) →
      e H ≤ k*H.card + (if k=10 then 248 else if k=11 then 301 else 240+20*(k-12)))

def H2 : Prop :=
  (∀ m k : ℕ, 4 ≤ k → ∀ c : Fin m → Fin m → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin (2*k+1) → Fin m) (r : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val+1)%(2*k+1), Nat.mod_lt _ (by omega)⟩) = r) →
    ∀ g : Fin 3, ∀ S : List (Fin m), S.Nodup → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ≠ g) →
    3*k+2 ≤ S.length → S.length ≤ 4*k+1 →
    ∃ (r b : Fin 3) (u : Fin m) (A B : List (Fin m)),
      r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ S.Perm (u :: (A ++ B)) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → c i j = r) ∧ (∀ i ∈ B, ∀ j ∈ B, i ≠ j → c i j = r) ∧
      ∀ i ∈ A, ∀ j ∈ B, c i j = b) →
  (∀ k m : ℕ, 10 ≤ k → k ≤ 15 →
    ∀ G : SimpleGraph (Fin m), ∀ [DecidableRel G.Adj], ∀ H : Finset (Fin m),
    let e := fun S : Finset (Fin m) => (∑ i ∈ S, (S.filter (G.Adj i)).card) / 2
    let cyc := fun (S : Finset (Fin m)) (n : ℕ) => ∃ f : Fin n → Fin m, Function.Injective f ∧
      (∀ i, f i ∈ S) ∧ ∀ i, G.Adj (f i) (f ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    H.card ≤ 8*k+1 → ¬cyc H (2*k+1) →
    (H.card ≤ 4*k → e H ≤ k*H.card) ∧
    ((12 ≤ k → ∀ R ⊂ H, e R + k * H.card < e H + k * R.card) →
      (∀ T ⊆ H, (¬∃ n, 3 ≤ n ∧ n%2=1 ∧ cyc T n) → e T ≤ k*T.card) →
      e H ≤ k*H.card + (if k=10 then 248 else if k=11 then 301 else 240+20*(k-12)))) →
  ∀ n : ℕ, 21 ≤ n → n ≤ 31 → n%2 = 1 →
  ∀ c : Fin (4 * n - 3) → Fin (4 * n - 3) → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin n → Fin (4 * n - 3)) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k

def H3 : Prop :=
  (∀ m k : ℕ, 4 ≤ k → ∀ c : Fin m → Fin m → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin (2*k+1) → Fin m) (r : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val+1)%(2*k+1), Nat.mod_lt _ (by omega)⟩) = r) →
    ∀ g : Fin 3, ∀ S : List (Fin m), S.Nodup → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ≠ g) →
    3*k+2 ≤ S.length → S.length ≤ 4*k+1 →
    ∃ (r b : Fin 3) (u : Fin m) (A B : List (Fin m)),
      r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ S.Perm (u :: (A ++ B)) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → c i j = r) ∧ (∀ i ∈ B, ∀ j ∈ B, i ≠ j → c i j = r) ∧
      ∀ i ∈ A, ∀ j ∈ B, c i j = b) →
  ∀ n : ℕ, 33 ≤ n → n%2 = 1 →
  ∀ c : Fin (4 * n - 3) → Fin (4 * n - 3) → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin n → Fin (4 * n - 3)) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k

theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R3_H4_R1.H4 := by
  intro bound small large side n low odd
  by_cases hi : n ≤ 31
  · exact small side bound n low hi odd
  exact large side n (by omega) odd

end OMA.R_Erdos556_erdos_556_R3_H4_R1_H4_R1
