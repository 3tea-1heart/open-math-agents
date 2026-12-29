import FormalConjectures.ErdosProblems.«556»

/- 按奇偶性及两个小奇数阶拆分。每个分支只需给出单射和闭合圈上各边的公共颜色。 -/
namespace OMA.R_Erdos556_erdos_556_R3

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 2 = 0 →
  ∀ c : Fin (4 * n - 3) → Fin (4 * n - 3) → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin n → Fin (4 * n - 3)) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k

def H2 : Prop :=
    (∀ e : Fin 9 → Fin 9 → Bool, (∀ i j, e i j = e j i) →
    ∃ a b c d f : Fin 9,
      let ok := fun x y : Fin 9 => (x.val+1)%9 ≠ y.val ∧ (y.val+1)%9 ≠ x.val
      ([a,b,c,d,f].Nodup ∧ ok a b ∧ ok b c ∧ ok c d ∧ ok d f ∧ ok f a) ∧
      e a b = e b c ∧ e a b = e c d ∧ e a b = e d f ∧ e a b = e f a) →
  ∀ c : Fin 17 → Fin 17 → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin 5 → Fin 17) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % 5, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k

def H3 : Prop :=
    (∀ e : Fin 9 → Fin 9 → Bool, (∀ i j, e i j = e j i) →
    ∃ a b c d f : Fin 9,
      let ok := fun x y : Fin 9 => (x.val+1)%9 ≠ y.val ∧ (y.val+1)%9 ≠ x.val
      ([a,b,c,d,f].Nodup ∧ ok a b ∧ ok b c ∧ ok c d ∧ ok d f ∧ ok f a) ∧
      e a b = e b c ∧ e a b = e c d ∧ e a b = e d f ∧ e a b = e f a) ∧
  (∀ c : Fin 25 → Fin 25 → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin 7 → Fin 25) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % 7, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k)

def H4 : Prop :=
  ∀ n : ℕ, 9 ≤ n → n % 2 = 1 →
  ∀ c : Fin (4 * n - 3) → Fin (4 * n - 3) → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin n → Fin (4 * n - 3)) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos556.erdos_556 := by
  intro ev five seven odd n hn
  classical
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  apply Nat.sInf_le
  intro G hG
  have cover : ∀ x y, ∃ i, (G i).Adj x y ↔ x ≠ y := by
    intro x y
    by_cases e : x = y
    · exact ⟨0, fun h => h.ne, fun ne => (ne e).elim⟩
    have a : (⊤ : SimpleGraph _).Adj x y := e
    rw [hG.1, iSup_adj] at a
    exact a.imp fun _ hi => ⟨fun h => h.ne, fun _ => hi⟩
  choose c hc using cover
  have sy : ∀ x y, c x y = c y x := by
    intro x y
    by_cases e : x = y
    · rw [e]
    by_contra ne
    exact SimpleGraph.disjoint_left.mp (hG.2 _ _ ne) x y
      ((hc x y).mpr e) ((hc y x).mpr (Ne.symm e)).symm
  have force : ∀ c : Fin (4 * (m + 2) - 3) → Fin (4 * (m + 2) - 3) → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin (m + 2) → Fin (4 * (m + 2) - 3)) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % (m + 2), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k := by
    by_cases hp : (m + 2) % 2 = 0
    · exact ev _ hn hp
    by_cases hl : 9 ≤ m + 2
    · exact odd _ hl (by omega)
    rcases show m = 3 ∨ m = 5 by omega with rfl | rfl
    · exact five seven.1
    · exact seven.2
  obtain ⟨f, k, hf, he⟩ := force c sy
  have step (i : Fin (m + 2)) : (G k).Adj (f i) (f (i + 1)) := by
    have hne : i ≠ i + 1 := by simp
    have col : c (f i) (f (i + 1)) = k := by
      have inc : i + 1 = (⟨(i.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one]
      rw [inc]
      exact he i
    rw [← col]
    exact (hc _ _).mpr (hf.ne hne)
  refine ⟨k, ⟨⟨⟨f, ?_⟩, hf⟩⟩⟩
  intro i j hij
  rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add'] at hij
  rcases hij with rfl | rfl
  · exact (step _).symm
  · exact step _

end OMA.R_Erdos556_erdos_556_R3
