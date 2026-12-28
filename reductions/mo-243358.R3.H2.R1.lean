import OMAReductions.R_mo_243358_R3

/-! Sparse corners, independent sets, and auxiliary rows for unused columns. -/

-- Credit: @qixingyiguan

namespace OMA.R_mo_243358_R3_H2_R1

/-- Allow a new host and a linear number of nontrivial three-corner configurations.
No condition is imposed on private columns or the disjointness of the axes. -/
def H1 : Prop :=
  ∃ C K N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
    ∀ (E : Type) [Fintype E] (x y z : E → Fin n),
    (∀ i j k l, z i = z j → x i = x k → y j = y k → x j = x l → y i = y l →
      i = j ∧ i = k ∧ i = l) →
    ∃ (F : Type) (_ : Fintype F) (a b c : F → Fin n),
      Fintype.card E ≤ C * Fintype.card F ∧
      Nat.card {p : F × F × F // c p.1 = c p.2.1 ∧ a p.1 = a p.2.2 ∧
        b p.2.1 = b p.2.2 ∧ ¬ (p.1 = p.2.1 ∧ p.1 = p.2.2)} ≤ K * Fintype.card F

/-- Independent sets for sparse ternary relations, allowing vertices to repeat in a
forbidden triple but excluding the full diagonal. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ L : ℕ, 0 < L ∧ ∀ (F : Type) [Fintype F] (R : F → F → F → Prop),
    (∀ i, ¬ R i i i) →
    Nat.card {p : F × F × F // R p.1 p.2.1 p.2.2} ≤ K * Fintype.card F →
    ∃ (T : Type) (_ : Fintype T) (f : T → F), Function.Injective f ∧
      Fintype.card F ≤ L * Fintype.card T ∧ ∀ i j k, ¬ R (f i) (f j) (f k)

/-- Repacking only for arrays already free of nontrivial corners. Reserve an
auxiliary name for each used column, and allow a baseline array for small inputs. -/
def H3 : Prop :=
  ∃ B N : ℕ, 0 < B ∧ ∀ n : ℕ, N ≤ n →
    ∀ (T : Type) [Fintype T] (a b c : T → Fin n),
    (∀ i j k, c i = c j → a i = a k → b j = b k → i = j ∧ i = k) →
    ∃ (G : Type) (_ : Fintype G) (x y z d : G → Fin n),
      n ≤ Fintype.card G ∧ Fintype.card T ≤ B * Fintype.card G ∧
      (∀ i j k, z i = z j → x i = x k → y j = y k → i = j ∧ i = k) ∧
      (∀ i j, x i ≠ y j) ∧ (∀ i j, d i ≠ y j) ∧ (∀ i j, x i ≠ d j) ∧
      (∀ i j, d i = d j ↔ y i = y j)

theorem main : H1 → H2 → H3 → OMA.R_mo_243358_R3.H2 := by
  classical
  rintro ⟨C, K, N, hC, sparse⟩ thin ⟨B, M, hB, pack⟩
  obtain ⟨L, hL, independent⟩ := thin K
  refine ⟨C * (L * B), max N M, Nat.mul_pos hC (Nat.mul_pos hL hB), ?_⟩
  intro n hn E _ r s t rect
  obtain ⟨F, instF, a, b, c, gain, bound⟩ :=
    sparse n (le_of_max_le_left hn) E r s t rect
  let R := fun i j k => c i = c j ∧ a i = a k ∧ b j = b k ∧ ¬ (i = j ∧ i = k)
  obtain ⟨T, instT, f, inj, kept, free⟩ :=
    independent F R (fun _ h => h.2.2.2 ⟨rfl, rfl⟩) bound
  have good (i j k : T) (h : c (f i) = c (f j)) (u : a (f i) = a (f k))
      (v : b (f j) = b (f k)) : i = j ∧ i = k := by
    have eq : f i = f j ∧ f i = f k :=
      Classical.byContradiction fun bad => free i j k ⟨h, u, v, bad⟩
    exact ⟨inj eq.1, inj eq.2⟩
  obtain ⟨G, instG, x, y, z, d, size, loss, rule, xy, dy, xd, link⟩ :=
    pack n (le_of_max_le_right hn) T (a ∘ f) (b ∘ f) (c ∘ f) good
  let A := fun u v => ∃ i, (u = x i ∨ u = d i) ∧ v = y i
  let D := fun w u => (∃ i, u = x i ∧ z i = w) ∨
    (∃ i, u = d i ∧ ¬ ∃ j, z j = w ∧ y j = y i)
  refine ⟨A, D, ?_, ?_⟩
  · rintro _ _ _ _ ⟨i, h | h, _⟩ ⟨j, _, e⟩ <;> rw [h, e]
    · exact xy i j
    · exact dy i j
  let U := fun w u v => D w u ∧ A u v ∧ ∀ q, D w q → A q v → q = u
  let cells := {p : Fin n × Fin n // ∃ w, U w p.1 p.2 ∧ ∀ v, U w p.1 v → v = p.2}
  have own (i : G) : U (z i) (x i) (y i) := by
    refine ⟨Or.inl ⟨i, rfl, rfl⟩, ⟨i, Or.inl rfl, rfl⟩, ?_⟩
    rintro q (⟨j, rfl, hj⟩ | ⟨j, rfl, hj⟩) ⟨k, hk | hk, he⟩
    · exact congrArg x (rule j i k hj hk he).1
    · exact (xd j k hk).elim
    · exact (xd k j hk.symm).elim
    · exact (hj ⟨i, rfl, he.trans ((link j k).mp hk).symm⟩).elim
  have only (i : G) (v : Fin n) (hv : U (z i) (x i) v) : v = y i := by
    obtain ⟨k, hk, he⟩ := hv.2.1
    have row := hk.resolve_right (xd i k)
    by_cases used : ∃ j, z j = z i ∧ y j = y k
    · obtain ⟨j, hj, hy⟩ := used
      exact he.trans (congrArg y (rule i j k hj.symm row hy).2.symm)
    · have eq := hv.2.2 (d k) (Or.inr ⟨k, rfl, used⟩) ⟨k, Or.inr rfl, he⟩
      exact (xd i k eq.symm).elim
  let send (i : G) : cells := ⟨(x i, y i), z i, own i, only i⟩
  have emb : Function.Injective send := by
    intro i j h
    have eq : (x i, y i) = (x j, y j) := congrArg Subtype.val h
    exact (rule i i j rfl (congrArg Prod.fst eq) (congrArg Prod.snd eq)).2
  have count : Fintype.card G ≤ Nat.card cells := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective send emb
  refine ⟨size.trans count, gain.trans ?_⟩
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul_left C (kept.trans (Nat.mul_le_mul_left L
    (loss.trans (Nat.mul_le_mul_left B count))))

end OMA.R_mo_243358_R3_H2_R1
