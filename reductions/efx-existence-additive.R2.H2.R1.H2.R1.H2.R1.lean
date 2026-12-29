import OMAReductions.R_efx_existence_additive_R2_H2_R1_H2_R1

-- Credit: @iKzN
namespace OMA.R_efx_existence_additive_R2_H2_R1_H2_R1_H2_R1

open Finset Matrix

/-- Hall obstruction for a partition. The same deletion beats every
slot in J for the given agent. Only rectangles of total size n+1 are needed. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (u : Fin n → Fin m → ℕ) (P : Fin n → Finset (Fin m)),
    (∃ σ : Equiv.Perm (Fin n), ∀ i t x, x ∈ P t →
      (∑ g ∈ (P t).erase x, u i g) ≤ ∑ g ∈ P (σ i), u i g) ∨
    ∃ I J : Finset (Fin n), I.card + J.card = n + 1 ∧
      ∀ i ∈ I, ∃ t ∉ J, ∃ x ∈ P t, ∀ j ∈ J,
        (∑ g ∈ P j, u i g) < ∑ g ∈ (P t).erase x, u i g

/-- D i lists strict comparisons (loser, winner). If these lists obstruct
every partition into nonempty slots, one agent must admit a balanced trade.
The weights are computed from the chosen columns, so no search over
unbounded coefficients or utility values occurs. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (S : Finset (Fin m)), 0 < n → 2 * n < S.card →
    ∀ b : Fin n → Fin m, (∀ i, b i ∈ S) →
    (¬ ∃ a ∈ S, ∃ c ∈ S, ∀ i, b i = a ∨ b i = c) →
    ∀ D : Fin n → Finset (Finset (Fin m) × Finset (Fin m)),
    (∀ i, ∀ p ∈ D i, p.1 ⊆ S ∧ p.2 ⊆ S) →
    (∀ i, ∀ x ∈ S, (∅, {x}) ∈ D i) →
    (∀ i, ∀ x ∈ S, b i ≠ x → ({b i}, {x}) ∈ D i) →
    (∀ P : Fin n → Finset (Fin m),
      (∀ g, g ∈ S ↔ ∃ j, g ∈ P j) →
      (∀ g i j, g ∈ P i → g ∈ P j → i = j) →
      (∀ j, (P j).Nonempty) →
      ∃ I J : Finset (Fin n), I.card + J.card = n + 1 ∧
        ∀ i ∈ I, ∃ t ∉ J, ∃ x ∈ P t, ∀ j ∈ J, (P j, (P t).erase x) ∈ D i) →
    ∃ (i : Fin n) (k : ℕ) (p : Fin k → Finset (Fin m) × Finset (Fin m)),
      0 < k ∧ k ≤ S.card + 1 ∧ (∀ j, p j ∈ D i) ∧
      let z (j : Fin k) (x : ↥S) : ℤ :=
        (if x.val ∈ (p j).2 then 1 else 0) - (if x.val ∈ (p j).1 then 1 else 0)
      let M : Matrix (Option ↥S) (Fin k) ℤ :=
        Matrix.of fun e j => Option.elim e 1 (fun x => z j x)
      let G := M.transpose * M
      let w := G.det • (G.adjugate *ᵥ (fun _ => (1 : ℤ)))
      (∀ j, 0 < w j) ∧ ∀ x : ↥S, ∑ j, w j * z j x = 0

lemma pairing {m : ℕ} (S A B : Finset (Fin m)) (ha : A ⊆ S) (hb : B ⊆ S)
    (v : Fin m → ℤ) :
    (∑ x : ↥S, v x.val * ((if x.val ∈ B then 1 else 0) -
        (if x.val ∈ A then 1 else 0))) = (∑ x ∈ B, v x) - ∑ x ∈ A, v x := by
  let f (x : Fin m) := v x * ((if x ∈ B then 1 else 0) - (if x ∈ A then 1 else 0))
  rw [← sum_subtype S (fun x => Iff.rfl) f]
  simp only [f, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib,
    sum_ite_mem, inter_eq_right.mpr ha, inter_eq_right.mpr hb]

lemma no_trade {m k : ℕ} (S : Finset (Fin m)) (u : Fin m → ℕ)
    (p : Fin k → Finset (Fin m) × Finset (Fin m)) (hk : 0 < k)
    (sub : ∀ j, (p j).1 ⊆ S ∧ (p j).2 ⊆ S)
    (lt : ∀ j, (∑ g ∈ (p j).1, u g) < ∑ g ∈ (p j).2, u g)
    (w : Fin k → ℤ) (pos : ∀ j, 0 < w j)
    (bal : ∀ x : ↥S, ∑ j, w j * ((if x.val ∈ (p j).2 then 1 else 0) -
      (if x.val ∈ (p j).1 then 1 else 0)) = 0) : False := by
  let z (j : Fin k) (x : ↥S) : ℤ :=
    (if x.val ∈ (p j).2 then 1 else 0) - (if x.val ∈ (p j).1 then 1 else 0)
  have inc (j : Fin k) : 0 < ∑ x : ↥S, (u x.val : ℤ) * z j x := by
    unfold z
    rw [pairing S _ _ (sub j).1 (sub j).2 (fun g => (u g : ℤ)), sub_pos]
    exact_mod_cast lt j
  have : NeZero k := ⟨hk.ne'⟩
  have up : 0 < ∑ j, w j * ∑ x : ↥S, (u x.val : ℤ) * z j x :=
    sum_pos (fun j _ => mul_pos (pos j) (inc j)) univ_nonempty
  apply up.ne'
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  simp_rw [mul_left_comm _ (u x.val : ℤ)]
  rw [← mul_sum, show ∑ j, w j * z j x = 0 from bal x, mul_zero]

theorem main : H1 → H2 → OMA.R_efx_existence_additive_R2_H2_R1_H2_R1.H2 := by
  intro hall trade n m u hn hp inj S _ many diff
  have neS : S.Nonempty := card_pos.mp (by omega)
  choose b mem least using fun i => S.exists_min_image (u i) neS
  have spread : ¬ ∃ a ∈ S, ∃ c ∈ S, ∀ i, b i = a ∨ b i = c := by
    rintro ⟨a, ha, c, hc, h⟩
    refine diff ⟨a, ha, c, hc, fun i => ?_⟩
    rcases h i with e | e
    · left; rw [← e]; exact least i
    · right; rw [← e]; exact least i
  let D (i : Fin n) : Finset (Finset (Fin m) × Finset (Fin m)) :=
    univ.filter fun p => p.1 ⊆ S ∧ p.2 ⊆ S ∧
      (∑ g ∈ p.1, u i g) < ∑ g ∈ p.2, u i g
  have inside : ∀ i, ∀ p ∈ D i, p.1 ⊆ S ∧ p.2 ⊆ S := by
    intro i p h
    exact ⟨(mem_filter.mp h).2.1, (mem_filter.mp h).2.2.1⟩
  have unit : ∀ i, ∀ x ∈ S, (∅, {x}) ∈ D i := by
    intro i x hx
    exact mem_filter.mpr ⟨mem_univ _, empty_subset _, singleton_subset_iff.mpr hx,
      by simpa using (hp i x).1⟩
  have bottom : ∀ i, ∀ x ∈ S, b i ≠ x → ({b i}, {x}) ∈ D i := by
    intro i x hx hne
    refine mem_filter.mpr ⟨mem_univ _, singleton_subset_iff.mpr (mem i),
      singleton_subset_iff.mpr hx, ?_⟩
    simp only [sum_singleton]
    refine lt_of_le_of_ne (least i x hx) ?_
    intro e
    have h : ({b i} : Finset (Fin m)) = {x} := inj i (by simpa using e)
    exact hne (singleton_inj.mp h)
  by_contra no
  have blocked (P : Fin n → Finset (Fin m))
      (cover : ∀ g, g ∈ S ↔ ∃ j, g ∈ P j)
      (disj : ∀ g i j, g ∈ P i → g ∈ P j → i = j)
      (_ : ∀ j, (P j).Nonempty) :
      ∃ I J : Finset (Fin n), I.card + J.card = n + 1 ∧
        ∀ i ∈ I, ∃ t ∉ J, ∃ x ∈ P t, ∀ j ∈ J, (P j, (P t).erase x) ∈ D i := by
    have sub (j) : P j ⊆ S := fun g h => (cover g).mpr ⟨j, h⟩
    rcases hall n m u P with ⟨σ, ok⟩ | ⟨I, J, sz, bad⟩
    · exfalso
      refine no ⟨fun i => P (σ i), fun g => ?_, fun g i j hi hj =>
        σ.injective (disj g _ _ hi hj), fun i j => ok i (σ j)⟩
      rw [cover]
      exact ⟨fun ⟨j, h⟩ => ⟨σ.symm j, by simpa using h⟩, fun ⟨i, h⟩ => ⟨σ i, h⟩⟩
    · refine ⟨I, J, sz, ?_⟩
      intro i hi
      obtain ⟨t, ht, x, hx, lt⟩ := bad i hi
      exact ⟨t, ht, x, hx, fun j hj => mem_filter.mpr
        ⟨mem_univ _, sub j, (erase_subset _ _).trans (sub t), lt j hj⟩⟩
  obtain ⟨i, k, p, hk, _, hD, cert⟩ :=
    trade n m S hn many b mem spread D inside unit bottom blocked
  dsimp only at cert
  exact no_trade S (u i) p hk (fun j => inside i _ (hD j))
    (fun j => (mem_filter.mp (hD j)).2.2.2) _ cert.1 cert.2

end OMA.R_efx_existence_additive_R2_H2_R1_H2_R1_H2_R1
