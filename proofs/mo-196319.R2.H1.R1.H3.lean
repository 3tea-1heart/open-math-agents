import OMAReductions.R_mo_196319_R2_H1_R1

-- Credit: @grosslynne397-ai
-- Inclusion-exclusion for the finite certificate of @qixingyiguan.
open Finset

private theorem card_filtered {α : Type} (P : α → Prop) (t : Finset α)
    (h : ∀ a, P a ↔ a ∈ t) :
    Nat.card {a : α // P a} = t.card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card,
    Fintype.card_coe]

-- A coloring satisfying the equalities on S descends uniquely to the
-- quotient, including a free color for every isolated vertex.
private theorem collapsed {m : ℕ} (S : Finset (Fin m × Fin m)) :
    Nat.card {c : Fin m → Fin 10 // ∀ e ∈ S, c e.1 = c e.2} =
      10 ^ Nat.card (Quot (fun i j => (i,j) ∈ S)) := by
  let R : Fin m → Fin m → Prop := fun i j => (i,j) ∈ S
  let e : {c : Fin m → Fin 10 // ∀ p ∈ S, c p.1 = c p.2} ≃ (Quot R → Fin 10) :=
    { toFun := fun c => Quot.lift c.val (fun i j h => c.property (i,j) h)
      invFun := fun g => ⟨fun i => g (Quot.mk R i),
        fun p hp => congrArg g (Quot.sound (r := R) (a := p.1) (b := p.2) hp)⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro g
        funext x
        induction x using Quot.inductionOn
        rfl }
  haveI : Finite (Quot R) := Finite.of_surjective (Quot.mk R) Quot.mk_surjective
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

theorem OMA.solution : OMA.R_mo_196319_R2_H1_R1.H3 := by
  classical
  intro m E
  let bad : Fin m × Fin m → Finset (Fin m → Fin 10) :=
    fun p => univ.filter fun c => c p.1 = c p.2
  have h := inclusion_exclusion_card_inf_compl E bad
  have clean : Nat.card {c : Fin m → Fin 10 // ∀ p ∈ E, c p.1 ≠ c p.2} =
      (E.inf fun p => (bad p)ᶜ).card :=
    card_filtered _ _ (by intro c; simp [mem_inf, bad])
  rw [clean, h]
  refine sum_congr rfl fun S _ => ?_
  have hS : Nat.card {c : Fin m → Fin 10 // ∀ p ∈ S, c p.1 = c p.2} =
      (S.inf bad).card := card_filtered _ _ (by intro c; simp [mem_inf, bad])
  rw [← hS, collapsed, Nat.cast_pow]
  norm_num
