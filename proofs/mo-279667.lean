import OMAStatements.S_mo_279667
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_279667

theorem blockSwap_ne (n : Nat) (hn : 0 < n) : blockSwap n ≠ permId (n + n) := by
  intro h
  have := congrArg (fun e : Perm (n + n) => (e ⟨0, by omega⟩).val) h
  simp [blockSwap, permId, hn] at this
  omega

theorem blockSwap_zero : blockSwap 0 = permId 0 := by
  apply Equiv.ext; intro i; exact i.elim0

theorem biAct_diag (P : PropStruct) {m n : Nat} (x : P.Hom m n) :
    biAct P (blockSwap m) (blockSwap n) (P.horiz x x) = P.horiz x x := by
  unfold biAct
  rw [P.actL_actR, P.braid_self, ← P.actR_mul]
  have : permMul (blockSwap n) (permInv (blockSwap n)) = permId (n + n) := by
    apply Equiv.ext; intro i; simp [permMul, permInv, permId]
  rw [this, P.actR_id]

theorem part1a : ∀ (P : PropStruct) (n : Nat), 0 < n → Nonempty (P.Hom n 0) →
      ¬ LeftSigmaFreeAt P (n + n) 0 := by
  rintro P n hn ⟨x⟩ h
  have hb := P.braid_self x
  rw [show blockSwap 0 = permId (0 + 0) from blockSwap_zero, P.actR_id] at hb
  exact blockSwap_ne n hn (h _ _ hb)

theorem part1b : ∀ (P : PropStruct) (n : Nat), 0 < n → Nonempty (P.Hom 0 n) →
      ¬ RightSigmaFreeAt P 0 (n + n) := by
  rintro P n hn ⟨x⟩ h
  have hb := P.braid_self x
  rw [show blockSwap 0 = permId (0 + 0) from blockSwap_zero, P.actL_id] at hb
  exact blockSwap_ne n hn (h _ _ hb.symm)

theorem part2a : ∀ (P : PropStruct) (m n : Nat), 0 < m → 0 < n → Nonempty (P.Hom m n) →
      ¬ BiSigmaFreeAt P (m + m) (n + n) := by
  rintro P m n hm hn ⟨x⟩ h
  exact blockSwap_ne m hm (h _ _ _ (biAct_diag P x)).1

theorem part2b : ∀ (P : PropStruct) (I : PropIdeal P) (m n : Nat), 0 < m → 0 < n →
      (∃ x : P.Hom m n, ¬ I.mem (P.horiz x x)) →
      ¬ BiSigmaFreeMod P I := by
  rintro P I m n hm hn ⟨x, hx⟩ h
  exact blockSwap_ne m hm (h (by omega) (by omega) _ hx _ _ (biAct_diag P x)).1

theorem part3a : Nonempty (DiscardProp.Hom 0 0 ≃ Unit) ∧
      (∀ n : Nat, Nonempty (DiscardProp.Hom n 0)) ∧
      ContainsZeroArity DiscardZeroIdeal := by
  refine ⟨⟨?_⟩, fun n => ⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩, ?_, ?_⟩
  · refine Equiv.mk (fun _ => ()) (fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩) ?_ ?_
    · intro f; apply Subtype.ext; funext i; exact i.elim0
    · intro u; rfl
  · intro n hn f
    exact ⟨⟨0, hn⟩, fun x => x.elim0⟩
  · intro n hn g
    exact (g.val ⟨0, hn⟩).elim0

theorem part3b : OneSidedSigmaFreeMod DiscardProp DiscardZeroIdeal := by
  intro m n hm hn f hf
  have hsurj : ∀ y, ∃ x, f.val x = y := by
    intro y
    by_contra hc
    push Not at hc
    exact hf ⟨y, hc⟩
  refine ⟨fun σ hσ => ?_, fun τ hτ => ?_⟩
  · apply Equiv.ext; intro y
    obtain ⟨x, rfl⟩ := hsurj y
    have := congrArg (fun g : DiscardHom m n => g.val x) hσ
    exact this
  · apply Equiv.ext; intro y
    have := congrArg (fun g : DiscardHom m n => g.val y) hτ
    exact f.property _ _ this

theorem part3c : ¬ LeftSigmaFreeAt DiscardProp 3 1 := by
  intro h
  have := h ⟨fun _ => 0, fun i j _ => Subsingleton.elim i j⟩ (Equiv.swap 1 2)
    (Subtype.ext (funext fun i => Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide)))
  have := congrArg (fun e : Perm 3 => e 1) this
  revert this; decide

theorem part3d : ¬ BiSigmaFreeMod DiscardProp DiscardZeroIdeal := by
  refine part2b DiscardProp DiscardZeroIdeal 1 1 (by omega) (by omega) ⟨DiscardProp.idP 1, ?_⟩
  rintro ⟨y, hy⟩
  apply hy y
  revert y
  decide

theorem solution_aux : type_of% @main :=
  ⟨part1a, part1b, part2a, part2b, part3a, part3b, part3c, part3d⟩

end OMA.S_mo_279667

theorem OMA.solution : type_of% @OMA.S_mo_279667.main := OMA.S_mo_279667.solution_aux
