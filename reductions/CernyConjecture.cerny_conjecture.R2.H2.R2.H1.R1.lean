import OMAReductions.R_CernyConjecture_cerny_conjecture_R2_H2_R2
import Mathlib

-- Reduction CernyConjecture.cerny_conjecture.R2.H2.R2.H1.R1
-- Credit: @TheBeems
-- Count both orientations at every positive pair distance, reserving
-- the diagonal. This settles short prefixes of rank at most two.
-- In the remaining cases separate machines attaining rank exactly two
-- from machines that must jump straight to a singleton image.

namespace OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R2_H1_R1

private theorem countPairs {σ : Type} [Fintype σ]
    (D : σ → σ → ℕ) (symm : ∀ x y, D x y = D y x) (diag : ∀ x, D x x = 0)
    (k : ℕ) (levels : ∀ i : Fin k, ∃ x y, D x y = i.val + 1) :
    2 * k + Fintype.card σ ≤ Fintype.card σ * Fintype.card σ := by
  classical
  choose a b hab using levels
  have hne (i : Fin k) : a i ≠ b i := by
    intro h
    have hi := hab i
    rw [h, diag] at hi
    omega
  let pair (d : Bool) (i : Fin k) : σ × σ :=
    if d then (b i, a i) else (a i, b i)
  have hpair (d : Bool) (i : Fin k) : D (pair d i).1 (pair d i).2 = i.val + 1 := by
    cases d
    · exact hab i
    · exact (symm (b i) (a i)).trans (hab i)
  let enc : (Bool × Fin k) ⊕ σ → σ × σ :=
    Sum.elim (fun p => pair p.1 p.2) (fun x => (x, x))
  have hinj : Function.Injective enc := by
    rintro (⟨d, i⟩ | x) (⟨e, j⟩ | y) he
    · change pair d i = pair e j at he
      have hij : i = j := by
        apply Fin.ext
        have h := hpair d i
        rw [he, hpair] at h
        omega
      subst j
      have hde : d = e := by
        cases d <;> cases e
        · rfl
        · exact (hne i (congrArg Prod.fst he)).elim
        · exact (hne i (congrArg Prod.snd he)).elim
        · rfl
      subst e
      rfl
    · change pair d i = (y, y) at he
      have h := hpair d i
      rw [he, diag] at h
      omega
    · change (x, x) = pair e j at he
      have h := hpair e j
      rw [← he, diag] at h
      omega
    · change (x, x) = (y, y) at he
      exact congrArg Sum.inr (congrArg Prod.fst he)
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    using Fintype.card_le_of_injective enc hinj

private theorem pairBound {α σ : Type} [Fintype σ] (M : DFA α σ)
    (hs : M.IsSynchronizing) (x y : σ) :
    ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧
      2 * w.length + Fintype.card σ ≤ Fintype.card σ * Fintype.card σ := by
  classical
  let P (a b : σ) (n : ℕ) := ∃ w : List α, w.length = n ∧ M.evalFrom a w = M.evalFrom b w
  have ex (a b : σ) : ∃ n, P a b n := by
    obtain ⟨w,p,h⟩ := hs
    exact ⟨w.length,w,rfl,(h a).trans (h b).symm⟩
  let D (a b : σ) := Nat.find (ex a b)
  have spec (a b : σ) : P a b (D a b) := Nat.find_spec (ex a b)
  have lower (a b : σ) (w : List α) (h : M.evalFrom a w = M.evalFrom b w) :
      D a b ≤ w.length := Nat.find_min' (ex a b) ⟨w,rfl,h⟩
  have rev (a b : σ) : D a b ≤ D b a := by
    obtain ⟨w,hw,e⟩ := spec b a
    exact (lower a b w e.symm).trans_eq hw
  have diag (a : σ) : D a a = 0 := Nat.eq_zero_of_le_zero (lower a a [] rfl)
  have pred (a b : σ) (h : 0 < D a b) : ∃ c d, D c d + 1 = D a b := by
    obtain ⟨w,hw,e⟩ := spec a b
    cases w with
    | nil => rw [List.length_nil] at hw; omega
    | cons t w =>
      rw [List.length_cons] at hw
      have hi := lower (M.step a t) (M.step b t) w e
      obtain ⟨v,hv,ev⟩ := spec (M.step a t) (M.step b t)
      have lo := lower a b (t :: v) ev
      rw [List.length_cons] at lo
      exact ⟨M.step a t,M.step b t,by omega⟩
  have levels (i : Fin (D x y)) : ∃ a b, D a b = i.val + 1 := by
    have down (j : ℕ) : ∀ a b, D a b = i.val + 1 + j → ∃ c d, D c d = i.val + 1 := by
      induction j with
      | zero => exact fun a b e => ⟨a,b,e⟩
      | succ j ih =>
        intro a b e
        obtain ⟨c,d,hd⟩ := pred a b (by omega)
        exact ih c d (by omega)
    exact down (D x y - (i.val+1)) x y (by have := i.isLt; omega)
  obtain ⟨w,hw,e⟩ := spec x y
  refine ⟨w,e,?_⟩
  rw [hw]
  exact countPairs D (fun a b => le_antisymm (rev a b) (rev b a)) diag (D x y) levels

def H1 : Prop :=
  ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ), M.IsSynchronizing →
    (¬ ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) →
    (∀ x y : σ, ∃ w : List α, M.evalFrom x w = y) →
    (∃ a : α, Nat.card (Set.range (fun x : σ => M.step x a)) < Fintype.card σ-1) →
    (¬ ∃ (u : List α) (x y : σ), (∀ z, M.evalFrom z u = x ∨ M.evalFrom z u = y) ∧
      2*u.length + Fintype.card σ * Fintype.card σ ≤
        2*(Fintype.card σ-1)^2 + Fintype.card σ) →
    (∃ (u : List α) (x y : σ), x ≠ y ∧
      (∃ a, M.evalFrom a u = x) ∧ (∃ b, M.evalFrom b u = y) ∧
      ∀ z, M.evalFrom z u = x ∨ M.evalFrom z u = y) →
    ∃ (u v : List α) (x y : σ), (∀ z, M.evalFrom z u = x ∨ M.evalFrom z u = y) ∧
      M.evalFrom x v = M.evalFrom y v ∧ u.length + v.length ≤ (Fintype.card σ-1)^2

def H2 : Prop :=
  ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ), M.IsSynchronizing →
    (¬ ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) →
    (∀ x y : σ, ∃ w : List α, M.evalFrom x w = y) →
    (∃ a : α, Nat.card (Set.range (fun x : σ => M.step x a)) < Fintype.card σ-1) →
    (¬ ∃ (u : List α) (x y : σ), (∀ z, M.evalFrom z u = x ∨ M.evalFrom z u = y) ∧
      2*u.length + Fintype.card σ * Fintype.card σ ≤
        2*(Fintype.card σ-1)^2 + Fintype.card σ) →
    (¬ ∃ (u : List α) (x y : σ), x ≠ y ∧
      (∃ a, M.evalFrom a u = x) ∧ (∃ b, M.evalFrom b u = y) ∧
      ∀ z, M.evalFrom z u = x ∨ M.evalFrom z u = y) →
    ∃ (u : List α) (a : α) (x : σ), (∀ z, M.step (M.evalFrom z u) a = x) ∧
      u.length + 1 ≤ (Fintype.card σ-1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R2.H1 := by
  intro first second α σ _ _ M hs hb hc hd
  have join (u v : List α) (x y : σ)
      (cover : ∀ z, M.evalFrom z u = x ∨ M.evalFrom z u = y)
      (merge : M.evalFrom x v = M.evalFrom y v) :
      M.IsSynchronizingWord (u ++ v) := by
    refine ⟨M.evalFrom y v,fun z => ?_⟩
    rw [DFA.evalFrom_of_append]
    rcases cover z with e | e
    · rw [e,merge]
    · rw [e]
  by_cases short : ∃ (u : List α) (x y : σ), (∀ z, M.evalFrom z u = x ∨ M.evalFrom z u = y) ∧
      2*u.length + Fintype.card σ * Fintype.card σ ≤
        2*(Fintype.card σ-1)^2 + Fintype.card σ
  · obtain ⟨u,x,y,cover,cost⟩ := short
    obtain ⟨v,merge,bound⟩ := pairBound M hs x y
    refine ⟨u ++ v,join u v x y cover merge,?_⟩
    rw [List.length_append]
    omega
  by_cases two : ∃ (u : List α) (x y : σ), x ≠ y ∧
      (∃ a, M.evalFrom a u = x) ∧ (∃ b, M.evalFrom b u = y) ∧
      ∀ z, M.evalFrom z u = x ∨ M.evalFrom z u = y
  · obtain ⟨u,v,x,y,cover,merge,cost⟩ := first M hs hb hc hd short two
    exact ⟨u ++ v,join u v x y cover merge,by rwa [List.length_append]⟩
  · obtain ⟨u,a,x,enter,cost⟩ := second M hs hb hc hd short two
    refine ⟨u ++ [a],⟨x,fun z => ?_⟩,by simpa only [List.length_append,List.length_cons,
      List.length_nil] using cost⟩
    rw [DFA.evalFrom_of_append,DFA.evalFrom_singleton]
    exact enter z

end OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R2_H1_R1
