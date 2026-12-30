import OMAStatements.S_mo_164749_c2

namespace OMA.P_mo_164749_c2

open Equiv Equiv.Perm

/-- `v` is a successor of `w` in the De Bruijn graph. -/
def Edge {B d : ℕ} (w v : Fin (d + 1) → Fin B) : Prop :=
  ∀ i : Fin d, v i.castSucc = w i.succ

/-- A set containing `w₀` and closed under edges contains every word. -/
lemma reach {B d : ℕ} (O : (Fin (d + 1) → Fin B) → Prop) (w₀ : Fin (d + 1) → Fin B)
    (h0 : O w₀) (hc : ∀ w v, O w → Edge w v → O v) (v : Fin (d + 1) → Fin B) : O v := by
  let u : ℕ → Fin (d + 1) → Fin B := fun k i =>
    if h : i.val + k < d + 1 then w₀ ⟨i.val + k, h⟩
    else if h' : i.val + k - (d + 1) < d + 1 then v ⟨i.val + k - (d + 1), h'⟩ else v i
  have hu : ∀ k, k ≤ d + 1 → O (u k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : u 0 = w₀ := by
        funext i
        have := i.isLt
        simp [u]
        intro h; omega
      rw [this]; exact h0
    | succ k ih =>
      intro hk
      refine hc _ _ (ih (by omega)) ?_
      intro i
      have := i.isLt
      have e : i.val + (k + 1) = i.val + 1 + k := by omega
      simp only [u, Fin.val_castSucc, Fin.val_succ, e]
      split_ifs <;> first | rfl | omega
  have : u (d + 1) = v := by
    funext i
    have := i.isLt
    simp [u]
    intro h; omega
  rw [← this]; exact hu _ le_rfl

/-- Merging two cycles: if `w` and `v` lie in different cycles of `σ`, then
`swap v (σ w) * σ` has every cycle of `σ` inside one of its cycles, and joins `w` to `v`. -/
lemma merge {X : Type*} [DecidableEq X] [Finite X] (σ : Perm X) (w v : X)
    (h : ¬ σ.SameCycle w v) :
    (∀ x y, σ.SameCycle x y → (swap v (σ w) * σ).SameCycle x y) ∧
      (swap v (σ w) * σ).SameCycle w v := by
  set τ := swap v (σ w) * σ with hτ
  have step : ∀ y, τ.SameCycle y (τ y) := fun y => ⟨1, by simp⟩
  have hw : τ w = v := by simp [hτ]
  have hne : ∀ y, y ≠ w → σ y ≠ v → τ y = σ y := by
    intro y h1 h2
    simp only [hτ, Perm.mul_apply]
    exact swap_apply_of_ne_of_ne h2 (fun h => h1 (σ.injective h))
  have hwv : τ.SameCycle w v := hw ▸ step w
  have orb : ∀ k : ℕ, τ.SameCycle v ((σ ^ k) v) := by
    intro k
    induction k with
    | zero => exact SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases h2 : σ ((σ ^ k) v) = v
      · rw [h2]
      · have h1 : (σ ^ k) v ≠ w := by
          intro h1
          exact h (SameCycle.symm ⟨k, by simpa using h1⟩)
        rw [← hne _ h1 h2]
        exact ih.trans (step _)
  have pre : ∀ y, σ y = v → ∃ k : ℕ, (σ ^ k) v = y := by
    intro y hy
    have : σ.SameCycle v y := SameCycle.symm ⟨1, by simpa using hy⟩
    obtain ⟨k, -, hk⟩ := this.exists_pow_eq'
    exact ⟨k, hk⟩
  have one : ∀ y, τ.SameCycle y (σ y) := by
    intro y
    by_cases h2 : σ y = v
    · rw [h2]
      have hy : ∃ k : ℕ, (σ ^ k) v = y := by
        exact pre y h2
      obtain ⟨k, hk⟩ := hy
      exact (hk ▸ orb k).symm
    · by_cases h1 : y = w
      · subst h1
        have hu := step (σ.symm v)
        have : τ (σ.symm v) = σ y := by simp [hτ]
        rw [this] at hu
        have hy : ∃ k : ℕ, (σ ^ k) v = σ.symm v := by
          exact pre _ (by simp)
        obtain ⟨k, hk⟩ := hy
        exact (hwv.trans (hk ▸ orb k)).trans hu
      · rw [← hne y h1 h2]; exact step y
  refine ⟨?_, hwv⟩
  have hn : ∀ (k : ℕ) x, τ.SameCycle x ((σ ^ k) x) := by
    intro k x
    induction k with
    | zero => exact SameCycle.refl _ _
    | succ k ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (one _)
  rintro x y ⟨k, rfl⟩
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using hn n x
  · have := hn n ((σ ^ (-(n : ℤ))) x)
    rw [← zpow_natCast, ← Perm.mul_apply, ← zpow_add] at this
    simpa using this.symm

lemma exists_cyclic (B d : ℕ) (w₀ : Fin (d + 1) → Fin B) :
    ∃ σ : Perm (Fin (d + 1) → Fin B), (∀ w, Edge w (σ w)) ∧ ∀ x, σ.SameCycle w₀ x := by
  classical
  let G : Finset (Perm (Fin (d + 1) → Fin B)) := Finset.univ.filter fun σ => ∀ w, Edge w (σ w)
  have hG : G.Nonempty := by
    refine ⟨(finRotate (d + 1)).symm.arrowCongr (Equiv.refl _), ?_⟩
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    intro w i
    simp [Equiv.arrowCongr]
  obtain ⟨σ, hσ, hmax⟩ := G.exists_max_image
    (fun σ => (Finset.univ.filter fun x => σ.SameCycle w₀ x).card) hG
  have hσ' : ∀ w, Edge w (σ w) := by simpa [G] using hσ
  refine ⟨σ, hσ', ?_⟩
  by_contra hcon
  have : ∃ w v, σ.SameCycle w₀ w ∧ Edge w v ∧ ¬ σ.SameCycle w₀ v := by
    by_contra h
    push Not at h
    exact hcon (reach _ w₀ (SameCycle.refl _ _) h)
  obtain ⟨w, v, h1, h2, h3⟩ := this
  obtain ⟨m1, m2⟩ := merge σ w v (fun h => h3 (h1.trans h))
  have hτ : (swap v (σ w) * σ) ∈ G := by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x i
    rw [Perm.mul_apply, swap_apply_def]
    split_ifs with e1 e2
    · rw [hσ' w i, ← h2 i, ← e1, hσ' x i]
    · rw [h2 i, ← hσ' w i, ← e2, hσ' x i]
    · exact hσ' x i
  refine absurd (hmax _ hτ) (not_le.2 (Finset.card_lt_card ?_))
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨v, by simpa using (m1 _ _ h1).trans m2, by simpa using h3⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact m1 _ _ hx

end OMA.P_mo_164749_c2

open OMA.P_mo_164749_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_164749_c2.main := by
  intro B D hB hD
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  have : NeZero B := ⟨by omega⟩
  have : NeZero (B ^ (d + 1)) := ⟨pow_ne_zero _ (by omega)⟩
  obtain ⟨σ, hE, hσ⟩ := exists_cyclic B d (fun _ => 0)
  set w₀ : Fin (d + 1) → Fin B := fun _ => 0
  have hcyc : σ.IsCycleOn ((Finset.univ : Finset (Fin (d + 1) → Fin B)) : Set _) := by
    refine ⟨by simpa using σ.bijective, fun x _ y _ => (hσ x).symm.trans (hσ y)⟩
  have hcard : (Finset.univ : Finset (Fin (d + 1) → Fin B)).card = B ^ (d + 1) := by simp
  have hpow : ∀ m n : ℕ, (σ ^ m) w₀ = (σ ^ n) w₀ ↔ m ≡ n [MOD B ^ (d + 1)] := by
    intro m n
    rw [hcyc.pow_apply_eq_pow_apply (Finset.mem_univ _), hcard]
  have hread : ∀ (j : ℕ) (hj : j < d + 1) (m : ℕ), (σ ^ m) w₀ ⟨j, hj⟩ = (σ ^ (m + j)) w₀ 0 := by
    intro j
    induction j with
    | zero => intro hj m; rfl
    | succ j ih =>
      intro hj m
      have := hE ((σ ^ m) w₀) ⟨j, by omega⟩
      rw [← Equiv.Perm.mul_apply, ← pow_succ'] at this
      have h2 := ih (by omega) (m + 1)
      rw [show m + (j + 1) = m + 1 + j by omega, ← h2]
      exact this.symm
  refine ⟨fun t => (σ ^ t.val) w₀ 0, fun j => ((j : ℕ) : ZMod _), ?_⟩
  have key : (fun t : ZMod (B ^ (d + 1)) => fun j : Fin (d + 1) =>
      (σ ^ (t + ((j : ℕ) : ZMod (B ^ (d + 1)))).val) w₀ 0) = fun t => (σ ^ t.val) w₀ := by
    funext t j
    rw [show (σ ^ t.val) w₀ j = _ from hread j.val j.isLt t.val]
    refine congrFun ((hpow _ _).2 ?_) 0
    rw [← ZMod.natCast_eq_natCast_iff]
    simp
  show Function.Bijective (fun t : ZMod (B ^ (d + 1)) => fun j : Fin (d + 1) =>
      (σ ^ (t + ((j : ℕ) : ZMod (B ^ (d + 1)))).val) w₀ 0)
  rw [key, Fintype.bijective_iff_injective_and_card]
  constructor
  · intro a b hab
    have := (hpow _ _).1 hab
    rw [← ZMod.natCast_eq_natCast_iff] at this
    simpa using this
  · simp [ZMod.card]
