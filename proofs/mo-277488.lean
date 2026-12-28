import OMAStatements.S_mo_277488

section

open OMA.S_mo_277488 SimpleGraph

namespace OMA.P_mo_277488

variable {n : ℕ}

def H (w : Fin (n+1) → ℤ) (p : Permutation n) : ℤ :=
  ∑ x : Fin (n+1) × Fin (n+1), if x.1 < x.2 ∧ p x.2 < p x.1 then w (p x.2) else 0

lemma H_mul (w : Fin (n+1) → ℤ) (p : Permutation n) (i : Fin n) :
    H w (p * adjacentSwap i) = H w p + (if p i.castSucc < p i.succ then w (p i.castSucc) else 0)
      - (if p i.succ < p i.castSucc then w (p i.succ) else 0) := by
  have e : H w (p * adjacentSwap i) = ∑ x : Fin (n+1) × Fin (n+1),
      if adjacentSwap i x.1 < adjacentSwap i x.2 ∧ p x.2 < p x.1 then w (p x.2) else 0 := by
    rw [H, ← Equiv.sum_comp ((adjacentSwap i).prodCongr (adjacentSwap i))]
    simp [adjacentSwap]; rfl
  rw [e, H, add_sub_assoc, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
    Finset.sum_eq_add (i.succ, i.castSucc) (i.castSucc, i.succ)]
  · simp [adjacentSwap, i.castSucc_lt_succ, i.castSucc_lt_succ.not_gt, sub_eq_add_neg]
  · simp [Fin.ext_iff]
  · rintro ⟨a, b⟩ - ⟨h1, h2⟩
    have : adjacentSwap i a < adjacentSwap i b ↔ a < b := by
      simp only [adjacentSwap, Equiv.swap_apply_def]
      split_ifs <;> simp_all [Fin.ext_iff, Fin.lt_def, -Fin.val_fin_lt] <;> omega
    simp [this]
  all_goals simp

lemma H_dist (w : Fin (n+1) → ℤ) (hw : ∀ a, |w a| ≤ 1) {u v : Permutation n}
    (h : (graph n).Reachable u v) : H w u - H w v ≤ (graph n).dist u v := by
  have key : ∀ p i, |H w (p * adjacentSwap i) - H w p| ≤ 1 := fun p i => by
    rw [H_mul, add_sub_assoc, add_sub_cancel_left]
    split_ifs with a b <;> first | exact absurd b a.asymm | simp [hw]
  obtain ⟨c, hc⟩ := h.exists_walk_length_eq_dist
  rw [← hc]; clear hc h
  induction c with
  | nil => simp
  | @cons a b d e c ih =>
    rw [Walk.length_cons]
    obtain ⟨-, i, e⟩ := e
    have h1 := abs_le.mp (key a i)
    have h2 := abs_le.mp (key b i)
    rcases e with rfl | rfl <;> omega

lemma H_nonneg (p : Permutation n) : 0 ≤ H 1 p :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> simp

lemma D (u v : Permutation n) :
    (graph n).Reachable u v ∧ ((graph n).dist u v : ℤ) ≤ H 1 (u⁻¹ * v) := by
  by_cases h : u⁻¹ * v = 1
  · obtain rfl := inv_mul_eq_one.mp h
    simp [H_nonneg]
  obtain ⟨i, hi⟩ : ∃ i : Fin n, (u⁻¹ * v) i.succ < (u⁻¹ * v) i.castSucc := by
    by_contra! c
    have m : StrictMono ⇑(u⁻¹ * v) := Fin.strictMono_iff_lt_succ.mpr fun i =>
      (c i).lt_of_ne ((u⁻¹ * v).injective.ne i.castSucc_lt_succ.ne)
    exact h (Equiv.ext (congrFun m.eq_id))
  have e : H 1 (u⁻¹ * (v * adjacentSwap i)) = H 1 (u⁻¹ * v) - 1 := by
    rw [← mul_assoc, H_mul, if_neg hi.asymm, if_pos hi, add_zero, Pi.one_apply]
  obtain ⟨hr, hd⟩ := D u (v * adjacentSwap i)
  have a : (graph n).Adj (v * adjacentSwap i) v :=
    ⟨mul_ne_left.mpr (mt Equiv.swap_eq_one_iff.mp i.castSucc_lt_succ.ne), i, .inr rfl⟩
  have := a.diff_dist_adj (u := u)
  exact ⟨hr.trans a.reachable, by omega⟩
termination_by (H 1 (u⁻¹ * v)).toNat
decreasing_by
  have := H_nonneg (u⁻¹ * (v * adjacentSwap i))
  omega

lemma geo {u v : Permutation n} (c : (graph n).Walk u v) (hc : c.length = (graph n).dist u v) :
    IsGeodesic (fun i : Fin (c.length + 1) => c.getVert i) :=
  ⟨fun i => c.adj_getVert_succ i.isLt, by simpa using hc.symm⟩

def X (n lo m : ℕ) : Permutation n :=
  Function.Involutive.toPerm (fun v : Fin (n+1) =>
    ⟨if lo ≤ v.val ∧ v.val < lo + m ∧ lo + m ≤ n+1 then 2*lo+m-1-v.val else v.val,
      by split_ifs <;> omega⟩) fun v => by ext; dsimp; split_ifs <;> omega

lemma X_val (lo m : ℕ) (v : Fin (n+1)) : (X n lo m v).val =
    if lo ≤ v.val ∧ v.val < lo + m ∧ lo + m ≤ n+1 then 2*lo+m-1-v.val else v.val := rfl

lemma ids (m : ℕ) (h : m + m ≤ n+1) :
    H 1 (X n 0 m * X n m m) = H 1 (X n 0 m) + H 1 (X n m m) ∧
    H (fun a => if m ≤ a.val then 1 else -1) (X n m m)
      - H (fun a => if m ≤ a.val then 1 else -1) (X n 0 m) = H 1 (X n 0 m) + H 1 (X n m m) := by
  simp only [H, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  constructor <;> refine Finset.sum_congr rfl fun x _ => ?_
  all_goals
    simp only [Pi.one_apply, Fin.lt_def, Equiv.Perm.mul_apply, X_val]
    split_ifs <;> omega

lemma cnt (lo m : ℕ) (h : lo + m ≤ n+1) : (m.choose 2 : ℤ) ≤ H 1 (X n lo m) := by
  have c := Fintype.card_product_filter_lt (α := Fin m)
  rw [Fintype.card_fin] at c
  simp only [H, ← c, Pi.one_apply, Finset.sum_boole]
  let f := Fin.castLE h ∘ Fin.natAdd lo
  have hf : f.Injective := (Fin.castLE_injective h).comp (Fin.natAdd_injective m lo)
  exact_mod_cast Finset.card_le_card_of_injOn (Prod.map f f) (fun x hx => by
    simp [f, Fin.lt_def, X_val, -Fin.val_fin_lt] at hx ⊢; split_ifs <;> omega) (hf.prodMap hf).injOn

end OMA.P_mo_277488

open OMA.P_mo_277488

theorem OMA.solution : type_of% @OMA.S_mo_277488.main := by
  intro n _
  obtain ⟨m, e⟩ : ∃ m, (n+1)/2 = m := ⟨_, rfl⟩
  have hm : m + m ≤ n+1 := by omega
  rw [e]
  have ⟨i1, i2⟩ := ids m hm
  have cx := cnt (n := n) 0 m (by omega)
  have cy := cnt m m hm
  set α := X n 0 m with hα
  set β := X n m m with hβ
  have g := fun u v : Permutation n => (D u v).1.exists_walk_length_eq_dist
  obtain ⟨wP, hP⟩ := g 1 α
  obtain ⟨wQ, hQ⟩ := g α (α * β)
  obtain ⟨w1, h1⟩ := g 1 β
  obtain ⟨w2, h2⟩ := g β (α * β)
  have bP := (D 1 α).2
  have bQ := (D α (α * β)).2
  have b1 := (D 1 β).2
  have b2 := (D β (α * β)).2
  have c : β⁻¹ * (α * β) = α := by
    rw [inv_mul_eq_iff_eq_mul]
    refine Equiv.ext fun v => Fin.ext ?_
    simp only [hα, hβ, Equiv.Perm.mul_apply, X_val]
    split_ifs <;> omega
  rw [inv_one, one_mul] at bP b1
  rw [inv_mul_cancel_left] at bQ
  rw [c] at b2
  have hlow := H_dist 1 (by simp) (D (α * β) 1).1
  rw [show H 1 (1 : Permutation n) = 0 from
    Finset.sum_eq_zero fun x _ => if_neg fun h => lt_asymm h.1 h.2, dist_comm] at hlow
  have hR : (w1.append w2).length = (graph n).dist 1 (α * β) := by
    refine le_antisymm ?_ (dist_le _)
    rw [Walk.length_append]; omega
  have key : ∀ z (l : ℕ), (graph n).dist z α ≤ l →
      (m.choose 2 : ℤ) + l ≤ H 1 α + H 1 β → m.choose 2 ≤ (graph n).dist β z := by
    intro z l h h'
    have hw : ∀ a : Fin (n+1), |(if m ≤ a.val then 1 else -1 : ℤ)| ≤ 1 := fun a => by
      split_ifs <;> simp
    have e1 := H_dist _ hw (D β z).1
    have e2 := H_dist _ hw (D z α).1
    omega
  refine ⟨_, _, _, _, _, _, geo wP hP, geo wQ hQ, geo _ hR, by simp, by simp, by simp [Walk.getVert_append],
    ⟨w1.length, by simp⟩, fun i => ?_, fun j => ?_⟩
  all_goals simp [Walk.getVert_append]
  · exact key _ wP.length ((dist_le (wP.drop i)).trans (by simp)) (by omega)
  · exact key _ wQ.length (dist_comm.trans_le ((dist_le (wQ.take j)).trans (by simp))) (by omega)

end
