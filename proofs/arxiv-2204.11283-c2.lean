import OMAStatements.S_arxiv_2204_11283_c2
import Mathlib

namespace OMA.P_arxiv_2204_11283_c2
open OMA.S_arxiv_2204_11283_c2 Filter Topology

/-- total distance -/
noncomputable def tot {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℝ :=
  ∑ w : V, (G.dist v w : ℝ)

lemma prod_eq {V : Type} [Fintype V] (G : SimpleGraph V) (h : 2 ≤ Fintype.card V) :
    meanDistance G * closeness G
      = (∑ v, tot G v) * (∑ v, (tot G v)⁻¹) / (Fintype.card V : ℝ) ^ 2 := by
  have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast h
  have h0 : (Fintype.card V : ℝ) ≠ 0 := by linarith
  have h1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  unfold meanDistance closeness vertexCloseness
  simp only [div_eq_mul_inv, ← Finset.mul_sum]
  change 1 * _ * (∑ v, tot G v) * (_ * (∑ v, (tot G v)⁻¹) * _) = _
  field_simp
  try ring

lemma tot_pos {V : Type} [Fintype V] (G : SimpleGraph V) (h : 2 ≤ Fintype.card V)
    (hG : G.Connected) (v : V) : 0 < tot G v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h
  obtain ⟨w, hw⟩ := exists_ne v
  refine Finset.sum_pos' (fun _ _ => by positivity) ⟨w, Finset.mem_univ _, ?_⟩
  exact_mod_cast hG.pos_dist_of_ne hw.symm

lemma lower {V : Type} [Fintype V] (G : SimpleGraph V) (h : 2 ≤ Fintype.card V)
    (hG : G.Connected) : 1 ≤ meanDistance G * closeness G := by
  rw [prod_eq G h]
  have h2 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  rw [le_div_iff₀ (by positivity), one_mul]
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v => √(tot G v))
    (fun v => (√(tot G v))⁻¹)
  have e1 : ∀ v, √(tot G v) * (√(tot G v))⁻¹ = 1 := fun v =>
    mul_inv_cancel₀ (Real.sqrt_pos.2 (tot_pos G h hG v)).ne'
  have e2 : ∀ v, √(tot G v) ^ 2 = tot G v := fun v => Real.sq_sqrt (tot_pos G h hG v).le
  simpa [e1, e2, inv_pow] using this

lemma wiener_le {V : Type} [Fintype V] (G : SimpleGraph V) 
    (hG : G.Connected) (u : V) :
    ∑ v, tot G v ≤ 2 * ((Fintype.card V : ℝ) - 1) * tot G u := by
  classical
  have key : ∀ x y : V, (G.dist x y : ℝ) ≤
      G.dist u x + G.dist u y - (if x = y then 2 * (G.dist u x : ℝ) else 0) := by
    intro x y
    split_ifs with hxy
    · subst hxy; rw [SimpleGraph.dist_self]; push_cast; linarith
    · have := hG.dist_triangle (u := x) (v := u) (w := y)
      rw [G.dist_comm (u := x) (v := u)] at this
      have : (G.dist x y : ℝ) ≤ G.dist u x + G.dist u y := by exact_mod_cast this
      linarith
  calc ∑ v, tot G v ≤ ∑ x, ∑ y, ((G.dist u x : ℝ) + G.dist u y
        - (if x = y then 2 * (G.dist u x : ℝ) else 0)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => key x y
    _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]
        unfold tot; ring

lemma upper {V : Type} [Fintype V] (G : SimpleGraph V) (h : 2 ≤ Fintype.card V)
    (hG : G.Connected) : meanDistance G * closeness G < 2 := by
  rw [prod_eq G h]
  have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast h
  rw [div_lt_iff₀ (by positivity), Finset.mul_sum]
  have : ∀ v ∈ Finset.univ, (∑ v, tot G v) * (tot G v)⁻¹ ≤ 2 * ((Fintype.card V : ℝ) - 1) := by
    intro v _
    rw [← div_eq_mul_inv, div_le_iff₀ (tot_pos G h hG v)]
    exact wiener_le G hG v
  have := Finset.sum_le_sum this
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  nlinarith

/-! The graphs: a clique with `a` vertices, all joined to the first vertex of a path with `k`
vertices. -/

def lev {a k : ℕ} : Fin a ⊕ Fin k → ℕ := Sum.elim (fun _ => 0) (fun j => j.1 + 1)

def K (a k : ℕ) : SimpleGraph (Fin a ⊕ Fin k) where
  Adj u v := u ≠ v ∧ lev u ≤ lev v + 1 ∧ lev v ≤ lev u + 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma K_adj {a k : ℕ} {u v : Fin a ⊕ Fin k} :
    (K a k).Adj u v ↔ u ≠ v ∧ lev u ≤ lev v + 1 ∧ lev v ≤ lev u + 1 := Iff.rfl

lemma lev_walk {a k : ℕ} {u v : Fin a ⊕ Fin k} (p : (K a k).Walk u v) :
    lev u ≤ lev v + p.length ∧ lev v ≤ lev u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := (K_adj.1 h).2
    rw [SimpleGraph.Walk.length_cons]
    omega

lemma walk_up {a k : ℕ} (n : ℕ) : ∀ u v : Fin a ⊕ Fin k, lev v = lev u + (n + 1) →
    ∃ p : (K a k).Walk u v, p.length = n + 1 := by
  induction n with
  | zero =>
    intro u v h
    have : (K a k).Adj u v := K_adj.2 ⟨by rintro rfl; omega, by omega, by omega⟩
    exact ⟨this.toWalk, by simp⟩
  | succ n ih =>
    intro u v h
    rcases v with v | v
    · simp [lev] at h
    · have hv := v.2
      have h' : v.1 + 1 = lev u + (n + 1 + 1) := h
      obtain ⟨p, hp⟩ := ih u (Sum.inr ⟨v.1 - 1, by omega⟩) (by
        change v.1 - 1 + 1 = _; omega)
      have : (K a k).Adj (Sum.inr ⟨v.1 - 1, by omega⟩) (Sum.inr v) := by
        refine K_adj.2 ⟨?_, ?_, ?_⟩
        · intro e
          have := congrArg lev e
          change v.1 - 1 + 1 = v.1 + 1 at this
          omega
        · change v.1 - 1 + 1 ≤ v.1 + 1 + 1; omega
        · change v.1 + 1 ≤ v.1 - 1 + 1 + 1; omega
      exact ⟨p.concat this, by simp [hp]⟩

lemma K_conn {a k : ℕ} (ha : 0 < a) : (K a k).Connected := by
  have hre : ∀ v, (K a k).Reachable (Sum.inl ⟨0, ha⟩) v := by
    intro v
    rcases v with v | v
    · by_cases h : (⟨0, ha⟩ : Fin a) = v
      · subst h; rfl
      · exact (K_adj.2 ⟨by simpa using h, by simp [lev], by simp [lev]⟩).reachable
    · obtain ⟨p, -⟩ := walk_up v.1 (Sum.inl ⟨0, ha⟩ : Fin a ⊕ Fin k) (Sum.inr v) (by simp [lev])
      exact p.reachable
  have : Nonempty (Fin a ⊕ Fin k) := ⟨Sum.inl ⟨0, ha⟩⟩
  exact ⟨fun u v => (hre u).symm.trans (hre v)⟩

lemma K_dist_lt {a k : ℕ} (ha : 0 < a) (n : ℕ) (u v : Fin a ⊕ Fin k) (h : lev v = lev u + (n + 1)) :
    (K a k).dist u v = n + 1 := by
  obtain ⟨p, hp⟩ := walk_up n u v h
  obtain ⟨q, hq⟩ := (K_conn ha).exists_walk_length_eq_dist u v
  have := lev_walk q
  have := SimpleGraph.dist_le p
  omega

lemma K_dist_ll {a k : ℕ} (i j : Fin a) :
    (K a k).dist (Sum.inl i) (Sum.inl j) = if i = j then 0 else 1 := by
  split_ifs with h
  · subst h; simp
  · rw [SimpleGraph.dist_eq_one_iff_adj]
    exact K_adj.2 ⟨by simpa using h, by simp [lev], by simp [lev]⟩

lemma K_dist_lr {a k : ℕ} (ha : 0 < a) (i : Fin a) (j : Fin k) :
    (K a k).dist (Sum.inl i) (Sum.inr j) = j.1 + 1 :=
  K_dist_lt ha j.1 _ _ (by simp [lev])

lemma K_dist_rr {a k : ℕ} (ha : 0 < a) (i j : Fin k) :
    (K a k).dist (Sum.inr i) (Sum.inr j) ≤ k := by
  have hi := i.2
  have hj := j.2
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · rw [K_dist_lt ha (j.1 - i.1 - 1) _ _ (by change j.1 + 1 = i.1 + 1 + _; omega)]; omega
  · rw [Fin.ext h]; simp
  · rw [SimpleGraph.dist_comm,
      K_dist_lt ha (i.1 - j.1 - 1) _ _ (by change i.1 + 1 = j.1 + 1 + _; omega)]; omega

lemma sum_lev (k : ℕ) : ∑ j : Fin k, ((j.1 : ℝ) + 1) = k * (k + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℝ) + 1) k]
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma tot_l {a k : ℕ} (ha : 0 < a) (i : Fin a) :
    tot (K a k) (Sum.inl i) = a - 1 + k * (k + 1) / 2 := by
  unfold tot
  rw [Fintype.sum_sum_type]
  simp only [K_dist_ll, K_dist_lr ha]
  push_cast
  rw [sum_lev]
  congr 1
  have : ∀ j : Fin a, (if i = j then (0 : ℝ) else 1) = 1 - if i = j then 1 else 0 := by
    intro j; split_ifs <;> simp
  simp [this, Finset.sum_sub_distrib]

lemma tot_r {a k : ℕ} (ha : 0 < a) (j : Fin k) :
    (a : ℝ) * (j.1 + 1) ≤ tot (K a k) (Sum.inr j) ∧
    tot (K a k) (Sum.inr j) ≤ a * (j.1 + 1) + k ^ 2 := by
  unfold tot
  rw [Fintype.sum_sum_type]
  have : ∀ i : Fin a, (K a k).dist (Sum.inr j) (Sum.inl i) = j.1 + 1 := fun i => by
    rw [SimpleGraph.dist_comm, K_dist_lr ha]
  simp only [this]
  have h1 : ∑ i : Fin k, ((K a k).dist (Sum.inr j) (Sum.inr i) : ℝ) ≤ ∑ i : Fin k, (k : ℝ) :=
    Finset.sum_le_sum fun i _ => by exact_mod_cast K_dist_rr ha j i
  have h2 : 0 ≤ ∑ i : Fin k, ((K a k).dist (Sum.inr j) (Sum.inr i) : ℝ) := by positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 ⊢
  push_cast
  constructor <;> nlinarith

lemma sum_tot {a k : ℕ} (ha : 0 < a) :
    (a : ℝ) * (a - 1 + k * (k + 1) / 2) + a * (k * (k + 1) / 2) ≤ ∑ v, tot (K a k) v ∧
    ∑ v, tot (K a k) v ≤ a * (a - 1 + k * (k + 1) / 2) + a * (k * (k + 1) / 2) + k ^ 3 := by
  rw [Fintype.sum_sum_type]
  simp only [tot_l ha]
  have h1 := Finset.sum_le_sum fun (j : Fin k) (_ : j ∈ Finset.univ) => (tot_r ha j).1
  have h2 := Finset.sum_le_sum fun (j : Fin k) (_ : j ∈ Finset.univ) => (tot_r ha j).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1 h2
  rw [← Finset.sum_add_distrib, sum_lev] at h1 h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2 ⊢
  constructor <;> nlinarith

lemma sum_inv {a k : ℕ} (ha : 0 < a) :
    (a : ℝ) * ((a : ℝ) - 1 + (k : ℝ) * ((k : ℝ) + 1) / 2)⁻¹ ≤ ∑ v, (tot (K a k) v)⁻¹ ∧
    ∑ v, (tot (K a k) v)⁻¹ ≤ a * ((a : ℝ) - 1 + (k : ℝ) * ((k : ℝ) + 1) / 2)⁻¹ + k * (a : ℝ)⁻¹ := by
  rw [Fintype.sum_sum_type]
  simp only [tot_l ha]
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : 0 ≤ ∑ j : Fin k, (tot (K a k) (Sum.inr j))⁻¹ :=
    Finset.sum_nonneg fun j _ => inv_nonneg.2 (by unfold tot; positivity)
  have h2 : ∑ j : Fin k, (tot (K a k) (Sum.inr j))⁻¹ ≤ ∑ j : Fin k, (a : ℝ)⁻¹ :=
    Finset.sum_le_sum fun j _ => by
      apply inv_anti₀ ha'
      refine le_trans ?_ (tot_r ha j).1
      have : (0 : ℝ) ≤ j.1 := by positivity
      nlinarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2 ⊢
  constructor <;> linarith

lemma lim (x : ℝ) (hx : 0 < x) :
    Tendsto (fun k : ℕ => meanDistance (K ⌈x * (k : ℝ) ^ 2⌉₊ k) * closeness (K ⌈x * (k : ℝ) ^ 2⌉₊ k))
      atTop (𝓝 ((x + 1) / (x + 1 / 2))) := by
  set a : ℕ → ℕ := fun k => ⌈x * (k : ℝ) ^ 2⌉₊ with ha
  have hk : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hk2 : Tendsto (fun k : ℕ => (k : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hk
  have hi : Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hk
  have hA : Tendsto (fun k : ℕ => (a k : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 x) :=
    (tendsto_nat_ceil_mul_div_atTop hx.le).comp hk2
  have hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k := fun k hk => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact Nat.ceil_pos.2 (by positivity)
  -- the common part
  have hT : Tendsto (fun k : ℕ => (a k : ℝ) / (k : ℝ) ^ 2 - (k : ℝ)⁻¹ ^ 2 + (1 + (k : ℝ)⁻¹) / 2)
      atTop (𝓝 (x + 1 / 2)) := by
    have := (hA.sub (hi.pow 2)).add ((hi.const_add 1).div_const 2)
    simpa using this
  have hs : Tendsto (fun k : ℕ => (1 + (k : ℝ)⁻¹) / 2) atTop (𝓝 (1 / 2)) := by
    simpa using (hi.const_add 1).div_const 2
  have hW : Tendsto (fun k : ℕ => (∑ v, tot (K (a k) k) v) / (k : ℝ) ^ 4) atTop
      (𝓝 (x * (x + 1 / 2) + x * (1 / 2))) := by
    have l1 := (hA.mul hT).add (hA.mul hs)
    have l2 := l1.add hi
    rw [add_zero] at l2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 l2 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have : (0 : ℝ) < k := by exact_mod_cast hk
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) (sum_tot (k := k) (hpos k hk)).1
      field_simp
      try ring
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have : (0 : ℝ) < k := by exact_mod_cast hk
      rw [div_le_iff₀ (by positivity)]
      refine le_trans (sum_tot (k := k) (hpos k hk)).2 (le_of_eq ?_)
      field_simp
      try ring
  have hI : Tendsto (fun k : ℕ => ∑ v, (tot (K (a k) k) v)⁻¹) atTop
      (𝓝 (x * (x + 1 / 2)⁻¹)) := by
    have l1 := hA.mul (hT.inv₀ (by positivity))
    have l2 := l1.add (hi.mul (hA.inv₀ hx.ne'))
    rw [zero_mul, add_zero] at l2
    have e : ∀ k : ℕ, 1 ≤ k → (a k : ℝ) * ((a k : ℝ) - 1 + (k : ℝ) * ((k : ℝ) + 1) / 2)⁻¹ =
        (a k : ℝ) / (k : ℝ) ^ 2 *
          ((a k : ℝ) / (k : ℝ) ^ 2 - (k : ℝ)⁻¹ ^ 2 + (1 + (k : ℝ)⁻¹) / 2)⁻¹ := by
      intro k hk
      have h0 : (0 : ℝ) < k := by exact_mod_cast hk
      have : (a k : ℝ) / (k : ℝ) ^ 2 - (k : ℝ)⁻¹ ^ 2 + (1 + (k : ℝ)⁻¹) / 2 =
        ((a k : ℝ) - 1 + (k : ℝ) * ((k : ℝ) + 1) / 2) / (k : ℝ) ^ 2 := by
          field_simp
          try ring
      rw [this, inv_div]
      field_simp
      try ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 l2 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      rw [← e k hk]
      exact (sum_inv (k := k) (hpos k hk)).1
    · filter_upwards [eventually_ge_atTop 1] with k hk
      rw [← e k hk]
      refine le_trans (sum_inv (k := k) (hpos k hk)).2 (le_of_eq ?_)
      have h0 : (0 : ℝ) < k := by exact_mod_cast hk
      have h1 : (0 : ℝ) < a k := by exact_mod_cast hpos k hk
      field_simp
      try ring
  have hN : Tendsto (fun k : ℕ => (a k : ℝ) / (k : ℝ) ^ 2 + (k : ℝ)⁻¹) atTop (𝓝 x) := by
    simpa using hA.add hi
  have := (hW.mul hI).div (hN.pow 2) (by positivity)
  have e : (x * (x + 1 / 2) + x * (1 / 2)) * (x * (x + 1 / 2)⁻¹) / x ^ 2 = (x + 1) / (x + 1 / 2) := by
    field_simp; ring
  rw [e] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have h0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := hpos k hk
  have h1' : (0 : ℝ) < a k := by exact_mod_cast h1
  change _ = meanDistance (K (a k) k) * closeness (K (a k) k)
  have hcard : 2 ≤ Fintype.card (Fin (a k) ⊕ Fin k) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  rw [prod_eq _ hcard]
  clear_value a
  simp only [Fintype.card_sum, Fintype.card_fin]
  push_cast
  have : (a k : ℝ) / (k : ℝ) ^ 2 + (k : ℝ)⁻¹ = (a k + k) / (k : ℝ) ^ 2 := by field_simp
  simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, this]
  field_simp
  try ring

end OMA.P_arxiv_2204_11283_c2

open OMA.S_arxiv_2204_11283_c2 OMA.P_arxiv_2204_11283_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2204_11283_c2.main := by
  refine ⟨?_, ?_⟩
  · rintro r ⟨V, _, G, h, hG, rfl⟩
    exact ⟨lower G h hG, upper G h hG⟩
  · have h1 : Set.Ioo (1 : ℝ) 2 ⊆ closure productValues := by
      rintro t ⟨ht1, ht2⟩
      have hx : 0 < (1 / (t - 1) - 1) / 2 := by
        have : 1 < 1 / (t - 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
        linarith
      have hl := lim _ hx
      have e : ((1 / (t - 1) - 1) / 2 + 1) / ((1 / (t - 1) - 1) / 2 + 1 / 2) = t := by
        have : t - 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [e] at hl
      refine mem_closure_of_tendsto hl ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have h0 : (0 : ℝ) < k := by exact_mod_cast hk
      have ha : 0 < ⌈(1 / (t - 1) - 1) / 2 * (k : ℝ) ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
      exact ⟨_, _, K _ k, by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        K_conn ha, rfl⟩
    have h2 := closure_minimal h1 isClosed_closure
    rw [closure_Ioo (by norm_num)] at h2
    exact Set.Ico_subset_Icc_self.trans h2
