import OMAStatements.S_mo_324822_c2

namespace OMA.P_mo_324822_c2

open Finset

/-- The alternating sum over the subsets of `s` of `(C + ∑ e ∈ T, B e) ^ i` is zero for `i < #s`. -/
lemma alt_pow {R ι : Type*} [Ring R] [DecidableEq ι] (B : ι → R) :
    ∀ (i : ℕ) (s : Finset ι) (C : R), i < #s →
      ∑ T ∈ s.powerset, (-1 : R) ^ #T * (C + ∑ e ∈ T, B e) ^ i = 0 := by
  intro i
  induction i with
  | zero =>
    intro s C hs
    have h := Finset.sum_powerset_neg_one_pow_card_of_nonempty (Finset.card_pos.1 hs)
    have h2 : ((∑ T ∈ s.powerset, (-1 : ℤ) ^ #T : ℤ) : R) = 0 := by rw [h]; simp
    simpa using h2
  | succ i ih =>
    intro s C hs
    have h1 : ∀ T ∈ s.powerset, (-1 : R) ^ #T * (C + ∑ e ∈ T, B e) ^ (i + 1) =
        (-1 : R) ^ #T * (C + ∑ e ∈ T, B e) ^ i * C +
          ∑ e ∈ s, if e ∈ T then (-1 : R) ^ #T * (C + ∑ e ∈ T, B e) ^ i * B e else 0 := by
      intro T hT
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 (Finset.mem_powerset.1 hT), ← Finset.mul_sum, ← mul_add,
        pow_succ, mul_assoc]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, ih s C (by omega),
      zero_mul, zero_add, Finset.sum_comm]
    refine Finset.sum_eq_zero fun e he => ?_
    obtain ⟨t, het, rfl⟩ : ∃ t, e ∉ t ∧ insert e t = s :=
      ⟨s.erase e, by simp, Finset.insert_erase he⟩
    rw [Finset.card_insert_of_notMem het] at hs
    rw [Finset.sum_powerset_insert het]
    have h2 : ∑ T ∈ t.powerset, (if e ∈ T then
        (-1 : R) ^ #T * (C + ∑ e ∈ T, B e) ^ i * B e else 0) = 0 :=
      Finset.sum_eq_zero fun T hT => if_neg fun h => het (Finset.mem_powerset.1 hT h)
    have h3 : ∀ T ∈ t.powerset, (if e ∈ insert e T then
        (-1 : R) ^ #(insert e T) * (C + ∑ e ∈ insert e T, B e) ^ i * B e else 0) =
        -((-1 : R) ^ #T * ((C + B e) + ∑ e ∈ T, B e) ^ i * B e) := by
      intro T hT
      have heT : e ∉ T := fun h => het (Finset.mem_powerset.1 hT h)
      rw [if_pos (Finset.mem_insert_self e T), Finset.card_insert_of_notMem heT,
        Finset.sum_insert heT, pow_succ, ← add_assoc]
      simp
    rw [h2, zero_add, Finset.sum_congr rfl h3, Finset.sum_neg_distrib, ← Finset.sum_mul,
      ih t (C + B e) (by omega), zero_mul, neg_zero]

/-- The graph on `Fin d` with edge set `T`. -/
abbrev gr {d : ℕ} (T : Finset (Sym2 (Fin d))) : SimpleGraph (Fin d) :=
  SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin d)))

/-- The adjacency matrix of one edge. -/
def B {d : ℕ} (e : Sym2 (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun u v => if s(u, v) = e ∧ u ≠ v then 1 else 0

lemma adj_eq {d : ℕ} (T : Finset (Sym2 (Fin d))) [DecidableRel (gr T).Adj] :
    (gr T).adjMatrix ℝ = 0 + ∑ e ∈ T, B e := by
  ext u v
  rw [zero_add, Matrix.sum_apply]
  by_cases h : u = v
  · simp [B, h]
  · simp [B, h, SimpleGraph.adjMatrix_apply]

/-- The six edges of the complete graph on the first four vertices. -/
def E {d : ℕ} (hd : 4 ≤ d) : Finset (Sym2 (Fin d)) :=
  (⊤ : SimpleGraph (Fin 4)).edgeFinset.image (Sym2.map (Fin.castLE hd))

lemma card_K4 : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; rfl

lemma card_E {d : ℕ} (hd : 4 ≤ d) : #(E hd) = 6 := by
  rw [E, Finset.card_image_of_injective _ (Sym2.map.injective (Fin.castLE_injective hd)), card_K4]

lemma count_full {d : ℕ} (hd : 4 ≤ d) :
    (gr (E hd)).copyCount (⊤ : SimpleGraph (Fin 4)) ≠ 0 := by
  rw [← Nat.pos_iff_ne_zero, SimpleGraph.copyCount_pos]
  refine ⟨⟨⟨Fin.castLE hd, ?_⟩, Fin.castLE_injective hd⟩⟩
  intro a b hab
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_, fun h => hab.ne (Fin.castLE_injective hd h)⟩
  simp only [E, Finset.coe_image]
  exact ⟨s(a, b), by simpa using hab, by simp⟩

lemma count_part {d : ℕ} (T : Finset (Sym2 (Fin d))) (hT : #T < 6) :
    (gr T).copyCount (⊤ : SimpleGraph (Fin 4)) = 0 := by
  rw [SimpleGraph.copyCount_eq_zero]
  rintro ⟨f⟩
  have h : (⊤ : SimpleGraph (Fin 4)).edgeFinset.image (Sym2.map f) ⊆ T := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
    induction x with
    | h a b =>
      have := f.toHom.map_adj (show (⊤ : SimpleGraph (Fin 4)).Adj a b by simpa using hx)
      rw [SimpleGraph.fromEdgeSet_adj] at this
      simpa using this.1
  have h2 := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ (Sym2.map.injective (f := (f : Fin 4 → Fin d)) f.injective),
    card_K4] at h2
  omega

/-- For every `d ≥ 4` the number of `K₄` has no representation with the powers `1, 2, 3, 4`. -/
theorem no_rep {d : ℕ} (hd : 4 ≤ d) : ¬ ∃ Θ : ℕ → Matrix (Fin d) (Fin d) ℝ,
    ∀ (G : SimpleGraph (Fin d)) [DecidableRel G.Adj],
      (G.copyCount (⊤ : SimpleGraph (Fin 4)) : ℝ) =
        ∑ i ∈ Finset.Icc 1 4, ∑ u : Fin d, ∑ v : Fin d, Θ i u v * (G.adjMatrix ℝ ^ i) u v := by
  classical
  rintro ⟨Θ, h⟩
  have hL : ∑ T ∈ (E hd).powerset,
      (-1 : ℝ) ^ #T * ((gr T).copyCount (⊤ : SimpleGraph (Fin 4)) : ℝ) =
      ((gr (E hd)).copyCount (⊤ : SimpleGraph (Fin 4)) : ℝ) := by
    rw [Finset.sum_eq_single_of_mem (E hd) (Finset.mem_powerset_self _)]
    · rw [card_E]; norm_num
    · intro T hT hne
      have := Finset.card_lt_card ((Finset.mem_powerset.1 hT).ssubset_of_ne hne)
      rw [card_E] at this
      rw [count_part T this]; simp
  have hR : ∀ i ∈ Finset.Icc 1 4, ∀ u v : Fin d,
      ∑ T ∈ (E hd).powerset, (-1 : ℝ) ^ #T * ((gr T).adjMatrix ℝ ^ i) u v = 0 := by
    intro i hi u v
    have h1 := alt_pow (B (d := d)) i (E hd) 0
      (by rw [card_E]; have := (Finset.mem_Icc.1 hi).2; omega)
    have h2 := congrFun (congrFun h1 u) v
    rw [Matrix.sum_apply] at h2
    rw [← Matrix.zero_apply (α := ℝ) u v, ← h2]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← adj_eq T]
    rcases neg_one_pow_eq_or (Matrix (Fin d) (Fin d) ℝ) #T with h3 | h3 <;>
      rcases Nat.even_or_odd #T with h4 | h4 <;> simp [h4.neg_one_pow]
  apply count_full hd
  have h0 : ((gr (E hd)).copyCount (⊤ : SimpleGraph (Fin 4)) : ℝ) = 0 := by
    rw [← hL]
    simp_rw [h, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ => ?_
    have h5 := congrArg (Θ i u v * ·) (hR i hi u v)
    simp only [mul_zero, Finset.mul_sum] at h5
    rw [← h5]
    exact Finset.sum_congr rfl fun T _ => by ring
  exact_mod_cast h0

end OMA.P_mo_324822_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324822_c2.main) := by
  intro h
  exact OMA.P_mo_324822_c2.no_rep (le_refl 4)
    (h 4 (by norm_num) ⊤ SimpleGraph.connected_top 4)
