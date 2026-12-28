import OMAReductions.R_Erdos87_erdos_87_parts_i_R5
import Mathlib

-- Reduction Erdos87.erdos_87.parts.i.R5.H1.R1 of step Erdos87.erdos_87.parts.i.R5.H1
-- Credit: @kumagi
-- Ramsey finiteness and monotonicity below are due to @rickmanelius.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos87.erdos_87.parts.i.R1.lean#L53-L150

/-!
# Mixed neighborhoods and the clique-rich case of Erdős 87(i)

An eventual factor seven bound on consecutive diagonal Ramsey numbers suffices
because seven is below exp(2). In any counterexample to that bound we prove
that one color has maximum degree below 5R(j)/4. The two remaining forcing
problems distinguish whether a neighborhood in that color has size R(j) or more.
-/

namespace OMA.R_Erdos87_erdos_87_parts_i_R5_H1_R1

open Filter SimpleGraph Finset
open scoped Classical

/-- Ramsey's theorem in the Erdős–Szekeres form, for a set `S` of vertices: if
`C(s + t, s) ≤ |S|`, then `S` contains an `s`-clique of `C` or a `t`-clique of `Cᶜ`. -/
lemma ramsey_finset {V : Type*} [DecidableEq V] (C : SimpleGraph V) [DecidableRel C.Adj] :
    ∀ s t : ℕ, ∀ S : Finset V, (s + t).choose s ≤ S.card →
      (∃ K ⊆ S, C.IsNClique s K) ∨ (∃ K ⊆ S, Cᶜ.IsNClique t K) := by
  intro s
  induction s with
  | zero =>
    intro t S _
    exact Or.inl ⟨∅, empty_subset _, by simp⟩
  | succ s ihs =>
    intro t
    induction t with
    | zero =>
      intro S _
      exact Or.inr ⟨∅, empty_subset _, by simp⟩
    | succ t iht =>
      intro S hS
      have hpos : 0 < S.card := by
        have : 0 < (s + 1 + (t + 1)).choose (s + 1) := Nat.choose_pos (by omega)
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      set N := (S.erase v).filter (fun w => C.Adj v w) with hN
      set M := (S.erase v).filter (fun w => ¬ C.Adj v w) with hM
      have hNM : N.card + M.card = S.card - 1 := by
        rw [hN, hM, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
      have hpascal : (s + 1 + (t + 1)).choose (s + 1)
          = (s + (t + 1)).choose s + (s + 1 + t).choose (s + 1) := by
        rw [show s + 1 + (t + 1) = (s + (t + 1)) + 1 by omega, Nat.choose_succ_succ,
          show s + (t + 1) = s + 1 + t by omega]
      have hNsub : N ⊆ S := fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
      have hMsub : M ⊆ S := fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
      by_cases hNbig : (s + (t + 1)).choose s ≤ N.card
      · rcases ihs (t + 1) N hNbig with ⟨K, hKN, hK⟩ | ⟨K, hKN, hK⟩
        · left
          refine ⟨insert v K, ?_, ?_⟩
          · intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hv
            · exact hNsub (hKN hw)
          · exact hK.insert (fun b hb => (Finset.mem_filter.mp (hKN hb)).2)
        · exact Or.inr ⟨K, hKN.trans hNsub, hK⟩
      · have hMbig : (s + 1 + t).choose (s + 1) ≤ M.card := by omega
        rcases iht M hMbig with ⟨K, hKM, hK⟩ | ⟨K, hKM, hK⟩
        · exact Or.inl ⟨K, hKM.trans hMsub, hK⟩
        · right
          refine ⟨insert v K, ?_, ?_⟩
          · intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hv
            · exact hMsub (hKM hw)
          · refine hK.insert (fun b hb => ?_)
            have hbM := Finset.mem_filter.mp (hKM hb)
            rw [SimpleGraph.compl_adj]
            exact ⟨fun h => (Finset.mem_erase.mp hbM.1).1 h.symm, hbM.2⟩

/-- Every graph on `m` vertices is contained in `K_m`. -/
lemma isContained_completeGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ⊑ completeGraph (Fin (Fintype.card V)) :=
  ⟨⟨⟨Fintype.equivFin V, fun {_ _} h => by
      simpa [completeGraph] using (Fintype.equivFin V).injective.ne (G.ne_of_adj h)⟩,
    (Fintype.equivFin V).injective⟩⟩

/-- Ramsey's theorem for a finite graph `G`: some `n` forces `G` in `C` or in `Cᶜ` for every graph
`C` on `n` vertices, so `R(G)` is a genuine minimum. -/
lemma ramsey_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    {n : ℕ | ∀ C : SimpleGraph (Fin n), G ⊑ C ∨ G ⊑ Cᶜ}.Nonempty := by
  classical
  refine ⟨(Fintype.card V + Fintype.card V).choose (Fintype.card V), fun C => ?_⟩
  have hK := isContained_completeGraph G
  rcases ramsey_finset C (Fintype.card V) (Fintype.card V) Finset.univ (by simp) with
    ⟨K, -, hKc⟩ | ⟨K, -, hKc⟩
  · left
    exact hK.trans ((not_cliqueFree_iff_top_isContained _).mp (fun h => h K hKc))
  · right
    exact hK.trans ((not_cliqueFree_iff_top_isContained _).mp (fun h => h K hKc))

/-- Monotonicity: `R(H) ≤ R(G)` when `H` is contained in `G`. -/
lemma graphRamsey_mono {W V : Type*} [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} (hHG : H ⊑ G) : graphRamsey H H ≤ graphRamsey G G := by
  unfold graphRamsey
  apply Nat.sInf_le
  intro C
  rcases Nat.sInf_mem (ramsey_nonempty G) C with h | h
  · exact Or.inl (hHG.trans h)
  · exact Or.inr (hHG.trans h)

/-- `R(G) ≥ |V(G)|`: a copy of `G` needs `|V(G)|` vertices. -/
lemma card_le_graphRamsey {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ graphRamsey G G := by
  unfold graphRamsey
  refine le_csInf (ramsey_nonempty G) (fun n hn => ?_)
  rcases hn ⊥ with h | h
  · obtain ⟨f⟩ := h
    simpa using Fintype.card_le_of_injective _ f.injective
  · obtain ⟨f⟩ := h
    simpa using Fintype.card_le_of_injective _ f.injective


lemma extend_clique {n j : ℕ} (C : SimpleGraph (Fin n)) (x : Fin n) (f : Fin j ↪ Fin n)
    (hx : ∀ i, C.Adj x (f i)) (hc : ∀ i k, i ≠ k → C.Adj (f i) (f k)) :
    completeGraph (Fin (j+1)) ⊑ C := by
  have h : C.IsNClique j (univ.map f) := by
    refine ⟨?_, by simp⟩
    intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := mem_map.mp ha
    obtain ⟨k, _, rfl⟩ := mem_map.mp hb
    exact hc i k (fun e => hab (congrArg f e))
  apply (not_cliqueFree_iff_top_isContained _).mp
  intro hfree
  refine hfree (insert x _) (h.insert ?_)
  intro b hb
  obtain ⟨i, _, rfl⟩ := mem_map.mp hb
  exact hx i

/-- A monochromatic j-clique in a mixed neighborhood extends at one endpoint. -/
lemma mixed_lt {n j : ℕ} (C : SimpleGraph (Fin n))
    (ha : ¬ completeGraph (Fin (j+1)) ⊑ C) (hb : ¬ completeGraph (Fin (j+1)) ⊑ Cᶜ)
    (x y : Fin n) :
    #((univ.filter (C.Adj x)) ∩ (univ.filter (Cᶜ.Adj y))) < diagonalRamsey j := by
  let S := (univ.filter (C.Adj x)) ∩ (univ.filter (Cᶜ.Adj y))
  by_contra! h
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (diagonalRamsey j)) (β := ↥S) (by rw [Fintype.card_fin, Fintype.card_coe]; exact h)
  let e : Fin (diagonalRamsey j) ↪ Fin n := g.trans (Function.Embedding.subtype _)
  have he (i) : C.Adj x (e i) ∧ Cᶜ.Adj y (e i) := by
    have hs : e i ∈ S := (g i).property
    simpa [S] using hs
  rcases Nat.sInf_mem (ramsey_nonempty (completeGraph (Fin j))) (C.comap e) with hf | hf
  · obtain ⟨f⟩ := hf
    apply ha
    refine extend_clique C x (f.toEmbedding.trans e) (fun i => (he (f i)).1) ?_
    intro i k hik
    exact f.toHom.map_adj ((top_adj i k).mpr hik)
  · obtain ⟨f⟩ := hf
    apply hb
    refine extend_clique Cᶜ y (f.toEmbedding.trans e) (fun i => (he (f i)).2) ?_
    intro i k hik
    have ht := (compl_adj _ _ _).mp (f.toHom.map_adj ((top_adj i k).mpr hik))
    exact (compl_adj _ _ _).mpr ⟨e.injective.ne ht.1, ht.2⟩

lemma narrow {r D : ℕ} (hr : 0 < r) (hD : 2*D ≤ 9*r)
    (h : D*(7*r) + 7*r ≤ D*(D+1) + 7*r*r) : 4*D < 5*r := by
  by_contra! hlow
  zify at hr hD h hlow
  have hp : 0 ≤ (4*(D : ℤ)-5*r)*(23*r-4*D) := mul_nonneg (by omega) (by omega)
  have hpos : 0 < (r : ℤ)*r := by positivity
  have hd : (D : ℤ) ≤ 7*r := by omega
  nlinarith only [hpos, hd, hp, h]

lemma sparse {r : ℕ} (hr : 0 < r) (C : SimpleGraph (Fin (7*r)))
    (hm : ∀ x y, #((univ.filter (C.Adj x)) ∩ (univ.filter (Cᶜ.Adj y))) < r)
    (y : Fin (7*r)) (hy : #(univ.filter (C.Adj y)) ≤ #(univ.filter (Cᶜ.Adj y))) :
    ∀ w, 4 * #(univ.filter (C.Adj w)) < 5*r := by
  let red := fun z => univ.filter (C.Adj z)
  let blue := fun z => univ.filter (Cᶜ.Adj z)
  have part (z) : #(red z) + #(blue z) + 1 = 7*r := by
    have hu : red z ∪ blue z = univ.erase z := by
      ext w
      simp only [red, blue, mem_union, mem_filter, mem_univ, true_and, compl_adj, mem_erase,
        and_true]
      exact ⟨fun h => h.elim (fun a => a.ne.symm) (fun a => a.1.symm),
        fun h => or_iff_not_imp_left.mpr (fun hn => ⟨h.symm, hn⟩)⟩
    have hd : Disjoint (red z) (blue z) := by
      apply Finset.disjoint_left.mpr
      intro w ha hb
      exact ((compl_adj _ _ _).mp (mem_filter.mp hb).2).2 (mem_filter.mp ha).2
    rw [← card_union_of_disjoint hd, hu, card_erase_of_mem (mem_univ z), card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨x, _, hx⟩ := exists_max_image univ (fun z => #(red z)) ⟨y, mem_univ y⟩
  let D := #(red x)
  have hD : 2*D ≤ 9*r := by
    have sub : red x ⊆ insert y (red y ∪ (red x ∩ blue y)) := by
      intro z hz
      by_cases h : z = y
      · exact mem_insert.mpr (.inl h)
      apply mem_insert.mpr
      right
      by_cases ha : C.Adj y z
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ha⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨hz,
        mem_filter.mpr ⟨mem_univ _, (compl_adj _ _ _).mpr ⟨Ne.symm h, ha⟩⟩⟩)
    have step : D ≤ #(red y) + #(red x ∩ blue y) + 1 :=
      (card_le_card sub).trans ((card_insert_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
    have hxy : #(red x ∩ blue y) < r := hm x y
    change #(red y) ≤ #(blue y) at hy
    have := part y
    omega
  have count : ∑ z ∈ red x, #(blue z) = ∑ t, #(red x ∩ blue t) := by
    have eq (t) : red x ∩ blue t = (red x).filter (fun z => Cᶜ.Adj z t) := by
      ext z
      simp only [mem_inter, mem_filter, blue, mem_univ, true_and, Cᶜ.adj_comm t z]
    simp only [eq, blue, card_filter]
    rw [sum_comm]
  have bnd : (∑ t, #(red x ∩ blue t)) + 7*r ≤ 7*r*r := by
    have ht : ∑ t, (#(red x ∩ blue t) + 1) ≤ ∑ _t : Fin (7*r), r :=
      sum_le_sum (fun t _ => hm x t)
    simpa only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] using ht
  have low : D*(7*r) ≤ D*(D+1) + ∑ z ∈ red x, #(blue z) := by
    have ht : ∑ _z ∈ red x, 7*r ≤ ∑ z ∈ red x, (D+1 + #(blue z)) := by
      refine sum_le_sum fun z _ => ?_
      have hz : #(red z) ≤ D := hx z (mem_univ z)
      have := part z
      omega
    rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at ht
    exact ht
  rw [count] at low
  intro w
  have hw : #(red w) ≤ D := hx w (mem_univ w)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 hw) (narrow hr hD (by omega))

lemma growth {J : ℕ} (h : ∀ j ≥ J, diagonalRamsey (j+1) ≤ 7 * diagonalRamsey j)
    (m : ℕ) (hm : J ≤ m) (k : ℕ) :
    diagonalRamsey k ≤ 7^(k-m) * diagonalRamsey m := by
  by_cases hkm : k ≤ m
  · rw [Nat.sub_eq_zero_of_le hkm, pow_zero, one_mul]
    apply graphRamsey_mono
    exact ⟨⟨⟨Fin.castLEEmb hkm, fun {i j} hij =>
      (top_adj _ _).mpr ((Fin.castLEEmb hkm).injective.ne ((top_adj i j).mp hij))⟩,
      (Fin.castLEEmb hkm).injective⟩⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hkm)
    clear hkm
    rw [Nat.add_sub_cancel_left]
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc, pow_succ', mul_assoc]
      exact (h _ (by omega)).trans (Nat.mul_le_mul_left _ ih)

lemma slack {ε : ℝ} (he : 0 < ε) (he' : ε < 1) {k m : ℕ} (hk : 0 < k)
    (hm : (1 - ε/2) * (k : ℝ) ≤ m) :
    (1-ε)^k * (7 : ℝ)^(k-m) < 1 := by
  have h7 : (7 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hpow : (1-ε)^k < (Real.exp (-ε))^k :=
    pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (show -ε ≠ 0 by linarith)])
      (by linarith) hk.ne'
  have hs : (k : ℝ)*(-ε) + ((k-m : ℕ) : ℝ)*2 ≤ 0 := by
    rcases le_total m k with h | h
    · rw [Nat.cast_sub h]
      linarith
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) he.le]
  calc
    _ < Real.exp (-ε)^k * (Real.exp 2)^(k-m) :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hpow
        (pow_le_pow_left₀ (by norm_num) h7 _) (by positivity) (by positivity)
    _ ≤ 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
      exact hs

/-- Maximum red degree below the diagonal threshold. -/
def H1 : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ C : SimpleGraph (Fin (7 * diagonalRamsey j)),
    (∀ x, #(univ.filter (C.Adj x)) < diagonalRamsey j) →
    completeGraph (Fin (j+1)) ⊑ C ∨ completeGraph (Fin (j+1)) ⊑ Cᶜ

/-- A red neighborhood reaches the diagonal threshold, but all are below 5/4 of
it. Every mixed neighborhood is subcritical, even at a maximum degree vertex. -/
def H2 : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ C : SimpleGraph (Fin (7 * diagonalRamsey j)),
    (∃ x, diagonalRamsey j ≤ #(univ.filter (C.Adj x))) →
    (∀ x, 4 * #(univ.filter (C.Adj x)) < 5 * diagonalRamsey j) →
    (∀ x y, #((univ.filter (C.Adj x)) ∩ (univ.filter (Cᶜ.Adj y))) < diagonalRamsey j) →
    completeGraph (Fin (j+1)) ⊑ C ∨ completeGraph (Fin (j+1)) ⊑ Cᶜ

theorem main : H1 → H2 → OMA.R_Erdos87_erdos_87_parts_i_R5.H1 := by
  intro h1 h2 ε he he'
  have recBound : ∀ᶠ j : ℕ in atTop, diagonalRamsey (j+1) ≤ 7 * diagonalRamsey j := by
    filter_upwards [h1, h2, eventually_ge_atTop 1] with j hj1 hj2 hj
    have hr : 0 < diagonalRamsey j := by
      have h := card_le_graphRamsey (completeGraph (Fin j))
      rw [Fintype.card_fin] at h
      exact lt_of_lt_of_le hj h
    let y : Fin (7 * diagonalRamsey j) := ⟨0, by positivity⟩
    have orient (C : SimpleGraph (Fin (7 * diagonalRamsey j)))
        (hy : #(univ.filter (C.Adj y)) ≤ #(univ.filter (Cᶜ.Adj y))) :
        completeGraph (Fin (j+1)) ⊑ C ∨ completeGraph (Fin (j+1)) ⊑ Cᶜ := by
      by_contra hn
      have h := not_or.mp hn
      have hm := mixed_lt C h.1 h.2
      by_cases ha : ∀ x, #(univ.filter (C.Adj x)) < diagonalRamsey j
      · exact (hj1 C ha).elim h.1 h.2
      push Not at ha
      exact (hj2 C ha (sparse hr C hm y hy) hm).elim h.1 h.2
    apply Nat.sInf_le
    intro C
    rcases le_total #(univ.filter (C.Adj y)) #(univ.filter (Cᶜ.Adj y)) with hl | hl
    · exact orient C hl
    · have hc := orient Cᶜ (by
        refine le_trans (card_le_card ?_) (hl.trans (card_le_card ?_))
        all_goals
          intro z hz
          simp only [mem_filter, compl_compl] at hz ⊢
          exact hz)
      rw [compl_compl] at hc
      exact hc.symm
  obtain ⟨J, hJ⟩ := eventually_atTop.1 recBound
  filter_upwards [eventually_ge_atTop (2*J+1)] with k hk V _ G _ hK
  obtain ⟨m, hG, hm⟩ := hK
  have hk' : 0 < k := by omega
  have hm' : J < m := by
    have hkr : (2 : ℝ)*J+1 ≤ k := by exact_mod_cast hk
    have hpos : (0 : ℝ) < k := by exact_mod_cast hk'
    have : (J : ℝ) < m := by nlinarith
    exact_mod_cast this
  have hR : (0 : ℝ) < diagonalRamsey m := by
    have h := card_le_graphRamsey (completeGraph (Fin m))
    rw [Fintype.card_fin] at h
    have : 0 < diagonalRamsey m := lt_of_lt_of_le (by omega : 0 < m) h
    exact_mod_cast this
  have hg : (diagonalRamsey k : ℝ) ≤ (7 : ℝ)^(k-m) * diagonalRamsey m := by
    exact_mod_cast growth hJ m hm'.le k
  show (1-ε)^k * (diagonalRamsey k : ℝ) < (diagonalGraphRamsey G : ℝ)
  calc
    _ ≤ (1-ε)^k * ((7 : ℝ)^(k-m) * diagonalRamsey m) :=
      mul_le_mul_of_nonneg_left hg (pow_nonneg (by linarith) _)
    _ < (diagonalRamsey m : ℝ) := by
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left hR (slack he he' hk' hm)
    _ ≤ (diagonalGraphRamsey G : ℝ) := by exact_mod_cast graphRamsey_mono hG

end OMA.R_Erdos87_erdos_87_parts_i_R5_H1_R1
