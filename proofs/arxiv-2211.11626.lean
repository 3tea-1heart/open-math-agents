import OMAStatements.S_arxiv_2211_11626
import Mathlib

namespace OMA.W181
open OMA.S_arxiv_2211_11626 Module Submodule

lemma pair_rank {R M : Type*} [Field R] [AddCommGroup M] [Module R M] (a b : M) :
    LinearIndependent R ![a, b] ↔ finrank R (span R ({a, b} : Set M)) = 2 := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Matrix.range_cons_cons_empty]
  exact eq_comm

lemma dep {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {x y : M}
    (h : ¬ LinearIndependent K ![x, y]) (hx : x ≠ 0) : ∃ c : K, c • x = y :=
  not_forall_not.1 (mt (LinearIndependent.pair_iff' hx).2 h)

lemma coef {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {x y : M}
    (I : LinearIndependent K ![x, y]) (s t u : K)
    (D : ¬ LinearIndependent K ![x + s • y, t • x + u • y]) : u = t * s := by
  obtain ⟨a, ha⟩ := dep D fun h =>
    one_ne_zero (I.eq_zero_of_pair (s := 1) (t := s) (by simpa using h)).1
  have := I.eq_of_pair (s := a) (t := a * s) (s' := t) (t' := u) (by rw [← ha]; module)
  rw [← this.2, this.1]

lemma key {K : Type} [Field K] [Algebra F K] {g : (V × V) →ₗ[F] (Fin 4 → K)}
    (hg : ∀ U, sumIndependent U ↔ imageRank K g U = finrank F U) (p q : V × V)
    (hF : LinearIndependent F ![p, q]) :
    LinearIndependent K ![g p, g q] ↔
      2 ≤ Set.finrank E {p.1, q.1} + Set.finrank E {p.2, q.2} := by
  have hs : ∀ f : V × V →ₗ[F] V, summandRank ((span F {p, q}).map f) =
      Set.finrank E {f p, f q} := fun f => by
    rw [summandRank, map_span, Set.image_pair, span_span_of_tower, Set.finrank]
  rw [pair_rank] at hF
  have h2 := hg (span F {p, q})
  rw [imageRank, ← map_coe, map_span, Set.image_pair, span_span_of_tower, hF] at h2
  rw [pair_rank, ← h2]
  refine ⟨fun h => ?_, fun h W hW => ?_⟩
  · have := h _ le_rfl
    rwa [hs, hs, hF] at this
  rcases hW.eq_or_lt with rfl | hlt
  · rwa [hs, hs, hF]
  have := finrank_lt_finrank_of_lt hlt
  rcases eq_or_ne W ⊥ with rfl | hne
  · simp
  obtain ⟨w, hw, hw0⟩ := exists_mem_ne_zero_of_ne_bot hne
  have pos : ∀ f : V × V →ₗ[F] V, f w ≠ 0 → 1 ≤ summandRank (W.map f) := fun f h' =>
    one_le_finrank_iff.2 fun e => h' (span_eq_bot.1 e _ (mem_map_of_mem hw))
  by_cases h1 : w.1 = 0
  · have := pos (.snd F V V) fun h' => hw0 (Prod.ext h1 h')
    omega
  have := pos (.fst F V V) h1
  omega

lemma copy {K : Type} [Field K] [Algebra F K] {g : (V × V) →ₗ[F] (Fin 4 → K)}
    (hg : ∀ U, sumIndependent U ↔ imageRank K g U = finrank F U) {w : E} (hw : w * w = 1 + w)
    {a b : V} (hE : LinearIndependent E ![a, b]) (j : V →ₗ[F] V × V) (hj : Function.Injective j)
    (hr : ∀ u v : V, Set.finrank E {(j u).1, (j v).1} + Set.finrank E {(j u).2, (j v).2} =
      Set.finrank E {u, v}) :
    ∃ c : K, g (j (w • a)) = c • g (j a) ∧ c * c = 1 + c := by
  have D : ∀ u : V, ¬ LinearIndependent K ![g (j u), g (j (w • u))] := fun u h => by
    have := (key hg _ _ (.pair_iff.2 fun s t e =>
      (h.restrict_scalars' F).eq_zero_of_pair (by simpa using congrArg g e))).1 h
    rw [hr, Set.pair_comm, Set.finrank, span_insert_eq_span (smul_mem _ w (mem_span_singleton_self u))] at this
    simpa using this.trans (finrank_span_le_card _)
  have I : LinearIndependent K ![g (j a), g (j b)] :=
    (key hg _ _ (.pair_iff.2 fun s t e =>
      (hE.restrict_scalars' F).eq_zero_of_pair (hj (by simpa using e)))).2
      ((hr _ _).trans ((pair_rank _ _).1 hE)).ge
  obtain ⟨c, hc⟩ := dep (D a) (I.ne_zero 0)
  obtain ⟨d, hd⟩ := dep (D b) (I.ne_zero 1)
  have e := coef I 1 c d (by simpa only [one_smul, hc, hd, smul_add, map_add] using D (a + b))
  rw [e, mul_one] at hd
  exact ⟨c, hc.symm, (coef I c c (1 + c)
    (by simpa only [smul_add, smul_smul, hw, add_smul, one_smul, map_add, hc, hd] using D (a + w • b))).symm⟩

lemma exists_omega : ∃ w : E, w * w = 1 + w := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  rw [Nat.card_units, GaloisField.card 2 2 two_ne_zero] at hg
  have h := (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf g)).geom_sum_eq_zero
    (by simp [hg])
  norm_num [hg, Finset.sum_range_succ] at h
  exact ⟨g, by linear_combination h - (1 + (g : E)) * CharTwo.two_eq_zero (R := E)⟩

end OMA.W181

open OMA.S_arxiv_2211_11626 OMA.W181 Module Submodule LinearMap in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_11626.main := by
  intro K _ _ _ ⟨g, hg⟩
  obtain ⟨w, hw⟩ := exists_omega
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hw1 : w ≠ 1 := by rintro rfl; simp at hw
  have hE : LinearIndependent E ![((1 : E), (0 : E)), (0, 1)] :=
    .pair_iff.2 fun s t h => by simpa [Prod.ext_iff] using h
  obtain ⟨c, h1, hc⟩ := copy hg hw hE (inl F V V) inl_injective
    (fun _ _ => by simp; simp [Set.finrank])
  obtain ⟨c', h2, hc'⟩ := copy hg hw hE (inr F V V) inr_injective
    (fun _ _ => by simp; simp [Set.finrank])
  obtain ⟨t, ht⟩ : ∃ t : E, g (inr F V V (t • (1, 0))) = c • g (inr F V V (1, 0)) := by
    rcases mul_eq_zero.1 (show (c - c') * (c + c' - 1) = 0 by linear_combination hc - hc') with h | h
    · exact ⟨w, sub_eq_zero.1 h ▸ h2⟩
    refine ⟨1 - w, ?_⟩
    rw [sub_smul, one_smul, map_sub, map_sub, h2, show c = 1 - c' by linear_combination h,
      sub_smul, one_smul]
  have pos : ∀ v : V, 1 ≤ Set.finrank E {(1, 0), v} := fun v =>
    one_le_finrank_iff.2 fun h => by simpa using span_eq_bot.1 h (1, 0) (.inl rfl)
  have J := (key hg (inl F V V (1, 0) + inr F V V (1, 0))
      (inl F V V (w • (1, 0)) + inr F V V (t • (1, 0)))
    ((LinearIndependent.pair_iff' (by simp [Prod.ext_iff])).2 fun z => by
      obtain rfl | rfl : z = 0 ∨ z = 1 := by revert z; decide
      all_goals simp [Prod.ext_iff, hw0.symm, hw1.symm])).2
    (by simp; exact add_le_add (pos _) (pos _))
  exact (LinearIndependent.pair_iff' (J.ne_zero 0)).1 J c
    (by simp only [Matrix.cons_val_zero, map_add, smul_add, h1, ht])
