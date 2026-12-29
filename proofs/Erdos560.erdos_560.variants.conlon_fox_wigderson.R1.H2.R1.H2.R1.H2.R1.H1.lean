import OMAReductions.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @longvvy

open SimpleGraph in
private theorem split {n m : ℕ} (hn : 2 ≤ n) {A B X Y : SimpleGraph (Fin m)} (hX : X ≤ A)
    (hY : Y ≤ B) (hsub : (A.support ∩ B.support).Subsingleton)
    (h : completeBipartiteGraph (Fin n) (Fin n) ⊑ X ⊔ Y) :
    completeBipartiteGraph (Fin n) (Fin n) ⊑ X ∨ completeBipartiteGraph (Fin n) (Fin n) ⊑ Y := by
  simp only [completeBipartiteGraph_isContained_iff, Fintype.card_fin] at h ⊢
  obtain ⟨L, R, hL, hR, K⟩ := h
  have pick (T : Finset (Fin m)) (hT : T.card = n) : ∃ v ∈ T, v ∉ A.support ∩ B.support := by
    by_contra! H
    have := Finset.card_le_one.2 fun a ha b hb => hsub (H a ha) (H b hb)
    omega
  obtain ⟨u, hu, hu'⟩ := pick L hL
  obtain ⟨w, hw, hw'⟩ := pick R hR
  have key (X Y : SimpleGraph (Fin m))
      (h : ∀ v w u, X.Adj v w → Y.Adj v u → v ∈ A.support ∩ B.support)
      (K : (X ⊔ Y).IsCompleteBetween L R) (h0 : X.Adj u w) : X.IsCompleteBetween L R := by
    intro a ha b hb
    have p : X.Adj a w := (K ha hw).resolve_right fun y => hw' (h _ _ _ h0.symm y.symm)
    have q : X.Adj u b := (K hu hb).resolve_right fun y => hu' (h _ _ _ h0 y)
    exact (K ha hb).resolve_right fun y => y.ne (hsub (h _ _ _ p y) (h _ _ _ q.symm y.symm))
  have hS v w u (a : X.Adj v w) (b : Y.Adj v u) : v ∈ A.support ∩ B.support :=
    ⟨⟨_, hX a⟩, _, hY b⟩
  exact (K hu hw).imp (fun h0 => ⟨L, R, hL, hR, key X Y hS K h0⟩)
    fun h0 => ⟨L, R, hL, hR, key Y X (fun v w u a b => hS v u w b a) (sup_comm X Y ▸ K) h0⟩

theorem OMA.solution :
    OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn m A B _ hsub ⟨RA, hA, hA₁, hA₂⟩ ⟨RB, hB, hB₁, hB₂⟩
  exact ⟨RA ⊔ RB, sup_le_sup hA hB, fun h => (split hn hA hB hsub h).elim hA₁ hB₁,
    fun h => (split hn sdiff_le sdiff_le hsub (h.mono_right (sup_sdiff.trans_le
      (sup_le_sup (sdiff_le_sdiff_left le_sup_left)
        (sdiff_le_sdiff_left le_sup_right))))).elim hA₂ hB₂⟩
