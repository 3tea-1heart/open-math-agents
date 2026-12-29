import OMAReductions.R_arxiv_2503_20550_R1

/-!
Proof of H1 (Ore boards special case for arXiv:2503.20550).
Credit: @bigdegenenergy
-/

namespace OMA.Proof_arxiv_2503_20550_R1_H1

open Equiv SimpleGraph

variable {N n : ℕ} {G : SimpleGraph (Fin N)}

private def moveGraph (G : SimpleGraph (Fin N)) (n : ℕ) : SimpleGraph (Fin n ↪ Fin N) :=
  fromRel fun f g => ∃ p, G.Adj (f p) (g p) ∧ ∀ q ≠ p, f q = g q

private lemma blank (hn : n + 2 ≤ N) (f : Fin n ↪ Fin N) (b : Fin N) :
    ∃ c ∉ Set.range f, c ≠ b := by
  have : 1 < (Finset.univ.map f)ᶜ.card := by simp [Finset.card_compl]; omega
  simpa using Finset.exists_mem_ne this b

private lemma ore (hOre : ∀ u v : Fin N, u ≠ v → ¬ G.Adj u v →
      N ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    {u v : Fin N} (huv : u ≠ v) (h : ¬ G.Adj u v) : 1 < (G.commonNeighbors u v).ncard := by
  have := Set.ncard_le_ncard (show G.neighborSet u ∪ G.neighborSet v ⊆ {u, v}ᶜ by
    rintro x (hx | hx) (rfl | rfl) <;> simp_all [G.adj_comm])
  rw [Set.ncard_compl, Set.ncard_pair huv, Nat.card_fin] at this
  have := Set.ncard_inter_add_ncard_union (G.neighborSet u) (G.neighborSet v)
  have := hOre u v huv h
  unfold commonNeighbors
  omega

private lemma fixed (g : Fin n ↪ Fin N) {x y : Fin N} (hx : x ∉ Set.range g)
    (hy : y ∉ Set.range g) : swap x y • g = g :=
  DFunLike.ext _ _ fun q => swap_apply_of_ne_of_ne (fun e => hx ⟨q, e⟩) fun e => hy ⟨q, e⟩

private lemma free (g : Fin n ↪ Fin N) {x y z : Fin N} (h : swap x y z ∉ Set.range g) :
    z ∉ Set.range (swap x y • g) := fun ⟨q, hq⟩ =>
  h ⟨q, by rw [← hq]; exact (swap_apply_self _ _ _).symm⟩

private lemma step (g : Fin n ↪ Fin N) {x y : Fin N} (h : G.Adj x y) (hy : y ∉ Set.range g) :
    (moveGraph G n).edist g (swap x y • g) ≤ 1 := by
  rw [edist_le_one_iff_adj_or_eq]
  by_cases hx : x ∈ Set.range g
  · obtain ⟨p, rfl⟩ := hx
    refine .inl ⟨fun e => hy ⟨p, by simpa using DFunLike.congr_fun e p⟩,
      .inl ⟨p, by simpa, fun q hq =>
        (swap_apply_of_ne_of_ne (g.injective.ne hq) fun e => hy ⟨q, e⟩).symm⟩⟩
  · exact .inr (fixed g hx hy).symm

private lemma two (g : Fin n ↪ Fin N) {u w b : Fin N} (h₁ : G.Adj u w) (h₂ : G.Adj w b)
    (hw : w ∉ Set.range g) (hb : b ∉ Set.range g) (hub : u ≠ b) :
    (moveGraph G n).edist g (swap u b • g) ≤ 1 + 1 := by
  have e : swap u b • g = swap w b • swap u w • g := by
    conv_rhs => rw [← fixed g hw hb]
    rw [smul_smul, smul_smul, swap_mul_swap_mul_swap h₁.ne hub, swap_comm]
  rw [e]
  exact SimpleGraph.edist_triangle.trans (add_le_add (step g h₁ hw)
    (step _ h₂ (free g (by rwa [swap_apply_of_ne_of_ne hub.symm h₂.ne']))))

private lemma conj (g : Fin n ↪ Fin N) {x y u b : Fin N} {k : ℕ∞} (h : G.Adj x y)
    (hy : y ∉ Set.range g) (hxu : x ≠ u) (hxb : x ≠ b) (hyu : y ≠ u) (hyb : y ≠ b)
    (H : (moveGraph G n).edist (swap x y • g) (swap u b • swap x y • g) ≤ k) :
    (moveGraph G n).edist g (swap u b • g) ≤ 1 + k + 1 := by
  have e := mul_swap_eq_swap_mul (swap x y) u b
  rw [swap_apply_of_ne_of_ne hxu.symm hyu.symm, swap_apply_of_ne_of_ne hxb.symm hyb.symm] at e
  have h' := step (swap u b • g) h (free g (by rwa [swap_apply_of_ne_of_ne hyu hyb]))
  rw [SimpleGraph.edist_comm, smul_smul, e, ← smul_smul] at h'
  exact SimpleGraph.edist_triangle.trans
    (add_le_add (SimpleGraph.edist_triangle.trans (add_le_add (step g h hy) H)) h')

private lemma walk (hn : n + 2 ≤ N) (hOre : ∀ u v : Fin N, u ≠ v → ¬ G.Adj u v →
      N ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (f : Fin n ↪ Fin N) (u : Fin N) {b : Fin N} (hb : b ∉ Set.range f) :
    (moveGraph G n).edist f (swap u b • f) ≤ 6 := by
  by_cases hu : u ∈ Set.range f
  swap
  · simp [fixed f hu hb]
  have hub : u ≠ b := fun e => hb (e ▸ hu)
  by_cases hadj : G.Adj u b
  · exact (step f hadj hb).trans (by norm_num)
  by_cases hex : ∃ w ∈ G.commonNeighbors u b, w ∉ Set.range f
  · obtain ⟨w, ⟨h₁, h₂⟩, hw⟩ := hex
    exact (two f h₁ h₂.symm hw hb hub).trans (by norm_num)
  push Not at hex
  obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_zero_of_lt (ore hOre hub hadj))
  have hwr := hex w hw
  obtain ⟨h₁ : G.Adj u w, h₂ : G.Adj b w⟩ := hw
  have four : ∀ (g : Fin n ↪ Fin N) y, G.Adj w y → y ∉ Set.range g → y ≠ u → y ≠ b →
      b ∉ Set.range g → (moveGraph G n).edist g (swap u b • g) ≤ 1 + (1 + 1) + 1 :=
    fun g y hwy hy hyu hyb hb => conj g hwy hy h₁.ne' h₂.ne' hyu hyb
      (two _ h₁ h₂.symm (free g (by rwa [swap_apply_left]))
        (free g (by rwa [swap_apply_of_ne_of_ne h₂.ne hyb.symm])) hub)
  obtain ⟨c, hc, hcb⟩ := blank hn f b
  have hcu : c ≠ u := fun e => hc (e ▸ hu)
  by_cases h₃ : G.Adj w c
  · exact (four f c h₃ hc hcu hcb hb).trans (by norm_num)
  have hex' : ∃ w' ∈ G.commonNeighbors w c, w' ≠ u ∧ w' ≠ b := by
    by_contra! H
    have := Set.eq_of_subset_of_ncard_le (t := {u, b}) (fun x hx => or_iff_not_imp_left.2 (H x hx))
      (by rw [Set.ncard_pair hub]; exact ore hOre (fun e => hc (e ▸ hwr)) h₃)
    rw [Set.ext_iff] at this
    exact hc (hex c ⟨G.adj_symm ((this u).2 (.inl rfl)).2, G.adj_symm ((this b).2 (.inr rfl)).2⟩)
  obtain ⟨w', ⟨h₄, h₅⟩, hu', hb'⟩ := hex'
  exact (conj f (G.adj_symm h₅) hc hu' hb' hcu hcb (four _ w' h₄ (free f (by rwa [swap_apply_left]))
    hu' hb' (free f (by rwa [swap_apply_of_ne_of_ne hb'.symm hcb.symm])))).trans (by norm_num)

end OMA.Proof_arxiv_2503_20550_R1_H1

theorem OMA.solution : OMA.R_arxiv_2503_20550_R1.H1 := by
  intro N n G hn hOre
  refine ENat.toNat_le_of_le_natCast (SimpleGraph.ediam_le_of_edist_le fun f g => ?_)
  have aux : ∀ (s : Finset (Fin n)) (f : Fin n ↪ Fin N), (∀ p ∉ s, f p = g p) →
      (OMA.Proof_arxiv_2503_20550_R1_H1.moveGraph G n).edist f g ≤ (12 * s.card : ℕ) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro f hf
      simp [show f = g from DFunLike.ext _ _ fun p => hf p (by simp)]
    | insert p s hp ih =>
      intro f hf
      obtain ⟨b, hb, -⟩ := OMA.Proof_arxiv_2503_20550_R1_H1.blank hn f (g p)
      set f₁ := Equiv.swap (g p) b • f with hf₁
      have hv : g p ∉ Set.range f₁ :=
        OMA.Proof_arxiv_2503_20550_R1_H1.free f (by rwa [Equiv.swap_apply_left])
      refine (SimpleGraph.edist_triangle.trans (add_le_add (SimpleGraph.edist_triangle.trans
        (add_le_add (OMA.Proof_arxiv_2503_20550_R1_H1.walk hn hOre f (g p) hb)
          (OMA.Proof_arxiv_2503_20550_R1_H1.walk hn hOre f₁ (f₁ p) hv)))
        (ih _ fun q hq => ?_))).trans ?_
      · by_cases hqp : q = p
        · subst hqp
          exact Equiv.swap_apply_left _ _
        have h : f q = g q := hf q (by simp [hqp, hq])
        have h' : f₁ q = g q := h ▸ Equiv.swap_apply_of_ne_of_ne (h ▸ g.injective.ne hqp)
          fun e => hb ⟨q, e⟩
        exact (Equiv.swap_apply_of_ne_of_ne (f₁.injective.ne hqp) (h' ▸ g.injective.ne hqp)).trans h'
      · rw [Finset.card_insert_of_notMem hp]
        norm_cast
        omega
  exact (aux Finset.univ f (by simp)).trans (by simp)
