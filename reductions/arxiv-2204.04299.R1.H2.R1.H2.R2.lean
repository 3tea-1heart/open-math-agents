import OMAReductions.R_arxiv_2204_04299_R1_H2_R1
import Mathlib.Combinatorics.Hall.Finite

/-!
# A base case and an adjacent-shift induction for Kundu-type factor packing

Proposed reduction of arxiv-2204.04299.R1.H2.R1.H2. The six-factor base is the
first case beyond Seacrest's range. The induction step receives two
actual packings of q factors, at d and at d minus one. To manufacture
both inputs from the original data we prove uniform interpolation.
Hall gives a directed cycle cover in a Kundu factor. An even orbit
matches, and two odd orbits match after at most one two-switch.

Reduction and interpolation formalization by Codex with GPT-6.3 Astra Persistent Fast
for @planet-poler-egion.
The original conjecture is due to Brualdi and independently Busch et al.
See arXiv:2204.04299, Conjecture 1, and arXiv:2205.01645.
The input step is due to @zxcipo753 and the registration to @lightsmite.
The switch and Kundu proof block below is from @Cameron-Lyons, itself
crediting @zxcipo753 (Apache-2.0, namespace changed).
https://github.com/lefttosolve2/open-math-agents/blob/a86505c925a9869821d4c70f878e0260d1f98347/reductions/arxiv-2204.04299.R2.lean#L106-L450
-/

namespace OMA.R_arxiv_2204_04299_R1_H2_R1_H2_R2

namespace LocalKundu
open OMA.S_arxiv_2204_04299 Finset
section
variable {V : Type*} [Finite V] [DecidableEq V]

/-- Apply the very same permutation of pairs to every color class. In rows
u and v, exchange the entries indexed by S. At other vertices this induces
a permutation of the neighbors. -/
theorem row_switch {u v : V} (S : Finset V) (hu : u ∉ S) (hv : v ∉ S) :
    ∃ F : SimpleGraph V → SimpleGraph V,
      (∀ G : SimpleGraph V, ∀ x y, (F G).Adj x y ↔
        G.Adj (if y ∈ S then Equiv.swap u v x else x)
          (if x ∈ S then Equiv.swap u v y else y)) ∧
      (∀ G H, Disjoint G H → Disjoint (F G) (F H)) ∧
      (∀ G, ∀ z, z ≠ u → z ≠ v →
        ((F G).neighborSet z).ncard = (G.neighborSet z).ncard) ∧
      (∀ G, ((F G).neighborSet u).ncard + (G.neighborSet u ∩ (S : Set V)).ncard =
        (G.neighborSet u).ncard + (G.neighborSet v ∩ (S : Set V)).ncard) ∧
      (∀ G, ((F G).neighborSet v).ncard + (G.neighborSet v ∩ (S : Set V)).ncard =
        (G.neighborSet v).ncard + (G.neighborSet u ∩ (S : Set V)).ncard) := by
  let e := Equiv.swap u v
  let p := fun (x y : V) => if y ∈ S then e x else x
  let F : SimpleGraph V → SimpleGraph V := fun G =>
    { Adj := fun x y => G.Adj (p x y) (p y x)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hf (G : SimpleGraph V) (x y : V) : (F G).Adj x y ↔ G.Adj (p x y) (p y x) := Iff.rfl
  have hs (G : SimpleGraph V) (x : V) (hx : x ∉ S) :
      ((F G).neighborSet x).ncard + (G.neighborSet x ∩ (S : Set V)).ncard =
        (G.neighborSet x).ncard + (G.neighborSet (e x) ∩ (S : Set V)).ncard := by
    have h₁ : (F G).neighborSet x ∩ (S : Set V) = G.neighborSet (e x) ∩ (S : Set V) := by
      ext y
      by_cases hy : y ∈ S <;> simp [hf, p, hx, hy]
    have h₂ : (F G).neighborSet x \ (S : Set V) = G.neighborSet x \ (S : Set V) := by
      ext y
      by_cases hy : y ∈ S <;> simp [hf, p, hx, hy]
    have a := Set.ncard_inter_add_ncard_sdiff_eq_ncard ((F G).neighborSet x) (S : Set V)
    rw [h₁, h₂] at a
    have b := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.neighborSet x) (S : Set V)
    omega
  refine ⟨F, hf, ?_, ?_, fun G => ?_, fun G => ?_⟩
  · intro G H hd
    exact SimpleGraph.disjoint_left.mpr fun _ _ h₁ h₂ =>
      SimpleGraph.disjoint_left.mp hd _ _ h₁ h₂
  · intro G z hzu hzv
    have hz (y : V) : p z y = z := by simp [p, e, Equiv.swap_apply_of_ne_of_ne hzu hzv]
    by_cases hm : z ∈ S
    · have he : (F G).neighborSet z = e ⁻¹' (G.neighborSet z) := by
        ext y
        simp only [SimpleGraph.mem_neighborSet, hf, hz, Set.mem_preimage]
        simp [p, hm]
      rw [he, Set.ncard_preimage_of_injective_subset_range e.injective
        (by simp [e.surjective.range_eq])]
    have he : (F G).neighborSet z = G.neighborSet z := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, hf, hz]
      simp [p, hm]
    rw [he]
  · simpa only [e, Equiv.swap_apply_left] using hs G u hu
  · simpa only [e, Equiv.swap_apply_right] using hs G v hv

end

section

variable {V : Type*} [DecidableEq V]

theorem pair_count (G : SimpleGraph V) {a x y : V} (hx : G.Adj a x)
    (hy : ¬ G.Adj a y) :
    (G.neighborSet a ∩ (↑({x,y} : Finset V) : Set V)).ncard = 1 := by
  have he : G.neighborSet a ∩ (↑({x,y} : Finset V) : Set V) = {x} := by
    ext z
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, mem_coe,
      mem_insert, mem_singleton, Set.mem_singleton_iff]
    grind
  rw [he, Set.ncard_singleton]

theorem switch_regular {u v x y : V}
    (G : SimpleGraph V) (hu₁ : G.Adj u x) (hu₂ : ¬ G.Adj u y)
    (hv₁ : ¬ G.Adj v x) (hv₂ : G.Adj v y)
    {F : SimpleGraph V → SimpleGraph V}
    (ho : ∀ G, ∀ z, z ≠ u → z ≠ v → ((F G).neighborSet z).ncard = (G.neighborSet z).ncard)
    (hl : ∀ G, ((F G).neighborSet u).ncard + (G.neighborSet u ∩ (↑({x,y} : Finset V) : Set V)).ncard =
        (G.neighborSet u).ncard + (G.neighborSet v ∩ (↑({x,y} : Finset V) : Set V)).ncard)
    (hr : ∀ G, ((F G).neighborSet v).ncard + (G.neighborSet v ∩ (↑({x,y} : Finset V) : Set V)).ncard =
        (G.neighborSet v).ncard + (G.neighborSet u ∩ (↑({x,y} : Finset V) : Set V)).ncard) :
    ∀ z, ((F G).neighborSet z).ncard = (G.neighborSet z).ncard := by
  have h₁ := pair_count G hu₁ hu₂
  have h₂ := pair_count G hv₂ hv₁
  rw [Finset.pair_comm] at h₂
  intro z
  by_cases hzu : z = u
  · subst z
    have := hl G
    omega
  by_cases hzv : z = v
  · subst z
    have := hr G
    omega
  exact ho G z hzu hzv

end

theorem twoSwitch_isRealization {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℕ}
    (hG : IsRealization G d) {a b c e : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    (hGab : G.Adj a b) (hGce : G.Adj c e) (hGac : ¬ G.Adj a c) (hGbe : ¬ G.Adj b e) :
    ∃ G' : SimpleGraph (Fin n), IsRealization G' d ∧ ∀ p q, G'.Adj p q ↔
      (¬ (s(p, q) = s(a, b) ∨ s(p, q) = s(c, e))) ∧
        (s(p, q) = s(a, c) ∨ s(p, q) = s(b, e) ∨ G.Adj p q) := by
  have hb : b ∉ ({a,e} : Finset (Fin n)) := by simp [hab.symm, hbe]
  have hc : c ∉ ({a,e} : Finset (Fin n)) := by simp [hac.symm, hce]
  obtain ⟨F,hf,_,ho,hl,hr⟩ := row_switch _ hb hc
  refine ⟨F G, fun z => (switch_regular G hGab.symm hGbe
    (fun h => hGac h.symm) hGce ho hl hr z).trans (hG z), ?_⟩
  intro p q
  rw [hf]
  have hGba := hGab.symm
  have hGec := hGce.symm
  have hGca : ¬ G.Adj c a := fun h => hGac h.symm
  have hGeb : ¬ G.Adj e b := fun h => hGbe h.symm
  simp only [mem_insert, mem_singleton, Equiv.swap_apply_def, Sym2.eq_iff]
  grind

/-! ### Kundu's theorem

The following proof is adapted from the indicated LTS reduction.
The degree-preserving operation is the row switch proved above, and the
discrepancy statistic is local to the proof.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/reductions/arxiv-2204.04299.R1.H2.R1.lean#L33-L38 (via LTS Wiki)
private lemma card_neighborFinset_eq_of_isRealization {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {d : Fin n → ℕ} (hG : IsRealization G d) (v : Fin n) :
    (G.neighborFinset v).card = d v := by
  have h1 := hG v
  rw [← G.coe_neighborFinset, Set.ncard_coe_finset] at h1
  exact h1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/reductions/arxiv-2204.04299.R1.H2.R1.lean#L240-L443 (via LTS Wiki)
lemma kundu_k_factor {n k : ℕ} (hk : 0 < k) {d : Fin n → ℕ}
    (hdk : ∀ v, k ≤ d v) (hg : IsGraphic d) (hr : IsGraphic (fun v => d v - k)) :
    ∃ G H : SimpleGraph (Fin n),
      IsRealization G d ∧ IsRealization H (fun v => d v - k) ∧ H ≤ G := by
  classical
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/reductions/arxiv-2204.04299.R1.H2.R1.lean#L235-L238 (via LTS Wiki)
  let bluePairs := fun (G H : SimpleGraph (Fin n)) =>
    Finset.univ.filter (fun p : Fin n × Fin n => H.Adj p.1 p.2 ∧ ¬ G.Adj p.1 p.2)
  have hex : ∃ m : ℕ, ∃ G H : SimpleGraph (Fin n),
      IsRealization G d ∧ IsRealization H (fun v => d v - k) ∧ (bluePairs G H).card = m := by
    obtain ⟨G, hG⟩ := hg
    obtain ⟨H, hH⟩ := hr
    exact ⟨(bluePairs G H).card, G, H, hG, hH, rfl⟩
  let m₀ := Nat.find hex
  obtain ⟨G, H, hG, hH, hm₀⟩ := Nat.find_spec hex
  have hmin : ∀ G' H' : SimpleGraph (Fin n),
      IsRealization G' d → IsRealization H' (fun v => d v - k) →
      m₀ ≤ (bluePairs G' H').card := fun G' H' hG' hH' =>
    Nat.find_min' hex ⟨G', H', hG', hH', rfl⟩
  let redNbhd : Fin n → Finset (Fin n) :=
    fun v => Finset.univ.filter (fun w => G.Adj v w ∧ ¬ H.Adj v w)
  let blueNbhd : Fin n → Finset (Fin n) :=
    fun v => Finset.univ.filter (fun w => H.Adj v w ∧ ¬ G.Adj v w)
  have hdeg_rel : ∀ v : Fin n, (redNbhd v).card = (blueNbhd v).card + k := by
    intro v
    let common := Finset.univ.filter (fun w => G.Adj v w ∧ H.Adj v w)
    have hGsplit : G.neighborFinset v = common ∪ redNbhd v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, common, redNbhd,
        Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hGdisj : Disjoint common (redNbhd v) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [common, redNbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      exact hw2.2 hw1.2
    have hHsplit : H.neighborFinset v = common ∪ blueNbhd v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, common, blueNbhd,
        Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hHdisj : Disjoint common (blueNbhd v) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [common, blueNbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      exact hw2.2 hw1.1
    have hGcard : d v = common.card + (redNbhd v).card := by
      rw [← card_neighborFinset_eq_of_isRealization hG v, hGsplit,
        Finset.card_union_of_disjoint hGdisj]
    have hHcard : d v - k = common.card + (blueNbhd v).card := by
      rw [← card_neighborFinset_eq_of_isRealization hH v, hHsplit,
        Finset.card_union_of_disjoint hHdisj]
    have hv := hdk v
    omega
  have hbridge : ∀ u v x y : Fin n,
      (H.Adj u v ∧ ¬ G.Adj u v) → (G.Adj u x ∧ ¬ H.Adj u x) → (G.Adj v y ∧ ¬ H.Adj v y) →
      x ≠ y → (G.Adj x y ∧ ¬ H.Adj x y) := by
    intro u v x y hBuv hRux hRvy hxy
    have huv : u ≠ v := H.ne_of_adj hBuv.1
    have hux : u ≠ x := G.ne_of_adj hRux.1
    have hvy : v ≠ y := G.ne_of_adj hRvy.1
    have hvx : v ≠ x := fun h => hRux.2 (h ▸ hBuv.1)
    have huy : u ≠ y := fun h => hRvy.2 (h ▸ hBuv.1.symm)
    by_contra hnotR
    by_cases hHxy : H.Adj x y
    · obtain ⟨H',hH',twoSwitch_adj_iff⟩ :=
        twoSwitch_isRealization hH huv hux huy hvx hvy hxy hBuv.1 hHxy hRux.2 hRvy.2
      have hsub : bluePairs G H' ⊂ bluePairs G H := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro ⟨p, q⟩ hpq
          simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and,
            twoSwitch_adj_iff] at hpq ⊢
          rcases hpq with ⟨⟨hno, hyes⟩, hnG⟩
          refine ⟨?_, hnG⟩
          rcases hyes with h1 | h2 | hHpq
          · exfalso
            rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnG hRux.1
            · exact hnG hRux.1.symm
          · exfalso
            rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnG hRvy.1
            · exact hnG hRvy.1.symm
          · exact hHpq
        · intro heq
          have hmem : (u, v) ∈ bluePairs G H := by
            simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hBuv
          rw [← heq] at hmem
          simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and,
            twoSwitch_adj_iff] at hmem
          exact hmem.1.1 (Or.inl trivial)
      have hlt : (bluePairs G H').card < m₀ := by
        dsimp only [m₀]; rw [← hm₀]; exact Finset.card_lt_card hsub
      exact not_lt_of_ge (hmin G H' hG hH') hlt
    · have hnGxy : ¬ G.Adj x y := fun hGxy => hnotR ⟨hGxy, hHxy⟩
      obtain ⟨G',hG',twoSwitch_adj_iff⟩ :=
        twoSwitch_isRealization hG hux huv huy hvx.symm hxy hvy hRux.1 hRvy.1 hBuv.2 hnGxy
      have hsub : bluePairs G' H ⊂ bluePairs G H := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro ⟨p, q⟩ hpq
          simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and,
            twoSwitch_adj_iff] at hpq ⊢
          rcases hpq with ⟨hHpq, hnG'⟩
          refine ⟨hHpq, ?_⟩
          intro hGpq
          apply hnG'
          refine ⟨?_, Or.inr (Or.inr hGpq)⟩
          rintro (h1 | h2)
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hRux.2 hHpq
            · exact hRux.2 hHpq.symm
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hRvy.2 hHpq
            · exact hRvy.2 hHpq.symm
        · intro heq
          have hmem : (u, v) ∈ bluePairs G H := by
            simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hBuv
          rw [← heq] at hmem
          simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and,
            twoSwitch_adj_iff] at hmem
          apply hmem.2
          refine ⟨?_, Or.inl trivial⟩
          rintro (h1 | h2)
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
            · exact hvx h
            · exact hux h
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
            · exact huv h
            · exact huy h
      have hlt : (bluePairs G' H).card < m₀ := by
        dsimp only [m₀]; rw [← hm₀]; exact Finset.card_lt_card hsub
      exact not_lt_of_ge (hmin G' H hG' hH) hlt
  have hle : H ≤ G := by
    intro a b hHab
    by_contra hnGab
    have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨a, Finset.mem_univ a⟩
    obtain ⟨u, _, humax⟩ := Finset.exists_max_image Finset.univ (fun w => (redNbhd w).card) hne_univ
    have ha_blue : 1 ≤ (blueNbhd a).card := Finset.card_pos.mpr
      ⟨b, by simp [blueNbhd, hHab, hnGab]⟩
    have ha_red := hdeg_rel a
    have hu_red_ge : k + 1 ≤ (redNbhd u).card := by
      have := humax a (Finset.mem_univ a)
      omega
    have hu_blue_pos : 0 < (blueNbhd u).card := by
      have := hdeg_rel u
      omega
    obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hu_blue_pos
    have hBuv : H.Adj u v ∧ ¬ G.Adj u v := by
      simpa [blueNbhd] using hv_mem
    have hv_blue_pos : 1 ≤ (blueNbhd v).card := Finset.card_pos.mpr
      ⟨u, by simp [blueNbhd, hBuv.1.symm]; exact fun h => hBuv.2 h.symm⟩
    have hv_red_pos : 0 < (redNbhd v).card := by
      have := hdeg_rel v
      omega
    obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp hv_red_pos
    have hRvy : G.Adj v y ∧ ¬ H.Adj v y := by
      simpa [redNbhd] using hy_mem
    have hy_le : (redNbhd y).card ≤ (redNbhd u).card := humax y (Finset.mem_univ y)
    have hv_not_u : v ∉ redNbhd u := by
      simp [redNbhd, hBuv.2]
    have hu_not_u : u ∉ redNbhd u := by
      simp [redNbhd]
    have huv_ne : u ≠ v := H.ne_of_adj hBuv.1
    by_cases hyu : y ∈ redNbhd u
    · have hRuy : G.Adj u y ∧ ¬ H.Adj u y := by simpa [redNbhd] using hyu
      have hsub : insert u (insert v ((redNbhd u).erase y)) ⊆ redNbhd y := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_erase] at hz
        rcases hz with rfl | rfl | ⟨hzy, hzu⟩
        · simp [redNbhd, hRuy.1.symm]; exact fun h => hRuy.2 h.symm
        · simp [redNbhd, hRvy.1.symm]; exact fun h => hRvy.2 h.symm
        · have hRuz : G.Adj u z ∧ ¬ H.Adj u z := by simpa [redNbhd] using hzu
          have hRzy := hbridge u v z y hBuv hRuz hRvy hzy
          simp [redNbhd, hRzy.1.symm]; exact fun h => hRzy.2 h.symm
      have hv_not : v ∉ (redNbhd u).erase y := fun h => hv_not_u (Finset.mem_of_mem_erase h)
      have hu_not : u ∉ insert v ((redNbhd u).erase y) := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨huv_ne, fun h => hu_not_u (Finset.mem_of_mem_erase h)⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not,
        Finset.card_erase_of_mem hyu] at hcard
      omega
    · have hsub : insert v (redNbhd u) ⊆ redNbhd y := by
        intro z hz
        simp only [Finset.mem_insert] at hz
        rcases hz with rfl | hzu
        · simp [redNbhd, hRvy.1.symm]; exact fun h => hRvy.2 h.symm
        · have hzy : z ≠ y := fun h => hyu (h ▸ hzu)
          have hRuz : G.Adj u z ∧ ¬ H.Adj u z := by simpa [redNbhd] using hzu
          have hRzy := hbridge u v z y hBuv hRuz hRvy hzy
          simp [redNbhd, hRzy.1.symm]; exact fun h => hRzy.2 h.symm
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv_not_u] at hcard
      omega
  exact ⟨G, H, hG, hH, hle⟩

end LocalKundu

namespace CoverStep
open OMA.S_arxiv_2204_04299 Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n k : ℕ} {d : Fin n → ℕ} {G H : SimpleGraph (Fin n)}
  {S T U V : Finset (Fin n)} {x y z w : Fin n} {f : Fin n → Fin n}

lemma directed_cover (r : IsRealization G (fun _ => k)) (hk : 0 < k) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ v, G.Adj v (f v) := by
  let N : Fin n → Finset (Fin n) := fun v => G.neighborFinset v
  have reg (i : Fin n) : #(N i) = k := by
    rw [← Set.ncard_coe_finset];unfold N;rw [coe_neighborFinset];exact r i
  have hall : ∀ A : Finset (Fin n), #A ≤ #(A.biUnion N) := by
    intro A
    let B := A.biUnion N
    have h1 : ∑ v ∈ A, #(B.filter (G.Adj v)) = #A * k := by
      apply sum_const_nat
      intro v hv
      have e : B.filter (G.Adj v) = N v := by
        ext z;rw [mem_filter]
        exact ⟨fun p => (G.mem_neighborFinset v z).mpr p.2,fun q =>
          ⟨mem_biUnion.mpr ⟨v,hv,q⟩,(G.mem_neighborFinset v z).mp q⟩⟩
      rw [e,reg]
    have h2 : ∑ z ∈ B, #(A.filter fun v => G.Adj v z) ≤ #B * k := by
      rw [← sum_const_nat (s := B) (f := fun _ => k) (fun _ _ => rfl)]
      apply sum_le_sum
      intro z _
      rw [←reg z]
      exact card_le_card (fun v e => (G.mem_neighborFinset z v).mpr (mem_filter.mp e).2.symm)
    have swap : ∑ v ∈ A, #(B.filter (G.Adj v)) =
        ∑ z ∈ B, #(A.filter fun v => G.Adj v z) := by
      simp only [card_filter]; exact sum_comm
    exact Nat.le_of_mul_le_mul_right (h1.ge.trans (swap.le.trans h2)) hk
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨f,inj,fun v => (G.mem_neighborFinset v _).mp (hf v)⟩

lemma atom (ne : S.Nonempty) (closed : ∀ v ∈ S, f v ∈ S) :
    ∃ T : Finset (Fin n), T ⊆ S ∧ T.Nonempty ∧ (∀ v ∈ T, f v ∈ T) ∧
      ∀ U : Finset (Fin n), U ⊆ T → U.Nonempty → (∀ v ∈ U, f v ∈ U) → U = T := by
  let L := S.powerset.filter (fun T => T.Nonempty ∧ ∀ x ∈ T, f x ∈ T)
  have mem : S ∈ L := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ne,closed⟩
  obtain ⟨T,t,le⟩ := exists_min_image L Finset.card ⟨S,mem⟩
  obtain ⟨t1,t2,t3⟩ := mem_filter.mp t
  have ts := mem_powerset.mp t1
  exact ⟨T,ts,t2,t3,fun U ut nu cu => eq_of_subset_of_card_le ut
    (le U (mem_filter.mpr ⟨mem_powerset.mpr (ut.trans ts),nu,cu⟩))⟩

lemma closed_diff (inj : Function.Injective f)
    (sc : ∀ x ∈ S, f x ∈ S) (tc : ∀ x ∈ T, f x ∈ T) : ∀ x ∈ S \ T, f x ∈ S \ T := by
  have h : T.image f = T := eq_of_subset_of_card_le
    (image_subset_iff.mpr tc) (card_image_of_injective T inj).ge
  intro x hx
  obtain ⟨m,l⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨sc x m,?_⟩
  intro e
  obtain ⟨z,hz,hf⟩ := mem_image.mp (show f x ∈ T.image f by rw [h];exact e)
  exact l (inj hf ▸ hz)

variable {M : SimpleGraph (Fin n) → Finset (Fin n) → Prop}
  (hm : ∀ A D, M A D ↔ Even (#D) ∧
    ∃ u : Fin n → Fin n, ∀ x ∈ D, u x ∈ D ∧ u (u x) = x ∧ A.Adj x (u x))
include hm

lemma m_zero (A : SimpleGraph (Fin n)) : M A ∅ := by
  apply (hm _ _).mpr;exact ⟨by simp,id,by simp⟩
lemma m_pair (h : G.Adj x y) : M G {x,y} := by
  apply (hm _ _).mpr
  refine ⟨by simp [h.ne],Equiv.swap x y,?_⟩
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl <;> simp [h,h.symm]

lemma m_union (d : Disjoint S T) (a : M G S) (b : M G T) : M G (S ∪ T) := by
  obtain ⟨e,u,r⟩ := (hm _ _).mp a
  obtain ⟨o,v,q⟩ := (hm _ _).mp b
  apply (hm _ _).mpr
  refine ⟨by rw [card_union_of_disjoint d];exact e.add o,fun x => if x ∈ S then u x else v x,?_⟩
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨s,t,w⟩ := r _ h
    simp [h,s,t,w]
  obtain ⟨s,t,w⟩ := q _ h
  have d' := Finset.disjoint_left.mp d.symm
  simp [d' h,d' s,s,t,w]

lemma m_pass (a : M G S) (e : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj x y) : M H S := by
  obtain ⟨ev,u,r⟩ := (hm _ _).mp a
  apply (hm _ _).mpr
  refine ⟨ev,u,?_⟩
  intro x h
  obtain ⟨s,t,w⟩ := r x h
  exact ⟨s,t,e x h _ s w⟩

end
end CoverStep

namespace CoverStep
open OMA.S_arxiv_2204_04299 Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n k : ℕ} {d : Fin n → ℕ} {G H : SimpleGraph (Fin n)}
  {S T U V : Finset (Fin n)} {x y z w : Fin n} {f : Fin n → Fin n}
variable {M : SimpleGraph (Fin n) → Finset (Fin n) → Prop}
  (hm : ∀ A D, M A D ↔ Even (#D) ∧
    ∃ u : Fin n → Fin n, ∀ x ∈ D, u x ∈ D ∧ u (u x) = x ∧ A.Adj x (u x))
include hm

lemma m_attach (a : M G S) (e : G.Adj x y) (hx : x ∉ S) (hy : y ∉ S) :
    M G (insert x (insert y S)) := by
  have d : Disjoint ({x,y} : Finset (Fin n)) S := by simp [hx,hy]
  simpa using m_union hm d (m_pair hm e) a

lemma extract (inj : Function.Injective f) (adj : ∀ y ∈ S, G.Adj y (f y))
    (closed : ∀ y ∈ S, f y ∈ S)
    (small : ∀ T : Finset (Fin n), T ⊆ S → T.Nonempty → (∀ y ∈ T, f y ∈ T) → T = S)
    (hx : x ∈ S) : M G S ∨ M G (S.erase x) := by
  let D := S.powerset.filter fun T => x ∈ T ∧ M G (T.erase x) ∧
    (∀ z ∈ T, z ≠ x → ∃ w ∈ T, f w = z) ∧ ∃ y ∈ T, ∀ z ∈ T, z ≠ y → f z ∈ T
  have init : ({x} : Finset (Fin n)) ∈ D := by
    apply mem_filter.mpr
    simp [hx,m_zero hm G]
  obtain ⟨T,mt,long⟩ := exists_max_image D Finset.card ⟨_,init⟩
  obtain ⟨sub,xt,g,back,y,yt,fr⟩ := mem_filter.mp mt
  have ts := mem_powerset.mp sub
  by_cases m : f y ∈ T
  · have eq : T = S := by
      apply small _ ts ⟨x,xt⟩
      intro z hz;by_cases zy : z = y
      · exact zy.symm ▸ m
      exact fr z hz zy
    exact .inr (eq ▸ g)
  let b := f y
  let c := f b
  have nb : b ∉ T := m
  have bs : b ∈ S := closed _ (ts yt)
  have cs : c ∈ S := closed _ bs
  have aa : G.Adj b c := adj _ bs
  have bc := aa.ne
  by_cases h : c ∈ T
  · have cx : c = x := by
      by_contra q
      obtain ⟨w,wt,e⟩ := back c h q
      exact nb (inj e ▸ wt)
    have eq : insert b T = S := by
      apply small _ (insert_subset bs ts) ⟨_,mem_insert_self ..⟩
      intro z hz
      rcases mem_insert.mp hz with eq|zt
      · rw [eq];exact mem_insert_of_mem h
      by_cases e : z = y
      · rw [e];exact mem_insert_self ..
      exact mem_insert_of_mem (fr _ zt e)
    left
    rw [←eq]
    have a : G.Adj b x := cx ▸ aa
    have u := m_attach hm g a (fun h => m (mem_of_mem_erase h)) (notMem_erase _ _)
    rwa [insert_erase xt] at u
  have mc : insert b (insert c T) ∈ D := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset bs (insert_subset cs ts)),
      mem_insert_of_mem (mem_insert_of_mem xt),?_,?_,?_⟩
    · have bx : b ≠ x := by rintro rfl;contradiction
      have cx : c ≠ x := by rintro rfl;contradiction
      rw [erase_insert_of_ne bx,erase_insert_of_ne cx]
      exact m_attach hm g aa (fun z => nb (mem_of_mem_erase z)) (fun z => h (mem_of_mem_erase z))
    · intro z hz zx
      simp only [mem_insert] at hz
      rcases hz with e|e|zt
      · exact ⟨y,by simp [yt],e.symm⟩
      · exact ⟨b,by simp,e.symm⟩
      obtain ⟨w,wt,we⟩ := back z zt zx
      exact ⟨w,by simp [wt],we⟩
    refine ⟨c,by simp,?_⟩
    intro z hz zc
    simp only [mem_insert] at hz
    rcases hz with e|e|zt
    · rw [e];exact mem_insert_of_mem (mem_insert_self ..)
    · contradiction
    by_cases zy : z = y
    · rw [zy];exact mem_insert_self ..
    exact mem_insert_of_mem (mem_insert_of_mem (fr _ zt zy))
  have cap := long _ mc
  rw [card_insert_of_notMem (by simp [bc,nb]),card_insert_of_notMem h] at cap
  omega
end
end CoverStep

namespace CoverStep
open OMA.S_arxiv_2204_04299 Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n k : ℕ} {d : Fin n → ℕ} {G H : SimpleGraph (Fin n)}
  {S T U V : Finset (Fin n)} {x y z w : Fin n} {f : Fin n → Fin n}

lemma cross_edge (r : IsRealization G d)
    (dis : Disjoint S T) (sn : S.Nonempty) (tn : T.Nonempty)
    (sa : ∀ u ∈ S, ∃ v ∈ S, G.Adj u v) (ta : ∀ u ∈ T, ∃ v ∈ T, G.Adj u v) :
    ∃ H, IsRealization H d ∧ ∃ x ∈ S, ∃ y ∈ T, H.Adj x y ∧
      ∀ z, z ≠ x → z ≠ y → ∀ w, w ≠ x → w ≠ y → G.Adj z w → H.Adj z w := by
  by_cases q : ∃ x ∈ S, ∃ y ∈ T, G.Adj x y
  · obtain ⟨x,xs,y,yt,e⟩ := q
    exact ⟨G,r,x,xs,y,yt,e,fun _ _ _ _ _ _ h => h⟩
  push Not at q
  obtain ⟨x,xs⟩ := sn
  obtain ⟨y,yt⟩ := tn
  obtain ⟨a,as',xa⟩ := sa x xs
  obtain ⟨b,bt,yb⟩ := ta y yt
  have neq : ∀ u ∈ S, ∀ v ∈ T, u ≠ v := fun u us v vt eq =>
    Finset.disjoint_left.mp dis us (eq.symm ▸ vt)
  obtain ⟨H,h,adj⟩ := LocalKundu.twoSwitch_isRealization r
    xa.ne (neq x xs y yt) (neq x xs b bt) (neq a as' y yt) (neq a as' b bt) yb.ne xa yb
    (q x xs y yt) (q a as' b bt)
  refine ⟨H,h,x,xs,y,yt,?_,?_⟩
  · rw [adj]
    simp [xa.ne, yb.ne,neq x xs y yt,neq x xs b bt,(neq a as' y yt).symm]
  intro z zx zy w wx wy e
  rw [adj]
  exact ⟨by simp [zx,zy,wx,wy],.inr (.inr e)⟩
variable {M : SimpleGraph (Fin n) → Finset (Fin n) → Prop}
  (hm : ∀ A D, M A D ↔ Even (#D) ∧
    ∃ u : Fin n → Fin n, ∀ x ∈ D, u x ∈ D ∧ u (u x) = x ∧ A.Adj x (u x))
include hm

lemma combine (r : IsRealization G d)
    (dis : Disjoint S T) (sn : S.Nonempty) (tn : T.Nonempty)
    (sa : ∀ u ∈ S, ∃ v ∈ S, G.Adj u v) (ta : ∀ u ∈ T, ∃ v ∈ T, G.Adj u v)
    (sm : ∀ x ∈ S, M G (S.erase x)) (tm : ∀ y ∈ T, M G (T.erase y)) :
    ∃ H, IsRealization H d ∧ M H (S ∪ T) ∧
      ∀ z ∉ S ∪ T, ∀ w ∉ S ∪ T, G.Adj z w → H.Adj z w := by
  obtain ⟨H,h,x,xs,y,yt,e,pass⟩ := cross_edge r dis sn tn sa ta
  have t := Finset.disjoint_left.mp dis xs
  have s := Finset.disjoint_left.mp dis.symm yt
  have d' := Disjoint.mono (erase_subset x S) (erase_subset y T) dis
  have m := m_union hm d' (sm _ xs) (tm _ yt)
  have xn : x ∉ S.erase x ∪ T.erase y := by simp [t]
  have yn : y ∉ S.erase x ∪ T.erase y := by simp [s]
  have keep := m_pass hm (H := H) m (fun z hz w hw =>
    pass z (ne_of_mem_of_not_mem hz xn) (ne_of_mem_of_not_mem hz yn)
      w (ne_of_mem_of_not_mem hw xn) (ne_of_mem_of_not_mem hw yn))
  have eq : insert x (insert y (S.erase x ∪ T.erase y)) = S ∪ T := by
    ext z
    simp only [mem_insert,mem_union,mem_erase];grind
  have newm := m_attach hm keep e xn yn
  rw [eq] at newm
  have x' : x ∈ S ∪ T := mem_union.mpr (.inl xs)
  have y' : y ∈ S ∪ T := mem_union.mpr (.inr yt)
  exact ⟨H,h,newm,fun z hz w hw => pass z (ne_of_mem_of_not_mem x' hz).symm
    (ne_of_mem_of_not_mem y' hz).symm w (ne_of_mem_of_not_mem x' hw).symm
    (ne_of_mem_of_not_mem y' hw).symm⟩
end
end CoverStep

namespace CoverStep
open OMA.S_arxiv_2204_04299 Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n k : ℕ} {d : Fin n → ℕ} {G H : SimpleGraph (Fin n)}
  {S T U V : Finset (Fin n)} {x y z w : Fin n} {f : Fin n → Fin n}
variable {M : SimpleGraph (Fin n) → Finset (Fin n) → Prop}
  (hm : ∀ A D, M A D ↔ Even (#D) ∧
    ∃ u : Fin n → Fin n, ∀ x ∈ D, u x ∈ D ∧ u (u x) = x ∧ A.Adj x (u x))
include hm

/-- A cycle cover on even order can be rounded to a matching while varying
    the realization and keeping every labeled degree. -/
lemma round (he : Even n) (r : IsRealization G d)
    (inj : Function.Injective f) (adj : ∀ x, G.Adj x (f x)) :
    ∃ H, IsRealization H d ∧ M H univ := by
  let F : Finset (Finset (Fin n)) := univ.filter fun S =>
    (∀ x ∈ S, f x ∈ S) ∧ ∃ A, IsRealization A d ∧ M A Sᶜ ∧ ∀ x ∈ S, A.Adj x (f x)
  have hu : univ ∈ F := by
    apply mem_filter.mpr
    exact ⟨mem_univ _,fun _ _ => mem_univ _,G,r,by simp [m_zero hm G],fun x _ => adj x⟩
  obtain ⟨S,mem,minim⟩ := exists_min_image F Finset.card ⟨univ,hu⟩
  obtain ⟨_,sc,A,ra,ma,af⟩ := mem_filter.mp mem
  by_cases em : S = ∅
  · rw [em,compl_empty] at ma;exact ⟨A,ra,ma⟩
  have sn := nonempty_iff_ne_empty.mpr em
  have smaller (T : Finset (Fin n)) (ts : T ⊆ S) (ne : T.Nonempty)
      (tc : ∀ x ∈ T, f x ∈ T) (B : SimpleGraph (Fin n)) (rb : IsRealization B d)
      (mb : M B T) (keep : ∀ z ∉ T, ∀ w ∉ T, A.Adj z w → B.Adj z w) : False := by
    have closed := closed_diff inj sc tc
    have dis : Disjoint Sᶜ T := by
      exact Finset.disjoint_left.mpr (fun _ x y => mem_compl.mp x (ts y))
    have out : M B Sᶜ := m_pass hm ma (fun z hz w hw =>
      keep z (Finset.disjoint_left.mp dis hz) w (Finset.disjoint_left.mp dis hw))
    have eq : (S \ T)ᶜ = Sᶜ ∪ T := by
      ext x;simp only [mem_compl,mem_sdiff,mem_union];tauto
    have mem' : S \ T ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _,closed,B,rb,?_,?_⟩
      · rw [eq];exact m_union hm dis out mb
      intro x hx
      exact keep x (mem_sdiff.mp hx).2 _ (mem_sdiff.mp (closed _ hx)).2 (af _ (mem_sdiff.mp hx).1)
    have le := minim _ mem'
    rw [card_sdiff_of_subset ts] at le
    have := card_le_card ts
    have := card_pos.mpr ne
    omega
  have never (T : Finset (Fin n)) (ts : T ⊆ S) (ne : T.Nonempty)
      (tc : ∀ x ∈ T, f x ∈ T) (mt : M A T) : False :=
    smaller _ ts ne tc A ra mt (fun _ _ _ _ h => h)
  obtain ⟨T,ts,tn,tc,tm⟩ := atom sn sc
  have a (x : Fin n) (hx : x ∈ T) : M A (T.erase x) :=
    (extract hm inj (fun z hz => af _ (ts hz)) tc tm hx).resolve_left (never T ts tn tc)
  have room : (S \ T).Nonempty := by
    obtain ⟨x,hx⟩ := tn
    have eu := ((hm _ _).mp ma).1
    have et := ((hm _ _).mp (a x hx)).1
    have ec : #(Sᶜ) + #S = n := by rw [card_compl_add_card,Fintype.card_fin]
    have et' := card_erase_add_one hx
    have t := card_le_card ts
    apply card_pos.mp
    rw [card_sdiff_of_subset ts]
    obtain ⟨i,hi⟩ := eu
    obtain ⟨j,hj⟩ := et
    obtain ⟨l,hl⟩ := he
    omega
  obtain ⟨U,us,un,uc,um⟩ := atom room (closed_diff inj sc tc)
  have us' := us.trans sdiff_subset
  have b (x : Fin n) (hx : x ∈ U) : M A (U.erase x) :=
    (extract hm inj (fun z hz => af _ (us' hz)) uc um hx).resolve_left (never U us' un uc)
  have dis : Disjoint T U := Finset.disjoint_left.mpr (fun _ h k => (mem_sdiff.mp (us k)).2 h)
  obtain ⟨B,rb,mb,hb⟩ := combine hm ra dis tn un
    (fun x hx => ⟨f x,tc x hx,af x (ts hx)⟩)
    (fun x hx => ⟨f x,uc x hx,af x (us' hx)⟩) a b
  refine (smaller _ (union_subset ts us') (tn.mono subset_union_left) ?_ B rb mb hb).elim
  intro x hx
  exact mem_union.mpr ((mem_union.mp hx).imp (tc x) (uc x))
end
end CoverStep

namespace CoverStep
open OMA.S_arxiv_2204_04299 Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n k : ℕ} {d : Fin n → ℕ} {G H : SimpleGraph (Fin n)}
  {S T U V : Finset (Fin n)} {x y z w : Fin n} {f : Fin n → Fin n}

lemma minus_one (he : Even n) (hk : 0 < k) (hd : ∀ x, k ≤ d x)
    (hg : IsGraphic d) (hr : IsGraphic (fun x => d x - k)) :
    IsGraphic (fun x => d x - 1) := by
  obtain ⟨D,R,hD,hR,sub⟩ := LocalKundu.kundu_k_factor hk hd hg hr
  have reg : IsRealization (D \ R) (fun _ => k) := by
    intro x
    rw [SimpleGraph.neighborSet_sdiff]
    have eq : (D.neighborSet x \ R.neighborSet x).ncard + (R.neighborSet x).ncard =
        (D.neighborSet x).ncard := Set.ncard_sdiff_add_ncard_of_subset (fun _ h => sub h)
    rw [hD,hR] at eq;dsimp only at eq ⊢
    have := hd x;omega
  obtain ⟨f,inj,af⟩ := directed_cover reg hk
  let M : SimpleGraph (Fin n) → Finset (Fin n) → Prop := fun A S =>
    Even (#S) ∧ ∃ u : Fin n → Fin n, ∀ x ∈ S, u x ∈ S ∧ u (u x) = x ∧ A.Adj x (u x)
  obtain ⟨A,ha,_,u,hu⟩ := round (M := M) (fun _ _ => Iff.rfl) he hD inj
    (fun x => ((D.sdiff_adj R _ _).mp (af x)).1)
  let P : SimpleGraph (Fin n) :=
    { Adj := fun x y => u x = y
      symm := ⟨by rintro x _ rfl;exact (hu x (mem_univ _)).2.1⟩
      loopless := ⟨fun x => (hu x (mem_univ _)).2.2.ne.symm⟩ }
  have pg : P ≤ A := by
    rintro x y (e : u x = y);subst y;exact (hu x (mem_univ _)).2.2
  refine ⟨A \ P,?_⟩
  intro x
  rw [SimpleGraph.neighborSet_sdiff]
  have eq : (A.neighborSet x \ P.neighborSet x).ncard + (P.neighborSet x).ncard =
      (A.neighborSet x).ncard := Set.ncard_sdiff_add_ncard_of_subset (fun _ h => pg h)
  have ep : (P.neighborSet x).ncard = 1 := by
    apply Set.ncard_eq_one.mpr
    refine ⟨u x,?_⟩;ext y;rw [mem_neighborSet,Set.mem_singleton_iff];exact eq_comm
  rw [ep,ha] at eq;dsimp only;omega

lemma complement_size (R : SimpleGraph (Fin n)) (x : Fin n) :
    (R.neighborSet x).ncard + (Rᶜ.neighborSet x).ncard + 1 = n := by
  rw [← R.coe_neighborFinset,← Rᶜ.coe_neighborFinset,Set.ncard_coe_finset,Set.ncard_coe_finset,
    card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,degree_compl,Fintype.card_fin]
  have z := R.degree_lt_card_verts x
  rw [Fintype.card_fin] at z
  omega

lemma plus_one (he : Even n) (hk : 0 < k) (hd : ∀ x, k ≤ d x)
    (hg : IsGraphic d) (hr : IsGraphic (fun x => d x - k)) :
    IsGraphic (fun x => d x - (k - 1)) := by
  obtain ⟨D,hD⟩ := hg
  obtain ⟨R,hR⟩ := hr
  let b := fun x => (Rᶜ.neighborSet x).ncard
  have br (x) : b x + (d x - k) + 1 = n := by
    have eq := complement_size R x
    rw [hR] at eq;dsimp only at eq;unfold b;omega
  have hb (x) : k ≤ b x := by
    have a := br x;have e := complement_size D x;rw [hD] at e
    have := hd x;omega
  have bg : IsGraphic (fun x => b x - k) := by
    refine ⟨Dᶜ,?_⟩
    intro x;dsimp only
    have a := br x;have e := complement_size D x;rw [hD] at e
    have := hd x;omega
  obtain ⟨Z,hZ⟩ := minus_one he hk hb ⟨Rᶜ,fun _ => rfl⟩ bg
  refine ⟨Zᶜ,?_⟩
  intro x
  have e := complement_size Z x
  rw [hZ] at e;dsimp only at e ⊢
  have := br x;have := hb x;have := hd x;omega
end
end CoverStep

open OMA.S_arxiv_2204_04299

/-- The first case beyond the previously proved small-factor range, at every even order. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → ∀ d : Fin n → ℕ, IsGraphic d →
    ((∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G 6) ↔
      ((∀ i, 6 ≤ d i) ∧ IsGraphic fun i => d i - 6))

/-- Joining two witnesses at consecutive shifts. The two q-factor packings are
    independent. The resulting realization may be chosen afresh. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → ∀ q : ℕ, 6 ≤ q → ∀ d : Fin n → ℕ, (∃ v, d v ≠ q + 1) →
    (∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G q) →
    (∃ H : SimpleGraph (Fin n), IsRealization H (fun v => d v - 1) ∧ HasDisjointOneFactors H q) →
    ∃ K : SimpleGraph (Fin n), IsRealization K d ∧ HasDisjointOneFactors K (q + 1)

theorem main : H1 → H2 → OMA.R_arxiv_2204_04299_R1_H2_R1.H2 := by
  intro base step n he d hg hnon k hk hd ex hr
  clear hnon
  induction k, hk using Nat.le_induction generalizing d with
  | base => exact (base n he d hg).mpr ⟨hd,hr⟩
  | succ q hq ih =>
    obtain ⟨v,hv⟩ := ex
    have hQ : 0 < q + 1 := Nat.succ_pos _
    have dv := hd v
    have upper : IsGraphic (fun x => d x - q) :=
      CoverStep.plus_one he hQ hd hg hr
    have lower : IsGraphic (fun x => d x - 1) :=
      CoverStep.minus_one he hQ hd hg hr
    refine step n he q hq d ⟨v,hv⟩ ?_ ?_
    · exact ih d hg (fun x => Nat.le_trans (Nat.le_succ q) (hd x))
        ⟨v,by omega⟩ upper
    apply ih (fun x => d x - 1) lower
    · intro x
      have e := hd x
      omega
    · exact ⟨v,show d v - 1 ≠ q by omega⟩
    have e : (fun x => d x - 1 - q) = (fun x => d x - (q + 1)) := by
      funext x;omega
    rw [e];exact hr

end OMA.R_arxiv_2204_04299_R1_H2_R1_H2_R2
